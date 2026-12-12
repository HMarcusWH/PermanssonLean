"""Reconstruct fixed proof subjects and audit records without executing supplied code."""
from dataclasses import dataclass
from hashlib import sha256
import re

from ..errors import AppError
from ..federation.provider_registry_v2 import generate
from ..federation.typed_exchange_v2 import MAX_BYTES, native_bytes, PERMANSSON
from ..identity import canonical_bytes, semantic_identity
from ..strict_json import strict_loads

FORMAT = "Permansson.App.ReceivingSubject.v2"
PREFIX = "PERMANSSON_RECEIVING_TYPE_V2 "
ALLOWED_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})
MAX_ARTIFACT = 4 * 1024 * 1024


def require(condition, message):
    if not condition:
        raise AppError("PROOF_BINDING_V2", message)


def digest(raw):
    require(type(raw) is bytes, "literal bytes required")
    return sha256(raw).hexdigest()


@dataclass(frozen=True)
class Subject:
    profile: str
    descriptor: bytes
    source: bytes
    mutation: bytes
    audit: bytes
    declarations: tuple[str, ...]
    subject_sha256: str
    goal_sha256: str
    mutation_line: int


def subject(value):
    native_bytes(PERMANSSON, value)
    require(type(value) is dict and set(value) == {"format", "profile", "request", "receipt"}
            and value["format"] == FORMAT, "unexpected receiving-subject fields")
    source, declarations = generate(value["profile"], value["request"], value["receipt"])
    require(type(source) is str and 0 < len(source.encode()) <= MAX_BYTES
            and 0 < len(declarations) <= 256, "generated proof exceeds selected scope")
    require(all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", name) for name in declarations),
            "invalid generated declaration")
    # Keep every original theorem and premise intact, then falsify a receiver-owned conclusion.
    # This control is not a mutation of the numeric bound and is reported as such.
    mutation = (source + "\nnamespace PermanssonReceivingNegativeV2\n"
                "theorem falsified_goal : False := by\n"
                f"  exact {declarations[0]}\nend PermanssonReceivingNegativeV2\n")
    line = len(source.splitlines()) + 4
    names = ", ".join('"' + name + '"' for name in declarations)
    audit = "import Lean.Elab.Command\nimport Lean.Util.CollectAxioms\n" + source + f"""
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[{names}]
  for declaration in wanted do
    let nm := declaration.toName
    let some info := env.find? nm | throwError "expected receiving theorem missing"
    unless info matches .thmInfo _ do throwError "receiving declaration is not a theorem"
    let ax ← collectAxioms nm
    let data := Json.mkObj [("declaration", toJson declaration),
      ("elaborated_type", toJson (reprStr info.type)),
      ("universes", toJson (info.levelParams.map Name.toString)),
      ("axioms", toJson (ax.map Name.toString))]
    IO.println ("{PREFIX}" ++ data.compress)
"""
    return Subject(value["profile"], canonical_bytes(value), source.encode(), mutation.encode(),
                   audit.encode(), declarations, semantic_identity(FORMAT, value)["sha256"],
                   digest(source.encode()), line)


def records(raw, selected):
    require(type(raw) is bytes and len(raw) <= MAX_ARTIFACT, "invalid audit log bytes")
    try:
        lines = raw.decode("utf-8").splitlines()
    except UnicodeError as exc:
        raise AppError("PROOF_BINDING_V2", "invalid audit log encoding") from exc
    parsed = []
    for line in lines:
        if not line.startswith(PREFIX):
            continue
        row = strict_loads(line[len(PREFIX):].encode(), max_bytes=MAX_ARTIFACT)
        require(type(row) is dict and set(row) == {"declaration", "elaborated_type", "universes", "axioms"},
                "unexpected kernel record fields")
        require(type(row["elaborated_type"]) is str and 0 < len(row["elaborated_type"]) <= MAX_ARTIFACT,
                "missing fully elaborated kernel type")
        for key in ("universes", "axioms"):
            values = row[key]
            require(type(values) is list and len(values) <= 64
                    and all(type(v) is str and 0 < len(v) <= 256 for v in values)
                    and len(values) == len(set(values)), "invalid kernel name inventory")
        require(set(row["axioms"]).issubset(ALLOWED_AXIOMS), "unapproved transitive axiom")
        row["axioms"] = sorted(row["axioms"])
        parsed.append(row)
    require([row["declaration"] for row in parsed] == list(selected.declarations),
            "missing, repeated, reordered or foreign receiving theorem")
    return parsed


def semantic_rejection(code, raw, selected):
    require(type(code) is int and code == 1, "mutation did not exit with a Lean proof error")
    require(type(raw) is bytes and len(raw) <= MAX_ARTIFACT, "invalid mutation log")
    try:
        log = raw.decode("utf-8")
    except UnicodeError as exc:
        raise AppError("PROOF_BINDING_V2", "invalid mutation log encoding") from exc
    lower = log.lower()
    bad = ("unknown module", "unknown identifier", "unknown constant", "unknown package",
           "failed to import", "invalid import", "object file", "file not found", "no such file",
           "unexpected token", "syntax error", "out of memory", "memory_exception",
           "excessive memory", "stack overflow", "heartbeat", "timeout", "timed out",
           "failed to synthesize", "maximum recursion", "segmentation fault", "invalid header",
           "failed to open", "failed to load", "failed to read file")
    require(not any(term in lower for term in bad), "mutation failed for infrastructure or interface reasons")
    errors = re.findall(r"(?m)^([^\r\n]+\.lean):(\d+):\d+: error(?:\([^)]*\))?:", log)
    all_errors = re.findall(r"(?i)\berror(?:\([^)]*\))?:", log)
    require(len(errors) == len(all_errors) == 1
            and errors[0][0].replace("\\", "/").rsplit("/", 1)[-1] == "Mutation.lean"
            and errors[0][1] == str(selected.mutation_line),
            "mutation error is outside the falsified goal")
    require("type mismatch" in lower and selected.declarations[0].rsplit(".", 1)[-1] in log
            and re.search(r"but is expected to have type\s+False(?:\s|$)", log) is not None,
            "mutation did not reject the exact receiver-owned False conclusion")
    return {"kind": "receiver_conclusion_false", "line": selected.mutation_line,
            "source_sha256": digest(selected.mutation), "log_sha256": digest(raw)}
