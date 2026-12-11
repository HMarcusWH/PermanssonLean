"""Receiver-owned typed premise matching with genuine execution/origin routes.

This module checks evidence obligations; it is not a symbolic theorem prover.
A complete premise inventory still needs a separately compiled application of
the target theorem. Serialized provider dictionaries cannot create the in-process
evidence value returned by the fixed local/signed receiving routes.
"""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import re

from ..federation.typed_exchange_v2 import PERMANSSON, native_bytes
from ..identity import canonical_bytes
from ..proof.receiving_execution_v2 import validate_source, validate_attempt
from ..proof.subject_binding_v2 import require, subject, FORMAT as SUBJECT
from ..strict_json import strict_loads
from ..versioning import sha256 as check_sha, sha40
from .nonfinite_contract import FORMAT as REAL_DIRAC, instance

CONTRACT = "Permansson.App.NonfinitePremiseContract.v2"
SOURCE_MODEL = "Permansson.App.NonfiniteSourceModel.v2"
_SEAL = object()


@dataclass(frozen=True, init=False)
class PremiseEvidence:
    _bytes: bytes

    def __init__(self, seal, value):
        require(seal is _SEAL, "use a fixed receiving execution or authenticated intake route")
        object.__setattr__(self, "_bytes", canonical_bytes(value))

    def record(self):
        return strict_loads(self._bytes, max_bytes=4 * 1024 * 1024)


def _from_verified_report(report, model, *, local):
    """Private trusted call boundary; no public adapter from provider JSON."""
    require(type(local) is bool, "explicit observed execution/origin route required")
    instance(model)
    selected = subject({"format": SUBJECT, "profile": "expert.real_dirac_first_moment.v1",
                        "request": model, "receipt": None})
    expected_status = ("LOCAL_COMPILER_OBSERVED_REVIEW_REQUIRED" if local else
                       "SIGNED_RECEIVING_EVIDENCE_MATCHED_REVIEW_REQUIRED")
    require(report["format"] == "Permansson.App.ReceivingEvidenceCheck.v2"
            and report["status"] == expected_status
            and report["subject_sha256"] == selected.subject_sha256
            and report["goal_sha256"] == selected.goal_sha256
            and report.get("origin_authenticated") is (not local), "incorrect receiving evidence route or subject")
    require([row["declaration"] for row in report["declarations"]] == list(selected.declarations),
            "receiving evidence has the wrong complete declaration inventory")
    value = {"format": "Permansson.App.NonfinitePremiseEvidence.v2",
             "model": model, "model_sha256": sha256(canonical_bytes(model)).hexdigest(),
             "receiving_report": report, "local_execution_observed": local,
             "signed_origin_authenticated": not local, "target_theorem_application_executed": False}
    return PremiseEvidence(_SEAL, value)


def _text(value, label, maximum=256 * 1024):
    require(type(value) is str and 0 < len(value) <= maximum, "missing bounded " + label)
    return value


def _model(value, entry):
    require(type(value) is dict, "literal actual model descriptor required")
    if value.get("format") == REAL_DIRAC:
        instance(value)
        return "CONSTRUCTED_REAL_DIRAC_MODEL"
    require(set(value) == {"format", "source", "objects"} and value["format"] == SOURCE_MODEL,
            "unsupported mathematical model descriptor")
    source = value["source"]
    require(type(source) is dict and set(source) == {"repository", "commit", "tree", "path", "blob", "sha256"}
            and source["repository"] == "HMarcusWH/PermanssonLean", "model source identity missing")
    for key in ("commit", "tree", "blob"):
        sha40(source[key])
    check_sha(source["sha256"])
    require(type(source["path"]) is str and re.fullmatch(r"(?:[A-Za-z0-9_]+/)+[A-Za-z0-9_]+\.lean", source["path"]),
            "invalid model source path")
    objects = value["objects"]
    require(type(objects) is list and len(objects) == len(entry["model_roles"])
            and [row.get("role") for row in objects if type(row) is dict] == entry["model_roles"],
            "complete ordered actual model/measure roles required")
    for row in objects:
        require(set(row) == {"role", "declaration", "elaborated_type", "universes"}, "invalid model term")
        require(type(row["declaration"]) is str
                and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", row["declaration"]), "invalid actual model declaration")
        _text(row["elaborated_type"], "actual model term type")
        _universes(row["universes"])
    # These pinned source terms are evidence descriptions. They are never
    # interpreted or automatically given a constructed-instance proof route.
    return "SOURCE_MODEL_TERMS_NOT_EXECUTED"


def _universes(values):
    require(type(values) is list and len(values) <= 64
            and all(type(v) is str and 0 < len(v) <= 256 for v in values)
            and len(values) == len(set(values)), "invalid exact universe context")


def validate_contract(contract):
    native_bytes(PERMANSSON, contract)
    require(type(contract) is dict and set(contract) == {"format", "catalog_entry", "catalog_sha256",
            "theorem_source", "expected_theorem_type", "model", "premises"}
            and contract["format"] == CONTRACT, "complete receiver premise contract required")
    from .theorem_evidence_v2 import catalog
    data, digest = catalog()
    entry = next((row for row in data["entries"] if row["id"] == contract["catalog_entry"]), None)
    require(entry is not None and contract["catalog_sha256"] == digest
            and contract["theorem_source"] == entry["source"], "target source or catalogue differs")
    _text(contract["expected_theorem_type"], "complete receiver-selected theorem type")
    model_scope = _model(contract["model"], entry)
    model_hash = sha256(canonical_bytes(contract["model"])).hexdigest()
    premises = contract["premises"]
    require(type(premises) is list and len(premises) == len(entry["required_premise_roles"])
            and [row.get("id") for row in premises if type(row) is dict] == entry["required_premise_roles"],
            "a moment, regularity, existence or structural premise was omitted/reordered")
    for row in premises:
        require(set(row) == {"id", "elaborated_type", "universes", "allowed_axioms", "model_sha256",
                             "subject_sha256", "declaration", "source", "attempt"}, "incomplete typed premise")
        _text(row["elaborated_type"], "full premise type")
        _universes(row["universes"])
        require(type(row["allowed_axioms"]) is list
                and all(type(value) is str for value in row["allowed_axioms"])
                and len(row["allowed_axioms"]) == len(set(row["allowed_axioms"]))
                and set(row["allowed_axioms"]) <= {"propext", "Classical.choice", "Quot.sound"},
                "unregistered premise axiom policy")
        require(row["model_sha256"] == model_hash, "premise names a different actual measure/model")
        check_sha(row["subject_sha256"])
        require(type(row["declaration"]) is str and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", row["declaration"]),
                "full premise declaration required")
        validate_attempt(row["attempt"], validate_source(row["source"]))
    return entry, model_scope


def match_premises(contract, discharges):
    """Check every provided discharge against receiver-owned types and models.

    Missing evidence remains conditional. Even complete evidence never claims
    that this function applied/compiled the target generic theorem.
    """
    entry, model_scope = validate_contract(contract)
    require(type(discharges) is dict and set(discharges) <= set(entry["required_premise_roles"]),
            "unexpected or unbounded premise evidence")
    matched, missing, local = [], [], []
    for premise in contract["premises"]:
        key = premise["id"]
        if key not in discharges:
            missing.append(key)
            continue
        evidence = discharges[key]
        require(type(evidence) is PremiseEvidence, "serialized origin flags cannot discharge a premise")
        value = evidence.record()
        report = value["receiving_report"]
        require(value["model"] == contract["model"] and value["model_sha256"] == premise["model_sha256"]
                and report["source"] == premise["source"] and report["attempt"] == premise["attempt"]
                and report["subject_sha256"] == premise["subject_sha256"],
                "premise proof belongs to another model, source or attempt")
        rows = [r for r in report["declarations"] if r["declaration"] == premise["declaration"]]
        require(len(rows) == 1 and rows[0]["elaborated_type"] == premise["elaborated_type"]
                and rows[0]["universes"] == premise["universes"]
                and set(rows[0]["axioms"]) <= set(premise["allowed_axioms"]),
                "premise full type, universe context or transitive axioms differ")
        matched.append({"id": key, "evidence_sha256": sha256(evidence._bytes).hexdigest(),
                        "local_execution_observed": value["local_execution_observed"],
                        "signed_origin_authenticated": value["signed_origin_authenticated"]})
        local.append(value["local_execution_observed"])
    return {"format": "Permansson.App.NonfinitePremiseMatch.v2",
            "status": "CONDITIONAL_PREMISES_UNPROVED" if missing else
                      "PREMISE_EVIDENCE_MATCHED_APPLICATION_NOT_EXECUTED",
            "catalog_entry": entry["id"], "contract_sha256": sha256(canonical_bytes(contract)).hexdigest(),
            "model_scope": model_scope, "matched": matched, "remaining_premises": missing,
            "all_premises_locally_observed": bool(local) and not missing and all(local),
            "target_theorem_application_executed": False, "compiled_proof": False,
            "numeric_solver": False, "release_authorized": False}
