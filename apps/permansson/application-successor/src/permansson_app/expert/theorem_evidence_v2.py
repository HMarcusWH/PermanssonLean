"""Pinned nonfinite theorem lookup, separate from fixed receiving execution.

Generic catalogue entries are lexical source evidence. Their kernel type is
deliberately absent until a compiler export is actually observed. Only the two
existing bounded real-Dirac instances have generated receiving-proof subjects.
"""
from __future__ import annotations

from copy import deepcopy
from hashlib import sha256
from importlib.resources import files
from pathlib import Path

from ..federation.typed_exchange_v2 import PERMANSSON, native_bytes
from ..identity import canonical_bytes
from ..proof.subject_binding_v2 import FORMAT as SUBJECT, require, subject
from ..strict_json import strict_loads, strict_read
from .nonfinite_contract import ATTAINMENT, DUALITY, instance

LOOKUP = "Permansson.App.NonfiniteSourceLookup.v2"
DIRAC = "Permansson.App.NonfiniteDiracRequest.v2"
CATALOG = "Permansson.App.NonfiniteEvidenceCatalog.v2"


def catalog():
    raw = files("permansson_app").joinpath("data/nonfinite_evidence_catalog.v2.json").read_bytes()
    value = strict_loads(raw)
    require(value["format"] == CATALOG and len(value["entries"]) == 7,
            "unrecognized nonfinite catalogue")
    identities = [row["id"] for row in value["entries"]]
    require(len(identities) == len(set(identities)) and all(row["kernel_type"] is None
            and row["universe_context"] is None and row["compiled_export_observed"] is False
            for row in value["entries"]), "source lookup cannot contain asserted compiler evidence")
    for row in value["entries"]:
        require(sha256(row["source_signature"].encode()).hexdigest() == row["source_signature_sha256"],
                "catalogue source signature differs")
    return value, sha256(raw).hexdigest()


def catalog_index():
    data, digest = catalog()
    return {"format": "Permansson.App.NonfiniteCatalogIndex.v2", "catalog_sha256": digest,
            "entries": [{"id": row["id"], "declaration": row["declaration"],
                         "source_sha256": row["source"]["sha256"], "constructed_instance": row["constructed_instance"]}
                        for row in data["entries"]], "compiled_proof": False}


def _entry(request, fields, format):
    native_bytes(PERMANSSON, request)
    require(type(request) is dict and set(request) == set(fields) and request["format"] == format,
            "exact catalogue selection with receiver pins required")
    data, digest = catalog()
    require(request["catalog_sha256"] == digest and type(request["entry"]) is str,
            "catalogue identity differs from receiver")
    selected = next((row for row in data["entries"] if row["id"] == request["entry"]), None)
    require(selected is not None and request["source_sha256"] == selected["source"]["sha256"],
            "unregistered theorem or source bytes differ")
    return deepcopy(selected)


def lookup(request):
    selected = _entry(request, {"format", "entry", "catalog_sha256", "source_sha256"}, LOOKUP)
    return {"format": "Permansson.App.NonfiniteSourceEvidence.v2", "status": "SOURCE_LOOKUP_ONLY",
            "catalog_sha256": request["catalog_sha256"], "entry": selected,
            "compiled_proof": False, "receiving_execution_observed": False,
            "numeric_solver": False, "release_authorized": False}


def dirac_subject(request):
    selected = _entry(request, {"format", "entry", "catalog_sha256", "source_sha256", "model"}, DIRAC)
    theorem = {"duality": DUALITY, "attainment": ATTAINMENT}.get(selected["constructed_instance"])
    require(theorem is not None and type(request["model"]) is dict
            and request["model"].get("theorem") == theorem, "no registered constructed instance for this theorem/model")
    instance(request["model"])
    return subject({"format": SUBJECT, "profile": "expert.real_dirac_first_moment.v1",
                    "request": request["model"], "receipt": None})


def prepare_dirac(request):
    selected = dirac_subject(request)
    declaration = instance(request["model"])
    return {"format": "Permansson.App.NonfiniteGeneratedSubject.v2", "status": "GENERATED_SUBJECT_NOT_EXECUTED",
            "entry": request["entry"], "model": deepcopy(request["model"]),
            "descriptor": strict_loads(selected.descriptor), "subject_sha256": selected.subject_sha256,
            "generated_source_sha256": selected.goal_sha256, "source": selected.source.decode(),
            "surface_goal": declaration.theorem_type, "elaborated_type": None,
            "compiled_proof": False, "receiving_execution_observed": False,
            "numeric_solver": False, "release_authorized": False}


def observe_dirac(request, repo, compiler, output, *, head, tree, compiler_sha256):
    """Explicitly compile only the existing constructed real-Dirac subject."""
    selected = dirac_subject(request)
    row = _entry(request, {"format", "entry", "catalog_sha256", "source_sha256", "model"}, DIRAC)
    source = Path(repo) / row["source"]["path"]
    require(sha256(source.read_bytes()).hexdigest() == row["source"]["sha256"],
            "literal theorem source differs from catalogue")
    from ..proof.receiving_execution_v2 import run_local
    result = run_local(strict_loads(selected.descriptor), repo, compiler, output,
                       head=head, tree=tree, compiler_sha256=compiler_sha256)
    require(sha256(source.read_bytes()).hexdigest() == row["source"]["sha256"],
            "theorem source changed during local execution")
    from .typed_premises_v2 import _from_verified_report
    return _from_verified_report(result, request["model"], local=True)


def authenticated_dirac(request, receiver, root, manifest, envelope):
    """Authenticate a detached matching record; do not label it local execution."""
    selected = dirac_subject(request)
    from ..federation.trust_policy_v2 import SUBJECT_FILE, verify_execution
    _, descriptor = strict_read(Path(receiver) / SUBJECT_FILE)
    require(canonical_bytes(descriptor) == selected.descriptor, "receiver selected a different actual Dirac model")
    result = verify_execution(receiver, root, manifest, envelope)
    require(canonical_bytes(strict_read(Path(receiver) / SUBJECT_FILE)[1]) == selected.descriptor,
            "receiver Dirac subject changed during intake")
    from .typed_premises_v2 import _from_verified_report
    return _from_verified_report(result, request["model"], local=False)
