"""Bind the A01 compiler drivers to the native application transition.

The ten original manifests pin the application release workflow, nine pin
the package metadata, and later manifests also pin earlier audit drivers.
Check the manifests and their entire original pin sets at the preserved
pre-release commit. Bind the release inputs and updated drivers separately
at the current source, leaving all proofs, fixtures and controls pinned.
"""
from pathlib import Path

PREVIOUS = "80a093c892fbaca2f6f4e3fbd479c52ea95af561"
READER = "verification/research/native_a01_provenance_v3.py"
TRANSITION = {
    ".github/workflows/application-release.yml":
        "7549c743f54f7a1c490745523d1b06c5fda0b27d",
    "apps/permansson/application-successor/pyproject.toml":
        "6b51657fdd2174b6072005036ffc709d1939f1ae",
    "verification/research/test_optimal_coupling_attainment_lean.py":
        "7917e5d36453b53b65c017076cf17dff892cffa7",
    "verification/research/test_pipeline_soundness_lean.py":
        "c026e279d74242a9787f2558f9841a4b03469750",
    "verification/research/test_composition_approx_quotient_lean.py":
        "15093a9aa8c89773165cdd0e5d3392e483c4711c",
    "verification/research/test_composition_belief_feasibility_lean.py":
        "617d18aa3ef2496dbd8f3e8b020d6a71438f524e",
    "verification/research/test_composition_belief_residence_lean.py":
        "5722bd0c96dda4daa844f02dbdf9fe6ec414d2f5",
    "verification/research/test_composition_bound_belief_lean.py":
        "cb76b99aa41279308ba2fe2dd264fa8678bb7823",
    "verification/research/test_composition_coarse_cq1_lean.py":
        "3d3a5fac6384e9dd2b5651aaf46e0a986fecc6ca",
    "verification/research/test_composition_property_budget_lean.py":
        "349170589cc6c58ccfe9eda0993c92d9acf7b963",
    "verification/research/test_composition_providers_lean.py":
        "30b7b6fe33a92cb8486f0bcb84010c4792c7fde6",
    "verification/research/test_composition_quotient_lean.py":
        "0a7a5a554e2770c57e3a04282406f3bb2a0b02d1",
    "verification/research/archive_successor_policy_v3.json":
        "12bb708af3a358645ab295c3ed62c2e00535083e",
}


def _blobs(git, revision, paths):
    entries = git("ls-tree", "-r", "-z", revision, "--", *sorted(paths))
    result = {}
    for entry in entries.split(b"\0"):
        if not entry:
            continue
        header, name = entry.decode("utf-8").split("\t", 1)
        mode, kind, oid = header.split()
        if (mode, kind) != ("100644", "blob") or name in result:
            raise ValueError("unexpected A01 provider mode, type or duplicate: " + name)
        result[name] = oid
    if set(result) != set(paths):
        raise ValueError("incomplete A01 source inventory at " + revision)
    return result


def current_source_pins(git, manifest_path, historical, report):
    """Derive exact current pins only after proving the whole previous binding."""
    head = report["head"]
    git("merge-base", "--is-ancestor", PREVIOUS, head)
    paths = set(historical) | {manifest_path}
    before = _blobs(git, PREVIOUS, paths)
    if {path: before[path] for path in historical} != historical:
        raise ValueError("A01 source pins differ from the preserved manifest")
    current = _blobs(git, head, paths | set(TRANSITION) | {READER})
    if Path(__file__).read_bytes() != git("show", head + ":" + READER):
        raise ValueError("A01 transition reader differs from the checked source")
    for path, oid in {**before, **TRANSITION}.items():
        if current[path] != oid:
            raise ValueError("A01 source or native transition differs: " + path)
    report["native_release_transition"] = {
        "previous": PREVIOUS, "manifest_blob": before[manifest_path],
        "reader_blob": current[READER],
        "changed_pins": {p: {"previous": before[p], "current": current[p]}
                         for p in sorted(set(historical) & set(TRANSITION))},
    }
    return {path: TRANSITION.get(path, oid) for path, oid in historical.items()}
