"""Bind the A01 compiler drivers to the native application transition.

The ten original manifests pin the application release workflow, nine pin
the package metadata, and later manifests also pin earlier audit drivers.
Check the manifests and their entire original pin sets at the preserved
pre-release commit. Reproduce the 0.3.0 transition at its published commit,
then check the 0.4.0 baseline before applying the exact receipt-checker
changes and the 0.4.1 package version. All proofs, fixtures, drivers and
controls remain pinned.
"""
from pathlib import Path

PREVIOUS = "80a093c892fbaca2f6f4e3fbd479c52ea95af561"
READER = "verification/research/native_a01_provenance_v3.py"
NATIVE_030 = "399623db9407083eb9edebc9df31f9c349efe479"
READER_030 = "6a702f804bd01399752b24d3bbdba8b258f64ba6"
PACKAGE = "apps/permansson/application-successor/pyproject.toml"
PACKAGE_040 = "c528ac3f252f170def1b4815e8c6732250136d1d"
PACKAGE_041 = "b40d20c50b91eda7672dc8d9c5148ccdc906621b"
VERSION_FILE = "apps/permansson/application-successor/src/permansson_app/__init__.py"
VERSION_040 = "5a315c8aa8bfc668ac91812d5286ce26bf18f250"
VERSION_041 = "a215377937b8648fa69c3414904dd4d419d7bbc7"
BASE_040 = "758658e4b9c16447a5e725fad387b921bf9d456b"
READER_040 = "4039555a0f8b5e87369e2b1b2d331c846d8743e3"
RECEIPTS = "apps/permansson/application-successor/src/permansson_app/receipts/"
# Bind the shared comparison helper as well as the three existing A01 checkers.
# The historical manifests keep their original byte identities and cardinality.
CHECKER_CHANGES = {
    RECEIPTS + "__init__.py": ("e69de29bb2d1d6434b8b29ae775ad8c2e48c5391", "c77ce418ed3d1095d01bdb23de4f61fec79465db"),
    RECEIPTS + "cq1.py": ("e8e1dc72f1c235e56a2bcf6b5205fba29c8bf2f3", "339d742cfeca51f39d320b88f6fc2b4b2e29aaae"),
    RECEIPTS + "cq1_transport.py": ("a93a8e37c3e5a2c8495861a375c84120e939694f", "82800b16c2da989a36b93b1069869fa5d4888346"),
    RECEIPTS + "finite_survival.py": ("c3cad655eb488c17d1ba22cf691ea93766005700", "468ccb7a7a8facc12739f7127838c9c314b9fc5b"),
}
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
    git("merge-base", "--is-ancestor", PREVIOUS, NATIVE_030)
    git("merge-base", "--is-ancestor", NATIVE_030, BASE_040)
    git("merge-base", "--is-ancestor", BASE_040, head)
    paths = set(historical) | {manifest_path}
    before = _blobs(git, PREVIOUS, paths)
    if {path: before[path] for path in historical} != historical:
        raise ValueError("A01 source pins differ from the preserved manifest")
    providers = paths | set(TRANSITION) | {READER}
    released = _blobs(git, NATIVE_030, providers)
    if released != {**before, **TRANSITION, READER: READER_030}:
        raise ValueError("A01 source differs at the preserved 0.3.0 transition")
    transition = {**TRANSITION, PACKAGE: PACKAGE_040}
    providers.update(CHECKER_CHANGES)
    providers.add(VERSION_FILE)
    baseline = _blobs(git, BASE_040, providers)
    old_checkers = {path: old for path, (old, _) in CHECKER_CHANGES.items()}
    if baseline != {**before, **transition, READER: READER_040,
                    VERSION_FILE: VERSION_040, **old_checkers}:
        raise ValueError("A01 source differs at the preserved 0.4.0 transition")
    transition.update({path: new for path, (_, new) in CHECKER_CHANGES.items()})
    transition.update({PACKAGE: PACKAGE_041, VERSION_FILE: VERSION_041})
    current = _blobs(git, head, providers)
    if Path(__file__).read_bytes() != git("show", head + ":" + READER):
        raise ValueError("A01 transition reader differs from the checked source")
    for path, oid in {**before, **transition}.items():
        if current[path] != oid:
            raise ValueError("A01 source or native transition differs: " + path)
    report["native_release_transition"] = {
        "previous": PREVIOUS, "manifest_blob": before[manifest_path],
        "reader_blob": current[READER],
        "native_030": {"commit": NATIVE_030, "reader_blob": released[READER],
                       "package_blob": released[PACKAGE]},
        "native_040_package_blob": baseline[PACKAGE],
        "native_040": {"commit": BASE_040, "reader_blob": baseline[READER],
                       "version_blob": baseline[VERSION_FILE]},
        "native_041": {"package_blob": current[PACKAGE], "version_blob": current[VERSION_FILE]},
        "receipt_checkers": {p: {"previous": baseline[p], "current": current[p]}
                             for p in sorted(CHECKER_CHANGES)},
        "changed_pins": {p: {"previous": before[p], "current": current[p]}
                         for p in sorted(set(historical) & set(transition))},
    }
    return {path: transition.get(path, oid) for path, oid in historical.items()}
