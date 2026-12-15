"""Refresh source-selection catalogues without manufacturing execution status.

Run after all implementation changes, before a clean commit and external
qualification freeze. Discovery enumerates real unittest methods; it does not
run them. Immutable plans and historical observation files are retained.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from verification.research import unified_integration_qualification as q

ROOT, AREA = q.ROOT, q.AREA
APP = "apps/permansson/application-successor/"
RUNTIME_KERNEL_HARNESS = "verification/research/runtime_pipeline_kernel_qualification_v2.py"
KERNEL_DISCRIMINATORS = tuple(f"I05.D{i:02d}" for i in range(1, 6))
# Pin the reviewed routing independently of the generated inventory. A real
# test in a different row is just as invalid as a test that does not exist.
CONTROL_MAP_SHA256 = "50efb77741ce3117550d4ed5fc0d70dcd9350817e12601f8ba9da3d118b64388"


def kernel_harness_mapping(control_id):
    return {"path": RUNTIME_KERNEL_HARNESS, "control_id": control_id,
            "execution": "DETACHED_REAL_KERNEL_OBSERVATION_REQUIRED",
            "qualified_by_default_test_discovery": False,
            "production_admitted": False}

# These additive implementations supplement the immutable workorder paths.
# A standalone kernel probe is not a default-suite pass or backend admission.
SUPPLEMENTAL_PATHS = {
    "I05": [
        "verification/research/xcomp/backend_review_v2.py",
        "verification/research/test_xcomp_backend_review_v2.py",
        "docs/operations/XCOMP_BACKEND_REVIEW_V2.md",
        APP + "src/permansson_app/federation/static_supervisor_candidate_v2.py",
        APP + "tests/test_static_supervisor_candidate_v2.py",
        APP + "docs/STATIC_SUPERVISOR_CANDIDATE.md",
        "verification/research/static_supervisor_kernel_qualification_v2.py",
        "verification/research/fixtures/static_supervisor_probe_v2.c",
        "verification/research/runtime_pipeline_kernel_qualification_v2.py",
        "verification/research/test_runtime_pipeline_kernel_qualification_v2.py",
        APP + "src/permansson_app/federation/runtime_closure_v2.py",
        APP + "src/permansson_app/federation/runtime_supervisor_candidate_v2.py",
        APP + "src/permansson_app/federation/whole_run_candidate_v2.py",
        APP + "tests/test_registered_pipeline_v2.py",
        APP + "docs/NATIVE_PIPELINE_CANDIDATE.md",
    ],
    "I06": [
        APP + "src/permansson_app/federation/registered_pipeline_v2.py",
        APP + "src/permansson_app/federation/exp_driver_source_v2.py",
        APP + "tests/test_registered_pipeline_v2.py",
        APP + "docs/NATIVE_PIPELINE_CANDIDATE.md",
    ],
    "I20": [APP + "src/permansson_app/successor_examples_v2.py",
            APP + "tests/test_successor_examples_v2.py",
            "verification/application_successor/native_release_policy.v1.json"],
    "I21": ["verification/application_successor/native_installed_qualification.py",
            "verification/application_successor/native_release_gate.py",
            "verification/research/test_native_application_release.py"],
    "I22": ["verification/research/xcomp/backend_review_v2.py",
            "verification/research/test_xcomp_backend_review_v2.py",
            "docs/operations/XCOMP_BACKEND_REVIEW_V2.md",
            "verification/research/xcomp/operational_v2.py",
            "verification/research/test_xcomp_operational_v2.py",
            "research/post_v201/compatibility/OPERATIONAL_DRIVER_V2.md"],
    "I23": ["verification/research/unified_replay_budget_v2.py",
            "verification/research/test_unified_replay_budget_v2.py",
            "docs/operations/UNIFIED_REPLAY_BUDGET_V2.md",
            "verification/research/archive_successor_policy_v3.json",
            "docs/operations/ARCHIVE_SUCCESSOR_CONTRACT_V3.md"],
    "I24": ["verification/research/historical_case_execution_v2.py",
            "verification/research/historical_case_review_intake_v2.py",
            "verification/research/test_historical_case_review_intake_v2.py",
            "docs/operations/HISTORICAL_CASE_REVIEW_V2.md",
            "verification/research/test_historical_x05_lean_v2.py",
            "verification/research/c11_stationary_execution.py",
            "verification/research/c11_verify_stationary.py",
            "verification/research/a01_finite_kr_fixture.json",
            "verification/research/test_x1_normalized_literal_mutation.py",
            "research/paper_closures/spec/verification/exact_checks.py",
            "research/paper_closures/spec/verification/validate_spec.py",
            "verification/research/test_historical_case_execution_v2.py",
            "verification/research/test_historical_direct_controls_v2.py",
            "verification/research/test_next03_dependent_three_stage.py",
            "verification/research/x1_commons.py",
            "verification/research/x1_normalized_literal_data.py",
            "research/paper_closures/spec/certificates/x1_exact_tables.json",
            "verification/research/test_historical_qm_controls_v2.py",
            "verification/research/test_next05_kernel_exact.py"],
    "I25": ["docs/operations/PUBLICATION_SEMANTIC_REVIEW_V2.md",
            "verification/research/test_publication_semantic_review_v2.py"],
    "I26": ["docs/operations/PUBLICATION_SEMANTIC_REVIEW_V2.md",
            "verification/research/test_publication_semantic_review_v2.py",
            "paper2/v2.1.0/README.md",
            "paper2/v2.1.0/publication_manifest.json",
            "docs/reference/v2.1.0/README.md"],
    "I27": ["verification/research/test_unified_scope_catalog_v2.py",
            "verification/research/unified_scope_catalog_v2.py"],
    "I29": ["paper2/addenda/countable-control-candidate/README.md"],
}

ALIASES = {
    "PermanssonResearch/PartialObservation/AdvancedControl/CompactMenu.lean": ["PermanssonResearch/PartialObservation/AdvancedControl/CountableBellman.lean"],
    "verification/research/test_composition_receiving_v2.py": [APP + "tests/test_composition_graph_v2.py", APP + "tests/test_registered_graph_v2.py"],
    "PermanssonResearch/Composition/EquilibriumPropertyPortV2.lean": ["PermanssonResearch/Composition/FiniteMarkedPathPortV2.lean"],
    APP + "src/permansson_app/proof/equilibrium_transport_v2.py": [APP + "src/permansson_app/proof/equilibrium_path_v2.py"],
    APP + "tests/test_r6_composition_v2.py": ["verification/research/test_equilibrium_path_v2.py", APP + "tests/test_registered_graph_v2.py"],
    "verification/research/test_r6_actual_law_v2.py": ["verification/research/test_equilibrium_path_v2.py", "verification/research/unified_installed_qualification.py"],
    "PermanssonResearch/Composition/ContinuousTimeIntervalPortV2.lean": ["PermanssonResearch/ContinuousTime/FullDomainIntervalPortV2.lean"],
    APP + "src/permansson_app/proof/ct_interval_v2.py": [APP + "src/permansson_app/proof/clock_margin_v2.py"],
    "verification/research/test_ct_actual_interval_v2.py": ["verification/research/test_clock_margin_v2.py", "verification/research/unified_installed_qualification.py"],
    APP + "tests/test_history_quotient_v2.py": ["verification/research/test_history_quotient_reflection_v2.py"],
    APP + "tests/test_benchmark_installed_v2.py": ["verification/research/test_benchmark_installed_v2.py"],
    "verification/research/test_benchmark_receiving_v2.py": ["verification/research/test_benchmark_installed_v2.py", "verification/research/unified_installed_qualification.py"],
    APP + "tests/test_candidate_legacy_regression_v2.py": [APP + "tests/test_successor_dispatch_v2.py", APP + "tests/test_packaging_metadata.py", APP + "tests/test_inventory.py"],
}

PACKAGE_SCOPE = {
    "I00": "Recovered original source and exact specification; canonical census implemented; actual PR154/PR155 replay required.",
    "I01": "Complete provider trees and historical pointers retained; release rights and provider execution remain separate.",
    "I02": "Strict typed wire values, canonical labels and explicit law/data distinctions implemented.",
    "I03": "Literal request/receipt/source proof binding, full declaration types and scoped authenticated-origin checks implemented.",
    "I04": "Separate pinned provider replay roots and loaded-closure checks implemented; foreign native execution requires actual observation.",
    "I05": "Static and pinned dynamic-runtime supervisors, immutable runtime closure, whole-run enclosing cgroup, independent guards, cumulative ledger and a standalone runtime-pipeline adversarial harness implemented as candidates. Trusted receiver and worker descendants share the enclosing domain; host-side decoding and publication preparation are charged through finalization. Actual kernel/lifetime/resource observations and independent admission remain required; default-suite unit controls do not discharge the standalone kernel matrix, and production external execution remains unadmitted.",
    "I06": "Pinned installed-artifact arithmetic intake, fixed native provider pipelines and separate exact rational/reference checks implemented, including validated-real scalar exponential and explicit conditional premises. The candidate can execute on a provisioned qualified host; public external execution remains gated pending actual whole-run qualification.",
    "I07": "Independent exact rational exponential enclosures and receiving correspondence source implemented.",
    "I08": "Finite count/mass/probability correspondence, half-L1 total variation and literal data preservation implemented.",
    "I09": "Complete observation-history laws, conditioning and hidden-monitor correspondence implemented.",
    "I10": "Finite compatibility fibers, structural identification and explicitly conditional sampling assurance implemented.",
    "I11": "Fixed R1-R5 graph packaged with typed parents, independent receiving checks and one cumulative work allowance.",
    "I12": "R6 complete finite state-marked path score port and registered graph edge implemented. Realized action marks outside the selected state-function scope remain unsupported.",
    "I13": "R7 actual common-clock endpoint/signed/killed enclosures across complete finite starts and rational mixtures implemented, including graph conjunction.",
    "I14": "Rational labeled-history receiving receipts and stable quotient/property distinctions implemented.",
    "I15": "Finite complete-policy belief law receipts and original chronology correspondence implemented; general evidence remains premise-specific.",
    "I16": "Literal exact/count identified-set receipts implemented; coverage theorem retains the actual marginal count-law premise and checker rejection event.",
    "I17": "Original full X1 and AE benchmark sources and independent installed candidate recomputation packaged.",
    "I18": "Nonfinite theorem/premise evidence and two constructed real Dirac receiving instances implemented; no unrestricted solver.",
    "I19": "Six source adapters and provenance/transform/coverage checks implemented as evidence-only intake.",
    "I20": "Twenty native profiles, thirty profile/mode pairs and forty-seven literal fixtures are exposed by application 0.3.0 and permansson-native. The legacy 26-profile interface and V2 wire authority fields are preserved. The separate native engineering release policy requires actual installed qualification and owner-dispatched publication; this portfolio source ledger does not supply either.",
    "I21": "Versioned native 0.3.0 qualification checks both Python minors and both distribution routes, the full application method inventory and literal examples. Detached receiving-proof observations remain separate from software publication. The historical v2 qualifier retains its exact 0.2.0 metadata pins and rejects new metadata rather than rewriting the old contract.",
    "I22": "Ten compatibility slices, thirteen exact tuples, S0-S6 evidence and reverse-consumer invalidation implemented. The operational driver freezes real provider roots, plans and policies, executes fixed native/receiving/reference adapters and records failures. A full thirteen-tuple execution, installed-artifact observations and independent review remain separate requirements.",
    "I23": "The full-portfolio workflow/release candidate remains inactive. The native application has a separate owner-engineering policy v3 transition for the existing manual release workflow, retaining the 26-workflow set, required contexts and sole publisher. Source preparation is not a dispatched release or full-portfolio activation.",
    "I24": "Fifty-six historical dossiers, detached role review and case-level intake, and native 259-declaration exporter implemented. Fresh export from 137 owning modules and current independent decisions are required for the selected source.",
    "I25": "Complete statement/source crosswalk and targeted primary-text comparisons implemented; unreviewed literature rows remain open.",
    "I26": "Versioned author manuscript and reference guide 2.1.0, concordance, numerical companions, repeat-build and PDF inspection evidence are prepared separately from publication delivery. The earlier next-edition candidate and historical manuscript bodies retain their original bytes; neither edition supplies independent scholarly acceptance.",
    "I27": "The freeze binds methods, source, runtime and compiled closure. Execution maps both complete method records to the planned controls. Host, historical, independent and merged-main evidence remain separate.",
    "I28": "Selected optional deterministic state-dependent holding-law subclass: positive uniform dwell bound, embedded renewal arrivals, nonexplosion, measurable physical path pushforward, source-space through-time retention, first exit and clock comparisons. Embedded self-transitions are not asserted to be visible jumps; no general semi-Markov or PDMP solver is claimed.",
    "I29": "Selected optional countable-action subclass: measurable feasible sections, pointwise nonempty menus, measurable positive-epsilon selection, bounded finite-horizon kernel values and accumulated policy error. Exact attainment, weak continuity, compact-action generality and unrestricted POMDP identification are not inferred.",
    "I30": "Bounded real affine-polytope outer-set certificates and receiving proofs implemented; no claim that finite enumeration represents an arbitrary continuum.",
}


def load(name):
    return json.loads((AREA / name).read_bytes())


def write(name, value):
    (AREA / name).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def discover(*, python=None):
    result = {}
    with tempfile.TemporaryDirectory(prefix="permansson-scope-discovery-") as temporary:
        for area in q.AREAS:
            path = Path(temporary) / (area + ".json")
            subprocess.run([str(python or sys.executable), "-B", "-m", q.__name__, "_suite", "--area", area,
                            "--output", str(path)], cwd=ROOT, check=True, timeout=300)
            result[area] = json.loads(path.read_bytes())["methods"]
    return result


def check_controls(work, crosswalk, methods):
    q.require(sha256(q.canonical(crosswalk)).hexdigest() == CONTROL_MAP_SHA256,
              "control routes or evidence scope differ from the reviewed mapping")
    expected = [(p["id"], d) for p in work["work_packages"] for d in p["mandatory_discriminators"]]
    rows = crosswalk["rows"]
    q.require(len(rows) == len(expected) and len({r["id"] for r in rows}) == len(expected), "control inventory missing or duplicated")
    for row, (package, discriminator) in zip(rows, expected):
        q.require((row["id"], row["package"], row["requirement"]) ==
                  (discriminator["id"], package, discriminator["requirement"]), "planned control replaced")
        q.require(row.get("independent_acceptance") is False, "control mapping cannot claim review")
        if row["id"] in KERNEL_DISCRIMINATORS:
            q.require(row.get("runtime_kernel_harness") == kernel_harness_mapping(row["id"])
                      and (ROOT / RUNTIME_KERNEL_HARNESS).is_file(),
                      "runtime kernel harness mapping missing or changed")
        for item in row["actual_tests"] + row["supporting_tests"]:
            q.require(item["area"] in methods and item["method"] in methods[item["area"]], "mapped method was removed or substituted")
            expected_path = q.AREAS[item["area"]] + "/" + item["method"].split(".")[0] + ".py"
            q.require(item["path"] == expected_path and (ROOT / expected_path).is_file(), "mapped source path differs")
    return rows


def selected_controls(policy):
    """Recheck the mapping when freezing and consuming the actual selection."""
    q.require(policy["control_crosswalk_sha256"] == q.digest(AREA / "control_crosswalk.v2.json"),
              "selection uses a different control crosswalk")
    rows = check_controls(load("workorders.v2.json"), load("control_crosswalk.v2.json"),
                          policy["test_methods"])
    q.require(policy["control_ids"] == [r["id"] for r in rows], "control selection changed")
    return rows


def control_execution(source, policy, records):
    """Bind successful method observations to their limited scope, never to approval."""
    rows = selected_controls(policy)
    q.require(set(records) == set(q.AREAS), "both execution areas are required")
    for area in q.AREAS:
        q.observed_methods(policy["test_methods"][area], records[area])
    def observed(items):
        return [{**item, "outcome": records[item["area"]]["outcomes"][item["method"]]}
                for item in items]
    result = []
    for row in rows:
        outcome = "MAPPED_METHODS_OBSERVED"
        if row["id"] in KERNEL_DISCRIMINATORS:
            outcome = "REAL_KERNEL_OBSERVATION_REQUIRED"
        elif row["status"] == "PARTIAL_AUTOMATED_CONTROL_WITH_SEPARATE_REVIEW":
            outcome = "PARTIAL_METHODS_OBSERVED_REVIEW_REQUIRED"
        result.append({"id": row["id"], "package": row["package"], "scope": row["scope"],
                       "requirement": row["requirement"], "status": outcome,
                       "actual_tests": observed(row["actual_tests"]),
                       "supporting_tests": observed(row["supporting_tests"])})
    return {"format": "Permansson.UnifiedControlExecution.v2", "source": source,
            "control_crosswalk_sha256": policy["control_crosswalk_sha256"],
            "rows": result, "authority": dict(q.AUTHORITY)}


def selected_modules():
    paths = q._git(ROOT, "diff", "--name-only", q.BASE, "--", "PermanssonResearch").decode().splitlines()
    return sorted(p[:-5].replace("/", ".") for p in paths if p.endswith(".lean") and (ROOT / p).is_file())


def build(methods):
    work, crosswalk = load("workorders.v2.json"), load("control_crosswalk.v2.json")
    controls = check_controls(work, crosswalk, methods)
    modules = selected_modules()
    q.require(modules, "stage changed research modules before selecting scope")
    scope = {"format": "Permansson.UnifiedQualificationScope.v2", "status": "SOURCE_SELECTION_NOT_EXECUTION",
             "baseline": q.BASE, "lean_targets": list(q.TARGETS), "new_theorem_modules": modules,
             "module_selection": "Every added or modified research Lean module versus baseline; complete roots are separately built.",
             "test_methods": methods, "external_gates": list(q.EXTERNAL_GATES),
             "control_crosswalk_sha256": q.digest(AREA / "control_crosswalk.v2.json"),
             "control_ids": [r["id"] for r in controls], "optional_selected": ["I28", "I29", "I30"],
             "optional_not_admitted": [], "authority": dict(q.AUTHORITY)}
    packages, dispositions = [], []
    for package in work["work_packages"]:
        ident = package["id"]
        rows = [r for r in controls if r["package"] == ident]
        actual_paths = []
        for proposed in package["proposed_paths"]:
            present = (ROOT / proposed).is_file() or (ROOT / proposed).is_dir()
            equivalents = ALIASES.get(proposed, [])
            q.require(all((ROOT / p).exists() for p in equivalents), "alternative implementation path missing")
            paths = [proposed] if present else equivalents
            disposition = ("SOURCE_PRESENT" if present else "IMPLEMENTED_AT_VERSIONED_PATHS" if equivalents else
                           "OPTIONAL_RESEARCH_NOT_ADMITTED" if ident in ("I28", "I29") else "SOURCE_PATH_PENDING")
            dispositions.append({"package": ident, "proposed": proposed, "disposition": disposition, "actual_paths": paths})
            actual_paths.extend(paths)
        supplemental = SUPPLEMENTAL_PATHS.get(ident, [])
        q.require(all((ROOT / path).is_file() for path in supplemental),
                  "supplemental candidate source path missing")
        actual_paths.extend(supplemental)
        packages.append({"id": ident, "title": package["title"], "depends_on": package["depends_on"],
                         "optional_research": package["optional_research"], "scope": PACKAGE_SCOPE[ident],
                         "current_status": ("SCOPED_OPTIONAL_SOURCE_PENDING_DETACHED_QUALIFICATION" if ident in ("I28", "I29") else
                                            "WHOLE_RUN_AND_RUNTIME_CANDIDATE_PENDING_KERNEL_QUALIFICATION" if ident == "I05" else
                                            "SOURCE_IMPLEMENTED_QUALIFICATION_GATES_SEPARATE"),
                         "source_paths": sorted(set(actual_paths)), "control_ids": [r["id"] for r in rows],
                         "controls_without_executable_test": [r["id"] for r in rows if not r["actual_tests"]],
                         "compiled": "DETACHED_OBSERVATION_REQUIRED", "independent_acceptance": False})
    ledger = {"format": "Permansson.Research.UnifiedEffectiveStatus.v2", "baseline": q.BASE,
              "old_workspace": "RECOVERED_EXACT_ORIGINAL_SOURCE_CHECKPOINT", "recovery_record": "recovered_workspace.v2.json",
              "planning_source": "workorders.v2.json", "previous_reports_not_execution_evidence": True,
              "prior_reconstruction_ledger": "recovery_history/effective_status.reconstructed-4ca5308.json",
              "packages": packages, "independent_acceptance": False, "production_activation": False, "publication_authorized": False}
    obligation = {"format": "Permansson.UnifiedObligationCrosswalk.v2", "planning_source": "workorders.v2.json",
                  "master_work_order_dispositions": work["master_work_order_disposition_index"],
                  "original_n00_n17": work["n00_n17_original_work_orders"], "original_xcomp": work["xcomp_original_work_orders"],
                  "path_dispositions": dispositions, "control_crosswalk": "control_crosswalk.v2.json",
                  "status": "IMPLEMENTATION_SELECTION_WITH_EXPLICIT_EXECUTION_AND_RESEARCH_GAPS"}
    manifest = {"format": "Permansson.UnifiedCandidateManifest.v2", "baseline": q.BASE,
                "status": "SOURCE_CANDIDATE_REQUIRES_DETACHED_EXACT_HEAD_QUALIFICATION", "source_commit": None,
                "source_identity_policy": "The committed head/tree and complete byte inventory are measured outside the checkout after committing.",
                "specification_sha256": {name: q.digest(AREA / name) for name in ("plan.v2.md", "workorders.v2.json")},
                "candidate_profiles_resource": APP + "src/permansson_app/data/successor_candidate_registry.v2.json",
                "literal_examples_resource": APP + "src/permansson_app/data/successor_candidate_examples.v2.json",
                "new_theorem_modules": modules, "test_method_counts": {a: len(v) for a, v in methods.items()},
                "packages": [p["id"] for p in packages], "control_ids": [r["id"] for r in controls],
                "automatic_control_gaps": [r["id"] for r in controls if not r["actual_tests"]],
                "external_gates": list(q.EXTERNAL_GATES), "authority": dict(q.AUTHORITY)}
    return {"qualification_scope.v2.json": scope, "effective_status.v2.json": ledger,
            "obligation_crosswalk.v2.json": obligation, "candidate_manifest.v2.json": manifest}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args(argv)
    results = build(discover())
    if args.write:
        history = AREA / "recovery_history/effective_status.reconstructed-4ca5308.json"
        if not history.exists():
            history.parent.mkdir(parents=True, exist_ok=True)
            history.write_bytes((AREA / "effective_status.v2.json").read_bytes())
        for name, value in results.items(): write(name, value)
    else:
        for name, value in results.items():
            q.require(load(name) == value, "selection catalogue is stale: " + name)
    print(json.dumps({"status": "SOURCE_SELECTION_WRITTEN" if args.write else "SOURCE_SELECTION_CURRENT",
                      "methods": results["candidate_manifest.v2.json"]["test_method_counts"]}, sort_keys=True))


if __name__ == "__main__":
    main()
