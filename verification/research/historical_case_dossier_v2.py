"""Reproducible 45+11 source dossiers and detached, role-scoped review checks.

This module preserves the original 290 declaration occurrences (224 distinct)
and the later 35 declarations, in addition to the narrower Tranche10 selected
name probe. Source presence, a parsed type transcript, and an authenticated
reviewer statement are separate facts. None changes historical acceptance.

Review policy bytes and their expected digest MUST come from receiver-owned
configuration, independently of the submitted envelope. The receiver supplies
the exact repository/PR/run/attempt/check/source/evidence scope and complete
source-author identities. A signature authenticates the owner's roster entry;
it cannot discover undisclosed conflicts or establish mathematical relevance.
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter
import hashlib
import json
from pathlib import Path, PurePosixPath
import re

ROOT = Path(__file__).resolve().parents[2]
AREA = "research/post_v201/unified_integration/"
TARGET = AREA + "certification_target.v2.json"
CROSSWALK = AREA + "case_evidence_crosswalk.v2.json"
SPEC = "verification/research/certification_addenda_20261120/Tranche10_All56_Named_Source_Spec.json"
SOURCE_MAP = "research/paper_closures/post_merge_112/acceptance_case_source_map.json"
CLAIM_MAP = "research/paper_closures/post_merge_112/claim_declaration_map.json"
CRITERIA = "research/paper_closures/spec/registries/acceptance_tests.json"
DECISIONS = "research/paper_closures/post_merge_112/acceptance_decisions.json"
COUNTS = {"original_45/PENDING": 15, "original_45/PARTIAL_SCOPE": 30,
          "later_11/SOURCE_PRESENT_REVIEW_PENDING": 11}
ROLES = {"engineering", "mathematical", "scholarly", "empirical"}
SHA40 = re.compile(r"[0-9a-f]{40}\Z")
SHA256 = re.compile(r"[0-9a-f]{64}\Z")
FQN = re.compile(r"[A-Za-z_][A-Za-z_0-9'.]*(?:\.[A-Za-z_][A-Za-z_0-9']*)+\Z")
IDENTIFIER = re.compile(r"[a-z0-9][a-z0-9_.-]{0,119}\Z")
ORIGINAL_CASE_IDS = (
    "X-01 X-02 X-03 X-04 X-05 X-06 S-01 S-02 M-01 M-02 F-01 F-02 F-03 F-04 F-05 "
    "Q-01 Q-02 Q-03 Q-04 Q-05 A-01 A-02 A-03 A-04 A-05 D-01 D-02 D-03 D-04 D-05 "
    "D-06 D-07 D-08 D-09 C11-01 C11-02 C-01 B-01 B-02 XPLUS-01 E-01 E-02 E-03 E-04 E-05"
).split()
CASE_KEYS = {"original_45/" + k for k in ORIGINAL_CASE_IDS} | {
    "later_11/" + k for k in "Q1 Q2 Q3 M1 M2 M3 N1 N2 N3 D8 D9".split()}

# These are candidate relevance mappings, never reports that a test ran.
LATER_CONTROLS = {
    "Q1": [("test_final04_source_lean", "test_canonical_source_and_full_margin", "COMPILER_SOURCE"),
           ("test_historical_qm_controls_v2", "test_q1_missing_initial_or_row_domination", "SEMANTIC_NEGATIVE")],
    "Q2": [("test_final04_source_lean", "test_canonical_source_and_full_margin", "COMPILER_SOURCE"),
           ("test_historical_qm_controls_v2", "test_q2_incomplete_image_or_one_arm_budget", "SEMANTIC_NEGATIVE")],
    "Q3": [("test_final04_source_lean", "test_actual_kernel_witness_examples_and_axioms", "COMPILER_SOURCE"),
           ("test_historical_qm_controls_v2", "test_q3_wrong_literal_or_nonintertwining_source", "SEMANTIC_NEGATIVE")],
    "M1": [("test_final05_measurable_lean", "test_full_original_margin_compiler_axioms", "COMPILER_SOURCE"),
           ("test_historical_qm_controls_v2", "test_m1_wrong_opponent_or_correlated_actions", "SEMANTIC_NEGATIVE")],
    "M2": [("test_final05_measurable_lean", "test_full_original_margin_compiler_axioms", "COMPILER_SOURCE"),
           ("test_historical_qm_controls_v2", "test_m2_dirac_substitution_or_missing_minimizer", "SEMANTIC_NEGATIVE")],
    "M3": [("test_final05_measurable_lean", "test_matched_asymmetric_source_witnesses", "COMPILER_SOURCE"),
           ("test_historical_qm_controls_v2", "test_m3_changed_world_or_missing_swap_pullback", "SEMANTIC_NEGATIVE")],
    "N1": [("test_final06_native_class_lean", "test_real_native_class_source_signatures_and_axioms", "COMPILER_SOURCE"),
           ("test_final06_native_class_lean", "test_false_transition_arc_rejected_semantically", "SEMANTIC_NEGATIVE")],
    "N2": [("test_final06_actual_score_lean", "test_source_signatures_and_axioms", "COMPILER_SOURCE"),
           ("test_final06_actual_score_lean", "test_false_native_cycle_score_rejected_semantically", "SEMANTIC_NEGATIVE"),
           ("test_final06_phaseblind_original", "test_exact_policy_scores_not_just_orbit_table", "EXACT_CHECK"),
           ("test_final06_phaseblind_original", "test_lean_original_canonical_expected_scores_and_axioms", "COMPILER_SOURCE"),
           ("test_final06_phaseblind_original", "test_false_unrestricted_optimum_is_rejected_mathematically", "SEMANTIC_NEGATIVE")],
    "N3": [("test_final06_c11_evaluator", "test_named_compiler_and_transitive_axioms", "COMPILER_SOURCE"),
           ("test_final06_c11_evaluator", "test_false_stationarity_accepted_mutant_rejected", "SEMANTIC_NEGATIVE")],
    "D8": [("test_final_d08_admission", "test_positive_signatures_and_axioms", "COMPILER_SOURCE"),
           ("test_final_d08_admission", "test_false_frozen_joint_admission_is_semantic_mutant", "SEMANTIC_NEGATIVE")],
    "D9": [("test_final_d09_multichain", "test_exact_expected_score_not_score_of_expected_law", "EXACT_CHECK"),
           ("test_final_d09_multichain", "test_compiled_distinct_physical_classes_and_nonlinear_lemma", "COMPILER_SOURCE"),
           ("test_final_d09_multichain", "test_wrong_barycenter_literal_fails_for_mathematical_reason", "SEMANTIC_NEGATIVE"),
           ("test_final_d09_multichain", "test_wrong_single_mixed_canonical_score_cannot_be_five_sixths", "SEMANTIC_NEGATIVE")],
}

# The source map is immutable. Keep its references and record narrower
# relevance here so a related check cannot discharge the literal criterion.
LIMITED_CONTROLS = {
    ("original_45/X-01", "test_actual_kernel_equality_rejects_normalized_wrong_row"):
        "The separate Python row and the Lean corner equality use different coordinates.",
    ("original_45/X-05", "test_new_world_learning"):
        "The driver changes the update input, but its per-method trace changes the learner flag.",
    ("original_45/Q-03", "test_a2_15_seeded_exact_rational_primitive_rows"):
        "Seeded primitive inequalities do not check saturation on the dependent history.",
    ("original_45/Q-03", "test_Q_03_false_independent_error_mass"):
        "9/20 is the additive complement, not the product of unconditional marginals.",
    ("original_45/Q-04", "test_both_error_sides"):
        "A scalar reporting budget does not measure intervention visits.",
    ("original_45/Q-04", "test_Q_04_false_zero_intervention_report_error"):
        "The false reporting inequality does not omit a treated visit.",
    ("original_45/Q-05", "test_wrong_original_effect_cannot_compile"):
        "A wrong discounted effect does not test the forever-survival event.",
    ("original_45/Q-05", "test_unproved_source_domination_cannot_be_ignored"):
        "A domination premise does not test transfer of exact invariance.",
    ("original_45/Q-05", "test_actual_baseline_nonzero_atom_cannot_be_erased"):
        "A single baseline atom does not test repeated leakage.",
    ("original_45/D-07", "test_deterministic_robust_value_zero"):
        "A static robust value does not compute survival under leakage.",
    ("original_45/D-08", "test_actual_original_margin_control_and_false_mutant"):
        "Only the joint has positive OR margin in the fine grammar. This is separate from admission.",
    ("original_45/D-09", "test_exact_policy_scores_not_just_orbit_table"):
        "The phase-blind policy comparison uses a different model.",
    ("original_45/D-09", "test_exact_expected_score_not_score_of_expected_law"):
        "The nonlinear comparison uses different descriptor values for the two classes.",
    ("original_45/D-09", "test_wrong_single_mixed_canonical_score_cannot_be_five_sixths"):
        "The mixed-law score does not test loss of physical identity under a shared descriptor.",
    ("original_45/E-04", "test_E_04_false_zero_shift_inverse"):
        "A singular zero-shift inverse is the E-03 boundary.",
    ("later_11/N3", "test_false_stationarity_accepted_mutant_rejected"):
        "The corrupted receipt tests stationarity before nonlinear evaluation.",
}

# Each pair selects an exact positive and a distinct semantic negative.
DIRECT_CONTROLS = {
    "original_45/X-01": ("test_x01_all_eight_kernels_match_complete_rows",
                         "test_x01_normalized_substitution_changes_the_same_row"),
    "original_45/X-05": ("test_x05_learner_reset_changes_only_next_memory",
                         "test_x05_wrong_world_reset_timing_or_component"),
    "original_45/Q-03": ("test_realized_good_history_and_retained_product",
                         "test_q03_unconditional_independence_loses_retained_mass"),
    "original_45/Q-04": ("test_q04_treated_path_pays_the_only_defect",
                         "test_q04_baseline_visits_cannot_pay_treated_error"),
    "original_45/Q-05": ("test_q05_discounted_charge_for_tiny_leakage",
                         "test_q05_small_row_tv_does_not_transfer_forever_survival"),
    "original_45/D-07": ("test_d07_safe_prefixes_match_geometric_bellman_values",
                         "test_d07_finite_survival_is_not_a_fixed_point"),
    "original_45/D-08": ("test_d08_admitted_overlap_and_update_rows",
                         "test_d08_illegal_and_conflicting_selections_have_no_certified_row"),
    "original_45/D-09": ("test_d09_shared_targets_keep_both_physical_classes",
                         "test_d09_descriptor_key_collision_discards_class_mass"),
    "original_45/E-04": ("test_e04_compatible_preimages_and_positive_block",
                         "test_e04_missing_range_and_exceptional_cancellation"),
    "later_11/N3": ("test_n3_periodic_score_from_stationary_weights",
                    "test_n3_stationary_mass_or_barycenter_is_not_the_score"),
}
DIRECT_FILE = "verification/research/test_historical_direct_controls_v2.py"
STAGES_FILE = "verification/research/test_next03_dependent_three_stage.py"
CASE_REPLAYS = {
    "original_45/X-01": ("test_x1_normalized_literal_mutation", "test_complete_stochastic_mutation_live_lean",
                         "SEMANTIC_NEGATIVE"),
    "original_45/Q-03": ("test_cert_tranche10_five_case_scope_addendum",
                         "test_q03_dependent_actual_measure_event_tv", "COMPILER_SOURCE"),
    "original_45/Q-04": ("test_cert_tranche10_five_case_scope_addendum",
                         "test_q04_intervention_reaches_bad_row", "COMPILER_SOURCE"),
    "original_45/D-08": ("test_cert_tranche9_d08_d06_scope_addendum",
                         "test_d08_certified_overlap_and_restricted_admission", "COMPILER_SOURCE"),
    "original_45/D-09": ("test_cert_tranche8_f01_d09_scope_addendum",
                         "test_d09_physical_classes_and_distinct_phaseblind_model", "COMPILER_SOURCE"),
}


# Further case-specific evidence. Preserve historical methods and scope notes.
SUPPLEMENTAL_CONTROLS = {
    "original_45/X-02": (
        ("test_benchmark_installed_v2",
         "test_full_x1_tables_and_occupation_targets", "EXACT_CHECK"),
        ("test_historical_direct_controls_v2",
         "test_x02_literal_initial_and_successor_equations", "EXACT_CHECK"),
        ("test_historical_direct_controls_v2",
         "test_x02_unchanged_inputs_reject_bad_initial_and_successor_cells", "SEMANTIC_NEGATIVE"),
    ),
    "original_45/X-03": (
        ("test_historical_direct_controls_v2",
         "test_x03_literal_effects_minima_and_all_attainers", "EXACT_CHECK"),
    ),
    "original_45/X-04": (
        ("test_historical_direct_controls_v2",
         "test_x04_equal_minimum_does_not_authorize_lost_tied_start", "SEMANTIC_NEGATIVE"),
    ),
    "original_45/X-05": (
        ("test_historical_x05_lean_v2",
         "test_x05_fixed_learner_false_world_timing_live_lean", "SEMANTIC_NEGATIVE"),
    ),
    "original_45/F-01": (
        ("test_cert_tranche8_f01_d09_scope_addendum",
         "test_f01_original_swap_private_updates_and_fin3", "COMPILER_SOURCE"),
    ),
    "original_45/F-02": (
        ("test_endogenous_clock",
         "test_retained_clock_actual_treated_action", "EXACT_CHECK"),
    ),
    "original_45/F-05": (
        ("test_final_f05_positive_scm_lean",
         "test_compiled_positive_nonvacuous_identification_and_axioms", "COMPILER_SOURCE"),
    ),
    "original_45/Q-02": (
        ("test_e1_approx_quotient",
         "test_horizon_zero", "EXACT_CHECK"),
        ("test_e1_approx_quotient",
         "test_initial_law_lift_is_needed", "SEMANTIC_NEGATIVE"),
        ("test_e1_approx_quotient",
         "test_zero_defect", "EXACT_CHECK"),
        ("test_e1_approx_quotient",
         "test_exact_prefix_tv_and_bounds", "EXACT_CHECK"),
        ("test_e1_approx_quotient",
         "test_defect_equals_eps", "EXACT_CHECK"),
        ("test_e1_approx_quotient",
         "test_zero_prefix_tv_every_horizon", "EXACT_CHECK"),
    ),
    "original_45/Q-05": (
        ("test_paper_infinite_safety_lean",
         "test_actual_infinite_safety_audit", "COMPILER_SOURCE"),
    ),
    "original_45/C11-01": (
        ("test_lane_c11_stationary",
         "test_01_one_state", "EXACT_CHECK"),
        ("test_lane_c11_stationary",
         "test_04_two_absorbers_and_transient_split", "EXACT_CHECK"),
    ),
    "original_45/C11-02": (
        ("test_historical_direct_controls_v2",
         "test_c11_02_replace_bottom_class_by_transient_state", "SEMANTIC_NEGATIVE"),
        ("test_lane_c11_stationary",
         "test_08_forged_balance_after_hash_repair", "SEMANTIC_NEGATIVE"),
        ("test_lane_c11_stationary",
         "test_16_same_length_duplicate_replaces_missing_class", "SEMANTIC_NEGATIVE"),
    ),
    "original_45/B-02": (
        ("test_cert_tranche10_five_case_scope_addendum",
         "test_b02_incomparable_minima_and_local_transport", "COMPILER_SOURCE"),
    ),
    "original_45/M-02": (
        ("test_cert_tranche10_five_case_scope_addendum",
         "test_m02_actual_marked_history_and_autonomy", "COMPILER_SOURCE"),
    ),
    "original_45/D-05": (
        ("test_cert_tranche10_five_case_scope_addendum",
         "test_d05_actual_rectangular_game_value", "COMPILER_SOURCE"),
    ),
    "original_45/D-06": (
        ("test_cert_tranche9_d08_d06_scope_addendum",
         "test_d06_reachable_augmented_belief_and_information_scope", "COMPILER_SOURCE"),
    ),
    "original_45/A-01": (
        ("test_a01_finite_kr_complementarity",
         "test_literal_primal_and_dual", "EXACT_CHECK"),
        ("test_a01_finite_kr_complementarity",
         "test_gap_identity_for_whole_rational_grid", "EXACT_CHECK"),
    ),
    "original_45/D-02": (
        ("test_d2_residence",
         "test_entry_deadline_and_completion_deadline_differ", "EXACT_CHECK"),
    ),
}


class DossierError(ValueError):
    pass


def need(condition, message):
    if not condition:
        raise DossierError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def object_digest(value):
    """Versioned documentary digest, not a substitute for raw artifact hashes."""
    return digest(json.dumps(value, ensure_ascii=False, sort_keys=True,
                             separators=(",", ":"), allow_nan=False).encode("utf-8"))


def exact(value, fields, label):
    need(type(value) is dict and set(value) == set(fields.split()), "invalid " + label)
    return value


def read_json(raw, max_bytes=8_000_000):
    need(type(raw) is bytes and 0 < len(raw) <= max_bytes, "unbounded JSON input")
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "duplicate JSON key")
            result[key] = value
        return result
    def no_float(_):
        raise DossierError("noninteger JSON number")
    try:
        return json.loads(raw, object_pairs_hook=pairs, parse_float=no_float,
                          parse_constant=no_float)
    except (ValueError, UnicodeError, RecursionError) as exc:
        raise DossierError("invalid bounded JSON") from exc


def source_file(root, relative):
    need(type(relative) is str and "\\" not in relative, "invalid source path")
    rel = PurePosixPath(relative)
    need(not rel.is_absolute() and rel.as_posix() == relative and
         bool(rel.parts) and all(part not in ("", ".", "..") for part in rel.parts),
         "noncanonical source path")
    path = root / relative
    need(not any(p.is_symlink() for p in (path, *path.parents) if p != root.parent),
         "source path must not use symlinks")
    need(path.is_file() and path.resolve().is_relative_to(root.resolve()) and
         path.stat().st_size <= 8_000_000, "source file unavailable or too large")
    return path


def method_ref(root, path, method, role):
    """Resolve an actual unittest method without importing or executing it."""
    raw = source_file(root, path).read_bytes()
    tree = ast.parse(raw.decode("utf-8-sig"))
    matches = [(node.name, child) for node in tree.body if isinstance(node, ast.ClassDef)
               for child in node.body if isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef))
               and child.name == method]
    need(len(matches) == 1, "missing or ambiguous named test: " + path + ":" + method)
    owner, node = matches[0]
    return {"test_id": path[:-3].replace("/", ".") + "." + owner + "." + method,
            "path": path, "method": method, "role": role,
            "source_sha256": digest(raw), "source_line": node.lineno,
            "status": "SOURCE_RESOLVED_NOT_EXECUTION_OR_RELEVANCE_REVIEW"}


def build_dossier(root=ROOT):
    """Rebuild the source-only baseline docket; this does not execute Lean/tests."""
    from verification.research.paper_closure_analytic_audit import declarations
    root = Path(root)
    target_raw = source_file(root, TARGET).read_bytes()
    target = read_json(target_raw)
    need(target.get("format") == "Permansson.HistoricalCertificationTarget.v2" and
         target.get("status") == "ENGINEERING_CANDIDATE_NOT_CERTIFIED" and
         target.get("review_authority") == "UNCONFIGURED" and
         target.get("independent_acceptance_changes") == 0,
         "target cannot grant review or acceptance")
    inputs = {}
    for path, pin in target["historical_inputs_sha256"].items():
        raw = source_file(root, path).read_bytes()
        need(digest(raw) == pin, "historical input changed: " + path)
        if path.endswith(".json"):
            inputs[path] = read_json(raw)
    spec, original = inputs[SPEC], inputs[SOURCE_MAP]
    criteria = {c["id"]: c for c in inputs[CRITERIA]["cases"]}
    originals = {c["case_id"]: c for c in original["cases"]}
    claims = {c["claim_id"]: c for c in inputs[CLAIM_MAP]["claims"]}
    decisions = {c["case_id"]: c for c in inputs[DECISIONS]["cases"]}
    need(len(originals) == len(original["cases"]) == len(criteria) == 45,
         "original criterion/source coverage changed")
    need(len(claims) == 11 and set(claims) == set(LATER_CONTROLS), "later source map incomplete")
    cases = spec["cases"]
    need([c["key"] for c in cases] == target["case_keys"] and len(cases) == 56 and
         set(target["case_keys"]) == CASE_KEYS, "missing or conflated frozen case")
    need(dict(Counter(c["family"] + "/" + c["frozen_status"] for c in cases)) == COUNTS,
         "frozen acceptance distribution changed")
    for path, pin in spec["frozen_source_sha256"].items():
        need(digest(source_file(root, path).read_bytes()) == pin,
             "Tranche10 selected historical source changed: " + path)
    source_cache = {}
    def declaration(path, requested, pin):
        if path not in source_cache:
            raw = source_file(root, path).read_bytes()
            source_cache[path] = (digest(raw), declarations(raw.decode("utf-8-sig")))
        actual_pin, names = source_cache[path]
        need(actual_pin == pin, "historical declaration source hash changed: " + path)
        matches = [n for n in names if n == requested or n.endswith("." + requested)]
        need(len(matches) == 1 and FQN.fullmatch(matches[0]),
             "historical declaration missing or ambiguous: " + requested)
        return {"declaration": matches[0], "source": path, "source_sha256": pin,
                "type_and_premises": {"status": "CURRENT_KERNEL_EXPORT_REQUIRED",
                                      "elaborated_type": None, "transitive_axioms": None}}
    rows = []
    all_names = set()
    need(set(SUPPLEMENTAL_CONTROLS) <= {"original_45/" + cid for cid in originals},
         "supplemental control outside original cases")
    for case in cases:
        cid, key, family = case["id"], case["key"], case["family"]
        need(key == family + "/" + cid, "case namespace or spelling changed")
        selected = []
        for route in case["named_routes"]:
            ref = declaration(route["source"], route["declaration"], route["source_sha256"])
            selected.append({**ref, "source_line": route["source_line"],
                             "module": route["module"]})
        if family == "original_45":
            origin = originals[cid]
            need(case["literal_criterion"] == criteria[cid] and
                 case["historical_objections"] == decisions[cid]["remaining_obligations"] and
                 origin["effective_accepted"] is False, "original criterion or disposition changed")
            criterion = case["literal_criterion"]
            required = [declaration(r["path"], r["name"], r["historical_source_sha256"])
                        for r in origin["historical_proof_declarations"]]
            controls = [method_ref(root, c["path"], c["method"], c["role"])
                        for c in origin["test_method_candidates"]]
            objections = origin["remaining_obligations"]
            linked_originals, scope_exclusions = [], []
        else:
            need(family == "later_11" and cid in LATER_CONTROLS, "unknown later claim")
            criterion = {"id": cid, "interpretation": case["frozen_interpretation"],
                         "limitation": case["frozen_limitation"]}
            required = [declaration(r["source"], r["declaration"], r["source_sha256"])
                        for r in case["named_routes"]]
            claim = claims[cid]
            need(claim["accepted"] is False and claim["independent_review_receipts"] == [] and
                 {(r["path"], r["declaration"]) for r in claim["declarations"]} ==
                 {(r["source"], r["declaration"]) for r in required},
                 "later source claim or scope was changed")
            linked_originals = ["original_45/" + k for k in claim["original_case_links"]]
            need(set(linked_originals) <= CASE_KEYS, "later claim links an unknown original case")
            scope_exclusions = claim["scope_exclusions"]
            controls = [method_ref(root, "verification/research/" + p + ".py", m, role)
                        for p, m, role in LATER_CONTROLS[cid]]
            objections = [case["frozen_limitation"]]
        for control in controls:
            note = LIMITED_CONTROLS.get((key, control["method"]))
            if note:
                control.update(historical_role=control["role"], role="SCOPE_BOUNDARY", scope_note=note)
        if key in DIRECT_CONTROLS:
            good, bad = DIRECT_CONTROLS[key]
            if key == "original_45/Q-03":
                controls.append(method_ref(root, STAGES_FILE, "test_all_256_events_and_half_l1_equal_exact_tv",
                                           "EXACT_CHECK"))
            controls.append(method_ref(root, STAGES_FILE if key == "original_45/Q-03" else DIRECT_FILE,
                                       good, "EXACT_CHECK"))
            controls.append(method_ref(root, DIRECT_FILE, bad, "SEMANTIC_NEGATIVE"))
        if key in CASE_REPLAYS:
            module, name, role = CASE_REPLAYS[key]
            controls.append(method_ref(root, "verification/research/" + module + ".py", name, role))
        for module, name, role in SUPPLEMENTAL_CONTROLS.get(key, ()):
            controls.append(method_ref(root, "verification/research/" + module + ".py", name, role))
        need(len({c["test_id"] for c in controls}) == len(controls), "duplicate control for " + key)
        all_names.update((r["source"], r["declaration"]) for r in required)
        negative = [c["test_id"] for c in controls if c["role"] == "SEMANTIC_NEGATIVE"]
        positive = [c["test_id"] for c in controls if c["role"] in ("COMPILER_SOURCE", "EXACT_CHECK")]
        need(positive and negative and set(positive).isdisjoint(negative),
             "separate positive and semantic-negative sources required: " + key)
        rows.append({
            "case_key": key, "family": family, "case_id": cid,
            "frozen_status": case["frozen_status"], "effective_status": case["frozen_status"],
            "criterion": criterion, "criterion_sha256": object_digest(criterion),
            "frozen_interpretation": case["frozen_interpretation"],
            "frozen_limitation": case["frozen_limitation"],
            "historical_required_declarations": required,
            "tranche10_selected_routes": selected,
            "control_candidates": controls,
            "positive_control_candidates": positive,
            "negative_control_candidates": negative,
            "historical_objections": objections,
            "linked_original_cases": linked_originals, "historical_scope_exclusions": scope_exclusions,
            "missing_obligations": [
                "Compile complete required declarations at the reviewed source and retain full types, premises and transitive axiom receipts.",
                "Retain attributable positive and semantic-negative executions with raw source/log/artifact hashes; infrastructure failure is not semantic rejection.",
                "Review each control's relevance to this exact literal criterion and original objections.",
                "Obtain independently authorized role-scoped decisions over the exact source, PR, run, attempt and evidence subject.",
            ],
            "execution_evidence": [], "detached_reviews": [],
            "review_readiness": "SOURCE_DOCKET_READY_EXECUTION_AND_INDEPENDENT_REVIEW_PENDING",
            "independent_case_accepted": False, "independent_acceptance_changed": False,
        })
    need(len(all_names) == 259 and len({p for p, _ in all_names}) == 137,
         "full original-plus-later compiler target was narrowed")
    need(sum(len(c["historical_required_declarations"]) for c in rows) == 325,
         "case-owned declaration requirements were omitted")
    return {
        "format": "Permansson.HistoricalCaseEvidenceCrosswalk.v2",
        "status": "SOURCE_DOSSIER_COMPLETE_EXECUTION_AND_REVIEW_PENDING",
        "target_sha256": digest(target_raw), "digest_profile": "utf8-json-sorted.v1",
        "preserved_source_baseline": target["preserved_source_baseline"],
        "candidate_execution_source": None, "case_count": 56,
        "required_declaration_occurrences": 325, "distinct_required_declarations": 259,
        "required_source_modules": 137, "selected_tranche10_route_occurrences": 139,
        "selected_tranche10_distinct_declarations": 136,
        "frozen_status_counts": COUNTS, "accepted_case_count": 0,
        "review_authority": "UNCONFIGURED", "review_roles": sorted(ROLES),
        "release_approved": False, "scholarly_novelty_accepted": False,
        "empirical_identification_established": False, "cases": rows,
    }


def validate_dossier(candidate, root=ROOT):
    need(type(candidate) is dict and candidate == build_dossier(root),
         "dossier differs from preserved source, target or non-acceptance contract")
    return {"status": "SOURCE_DOSSIER_REPRODUCED_NOT_CERTIFICATION", "case_count": 56,
            "accepted_case_count": 0}


def make_type_probe(dossier):
    """Emit a fixed-source 259-name full-display probe, with no acceptance claim."""
    rows = dossier["cases"]
    owners = {(r["source"], r["declaration"]) for c in rows
              for r in c["historical_required_declarations"]}
    need(len(owners) == 259, "incomplete type probe target")
    lines = ["import " + p[:-5].replace("/", ".") for p in sorted({p for p, _ in owners})]
    lines += ["set_option pp.all true", "set_option pp.deepTerms true",
              "set_option pp.maxSteps 1000000", "set_option format.width 120"]
    for _, name in sorted(owners):
        need(FQN.fullmatch(name) is not None, "invalid probe declaration")
        # Keep universe arguments on the type. The axiom allowlist compares
        # declaration names, so request bare names for this command alone.
        lines += ['#eval IO.println "PERMANSSON_TYPE_BEGIN ' + name + '"',
                  "#check @" + name, "set_option pp.universes false in", "#print axioms " + name,
                  '#eval IO.println "PERMANSSON_TYPE_END ' + name + '"']
    return "\n".join(lines) + "\n"


def parse_type_transcript(raw, dossier):
    """Parse complete displays only; caller must authenticate actual execution.

    Compiler failure, missing names/axioms, extra output and display truncation
    cannot be reclassified as valid type evidence. This parser never sets a
    kernel-executed flag for caller-provided bytes.
    """
    need(type(raw) is bytes and len(raw) <= 20_000_000, "unbounded type transcript")
    try:
        text = raw.decode("utf-8")
    except UnicodeError as exc:
        raise DossierError("non-UTF8 type transcript") from exc
    owners = {(r["source"], r["declaration"]) for c in dossier["cases"]
              for r in c["historical_required_declarations"]}
    remaining = text
    result = []
    for path, name in sorted(owners):
        begin, end = "PERMANSSON_TYPE_BEGIN " + name + "\n", "PERMANSSON_TYPE_END " + name + "\n"
        need(remaining.startswith(begin), "missing, reordered or noisy type transcript")
        body, separator, remaining = remaining[len(begin):].partition(end)
        need(bool(separator), "missing type boundary")
        match = re.fullmatch(r"(.+)\n'" + re.escape(name) +
                             r"' depends on axioms:\s*\[([^\]]*)\]\s*", body, re.S)
        if match is None:
            match = re.fullmatch(r"(.+)\n'" + re.escape(name) +
                                 r"' does not depend on any axioms\s*", body, re.S)
        need(match is not None, "missing complete named type/axiom record")
        printed = match.group(1).strip()
        # Lean 4.34 prints @ for implicit binders and can wrap universe lists.
        head = r"@?" + re.escape(name) + r"(?:\.\{\s*\w+(?:\s*,\s*\w+)*\s*\})?\s*:\s*\S"
        need(re.match(head, printed) is not None and
             "⋯" not in printed and "..." not in printed and
             not re.search(r"(?mi)^.*(?:error:|warning:|sorryAx)", printed),
             "invalid or truncated full type display")
        axioms = [] if match.lastindex == 1 else sorted(x.strip() for x in match.group(2).split(",") if x.strip())
        need(set(axioms) <= {"Classical.choice", "Quot.sound", "propext"}, "untrusted transitive axiom")
        result.append({"source": path, "declaration": name,
                       "elaborated_type_display": printed, "type_display_sha256": digest(printed.encode()),
                       "transitive_axioms": axioms})
    need(not remaining.strip() and len(result) == 259, "extra or incomplete type transcript")
    return {"status": "PARSED_TRANSCRIPT_NOT_AUTHENTICATED_EXECUTION",
            "raw_transcript_sha256": digest(raw), "kernel_execution_authenticated": False,
            "declarations": result, "independent_case_accepted": False}


def _scope(value):
    exact(value, "repository pull_request run_id run_attempt check_run_id source_commit source_tree case_key criterion_sha256 evidence_subject_sha256", "review scope")
    need(type(value["repository"]) is str and re.fullmatch(r"[A-Za-z0-9_.-]{1,80}/[A-Za-z0-9_.-]{1,100}", value["repository"]), "invalid repository")
    for name in ("pull_request", "run_id", "run_attempt", "check_run_id"):
        need(type(value[name]) is int and 0 < value[name] < 2**53, "invalid review producer identity")
    for name in ("source_commit", "source_tree"):
        need(type(value[name]) is str and SHA40.fullmatch(value[name]), "invalid source identity")
    for name in ("criterion_sha256", "evidence_subject_sha256"):
        need(type(value[name]) is str and SHA256.fullmatch(value[name]), "invalid evidence digest")
    need(type(value["case_key"]) is str and value["case_key"] in CASE_KEYS,
         "invalid literal case namespace")
    return value


def verify_detached_review(envelope_bytes, *, policy_bytes, expected_policy_sha256,
                           expected_scope, source_author_ids, now):
    """Authenticate a current detached role decision without changing any case.

    The owner-supplied policy is a bounded, expiring snapshot of reviewer
    identities, explicit independence assessments, role/case scopes and latest
    review IDs/revocations. It is not downloaded from the reviewed artifact.
    Ed25519 verification reuses the established application origin primitive.
    """
    need(type(expected_policy_sha256) is str and SHA256.fullmatch(expected_policy_sha256) and
         type(policy_bytes) is bytes and digest(policy_bytes) == expected_policy_sha256,
         "receiver policy digest does not match independently pinned bytes")
    policy = exact(read_json(policy_bytes, 262144),
                   "format status audience issued_at expires_at max_review_age_seconds keys revoked_review_ids latest_review_ids", "receiver review policy")
    envelope = exact(read_json(envelope_bytes, 65536), "statement signature", "detached review envelope")
    statement = exact(envelope["statement"],
                      "format algorithm purpose audience key_id reviewer_id review_id role decision issued_at expires_at scope", "review statement")
    need(policy["format"] == "Permansson.HistoricalReviewPolicy.v2" and
         policy["status"] == "OWNER_CONFIGURED" and
         statement["format"] == "Permansson.HistoricalReviewDecision.v2" and
         statement["algorithm"] == "Ed25519" and statement["purpose"] == "historical_case_review",
         "unconfigured or wrong review contract")
    for item in (policy["audience"], statement["audience"], statement["key_id"],
                 statement["reviewer_id"], statement["review_id"]):
        need(type(item) is str and IDENTIFIER.fullmatch(item), "invalid reviewer identifier")
    need(statement["audience"] == policy["audience"] and
         type(statement["role"]) is str and statement["role"] in ROLES and
         type(statement["decision"]) is str and
         statement["decision"] in {"APPROVED", "CHANGES_REQUESTED", "WITHDRAWN"}, "wrong audience, role or decision")
    need(type(now) is int and 0 <= now < 2**53, "invalid receiver clock")
    numbers = [policy["issued_at"], policy["expires_at"], policy["max_review_age_seconds"],
               statement["issued_at"], statement["expires_at"]]
    need(all(type(v) is int and 0 <= v < 2**53 for v in numbers), "invalid review times")
    need(policy["issued_at"] <= now < policy["expires_at"] <= policy["issued_at"] + 86400,
         "receiver revocation/authority snapshot expired")
    need(0 < policy["max_review_age_seconds"] <= 31 * 86400 and
         statement["issued_at"] <= now < statement["expires_at"] <=
         statement["issued_at"] + policy["max_review_age_seconds"], "review expired or future dated")
    need(_scope(statement["scope"]) == _scope(expected_scope), "review binds a different PR, attempt, source, case or artifact")
    need(type(source_author_ids) in (set, frozenset, list, tuple) and 1 <= len(source_author_ids) <= 128 and
         all(type(x) is str and IDENTIFIER.fullmatch(x.lower()) for x in source_author_ids),
         "receiver must supply bounded, complete source-author identities")
    need(statement["reviewer_id"].lower() not in {x.lower() for x in source_author_ids}, "self-review cannot be independent")
    keys = policy["keys"]
    need(type(keys) is dict and 1 <= len(keys) <= 128 and statement["key_id"] in keys,
         "unknown trusted reviewer key")
    key = exact(keys[statement["key_id"]],
                "reviewer_id public_key repository roles case_keys valid_from valid_until revoked independence_reviewed", "trusted reviewer key")
    need(key["reviewer_id"] == statement["reviewer_id"] and
         key["repository"] == expected_scope["repository"] and key["revoked"] is False and
         key["independence_reviewed"] is True, "reviewer revoked, misidentified or independence unassessed")
    need(type(key["roles"]) is list and 1 <= len(key["roles"]) <= 4 and
         all(type(r) is str for r in key["roles"]) and
         len(set(key["roles"])) == len(key["roles"]) and set(key["roles"]) <= ROLES and
         statement["role"] in key["roles"], "reviewer not authorized for this role")
    need(type(key["case_keys"]) is list and 1 <= len(key["case_keys"]) <= 56 and
         all(type(k) is str and k in CASE_KEYS for k in key["case_keys"]) and
         len(set(key["case_keys"])) == len(key["case_keys"]) and
         expected_scope["case_key"] in key["case_keys"], "reviewer not authorized for this case")
    need(type(key["valid_from"]) is int and type(key["valid_until"]) is int and
         0 <= key["valid_from"] <= statement["issued_at"] <= now < statement["expires_at"] <=
         key["valid_until"] < 2**53, "reviewer key expired")
    revoked, latest = policy["revoked_review_ids"], policy["latest_review_ids"]
    need(type(revoked) is list and len(revoked) <= 4096 and
         all(type(x) is str and IDENTIFIER.fullmatch(x) for x in revoked) and
         len(set(revoked)) == len(revoked) and statement["review_id"] not in revoked,
         "review revoked or revocation policy malformed")
    current_key = statement["reviewer_id"] + "|" + expected_scope["case_key"] + "|" + statement["role"]
    need(type(latest) is dict and len(latest) <= 4096 and
         latest.get(current_key) == statement["review_id"], "review withdrawn or superseded")
    try:
        from permansson_app.federation.origin import verify_signature
        from permansson_app.errors import AppError
    except ImportError as exc:
        raise DossierError("approved application signature verifier unavailable") from exc
    try:
        verify_signature(key["public_key"], envelope["signature"], statement)
    except AppError as exc:
        raise DossierError("detached reviewer signature verification failed") from exc
    return {"status": "AUTHENTICATED_ROLE_DECISION_NOT_CASE_ACCEPTANCE",
            "reviewer_id": statement["reviewer_id"], "review_id": statement["review_id"],
            "role": statement["role"], "decision": statement["decision"],
            "current_role_approval": statement["decision"] == "APPROVED",
            "scope": expected_scope.copy(), "policy_sha256": expected_policy_sha256,
            "mathematical_truth_established": False, "independent_case_accepted": False,
            "release_approved": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the additive documentary crosswalk")
    parser.add_argument("--probe-output", type=Path, help="write, but do not execute, the complete Lean type probe")
    args = parser.parse_args()
    dossier = build_dossier()
    if args.write:
        (ROOT / CROSSWALK).write_text(json.dumps(dossier, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    else:
        validate_dossier(read_json((ROOT / CROSSWALK).read_bytes()))
    if args.probe_output:
        args.probe_output.write_text(make_type_probe(dossier), encoding="utf-8")
    print(json.dumps({"status": dossier["status"], "cases": 56,
                      "declarations": 259, "accepted_cases": 0}))


if __name__ == "__main__":
    main()
