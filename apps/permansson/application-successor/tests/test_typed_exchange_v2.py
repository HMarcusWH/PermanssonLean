"""Literal wire, label, model, premise and authority controls for I02.

These tests use synthetic receiver observations. They test the data-binding
contract, not actual compiler execution or authentication of an external run.
"""
from copy import deepcopy
from dataclasses import replace
from fractions import Fraction
from hashlib import sha256
from importlib.resources import files
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from jsonschema import Draft202012Validator
from permansson_app.errors import AppError
from permansson_app.finite_world import induced_kernel, parse_finite_world
from permansson_app.federation import authority_v2 as authority
from permansson_app.federation import typed_exchange_v2 as wire


def typed(kind, **fields):
    return {"format": wire.OBJECT, "kind": kind, "unit": "dimensionless", "time": "tick",
            **fields}


def model():
    states, actions = ["s0", "s1"], ["left", "right"]
    return {
        "format": wire.MODEL_PROFILE,
        "states": {"strategic": states, "world": ["x0"], "actions": actions},
        "feasible": [{"s": s, "x": "x0", "actions": actions.copy()} for s in states],
        "alpha": [{"s": s, "x": "x0", "weights":
                   {"left": "1/3", "right": "2/3"} if s == "s0" else {"left": "1", "right": "0"}}
                  for s in states],
        "P": [{"s": s, "x": "x0", "a": a, "weights": {"x0": "1"}}
              for s in states for a in actions],
        "U": [{"s": s, "x": "x0", "a": a, "xp": "x0",
               "weights": {"s0": "1" if a == "left" else "0",
                           "s1": "0" if a == "left" else "1"}}
              for s in states for a in actions],
    }


def typed_model():
    return typed("model", model_profile=wire.MODEL_PROFILE,
                 chronology=wire.MODEL_CHRONOLOGY, model=model())


def schema(name, definition=None):
    value = json.loads(files("permansson_app").joinpath("data/schemas/" + name).read_text())
    Draft202012Validator.check_schema(value)
    if definition is not None:
        value = {"$schema": value["$schema"], "$defs": value["$defs"],
                 "$ref": "#/$defs/" + definition}
    return Draft202012Validator(value)


def hash_bytes(raw):
    return sha256(raw).hexdigest()


def environment(repo=authority.RECEIVER):
    return {
        "repository": repo, "commit": "a" * 40, "tree": "b" * 40, "toolchain": "synthetic-test-v1",
        "closure_sha256": "c" * 64, "executable_sha256": "d" * 64,
        "verifier_sha256": "e" * 64, "rule_registry_sha256": "f" * 64,
        "resource_profile_sha256": "0" * 64,
    }


def observation(mode="native_numeric", *, used=None, goal=b"receiver goal",
                subject=b"receiver subject", repo=authority.RECEIVER):
    used = {} if used is None else used
    p = {
        "format": authority.POLICY, "mode": mode, "capability": "synthetic.contract.v2",
        "goal_sha256": hash_bytes(goal), "subject_sha256": hash_bytes(subject),
        "environment": environment(repo), "antecedents": {k: hash_bytes(v) for k, v in used.items()},
        "result_sha256": hash_bytes(b'{"answer":"1/2"}'),
    }
    lean = None
    if mode in authority.LEAN_MODES:
        p["expected_lean"] = {"declaration": "Synthetic.witness",
                              "elaborated_type": "Nat.succ 0 = 1", "universes": []}
        p["allowed_axioms"] = [] if repo == authority.FFBBP else ["propext"]
        lean = {**deepcopy(p["expected_lean"]), "axioms": p["allowed_axioms"].copy()}
    o = authority.Observation(
        mode=mode, goal=goal, subject=subject, result=b'{"answer":"1/2"}',
        evidence=b"literal synthetic witness", log=b"", succeeded=True,
        environment=deepcopy(p["environment"]), used=deepcopy(used), lean=lean,
    )
    return p, o


class TypedExchangeTests(unittest.TestCase):
    def assert_rejected(self, value):
        with self.assertRaises(AppError):
            wire.exact_object(value)

    def test_all_declared_types_roundtrip_without_normalization(self):
        values = [
            typed("rational", value="-7/3"), typed("boolean", value=False),
            typed("interval", lower="-3/2", upper="1/2"),
            typed("matrix", rows=["a", "b"], columns=["u", "v"], shape=[2, 2],
                  values=[["1/3", "2"], ["-1", "0"]]),
            typed("count_measure", labels=["a", "b"], atoms=[["a", "2"], ["a", "0"], ["b", "7"]]),
            typed("raw_mass", labels=["a", "b"], values=["2", "3"]),
            typed("subprobability", labels=["a", "b"], values=["1/3", "1/2"]),
            typed("probability", labels=["a", "b"], values=["1/3", "2/3"]),
            typed("signed_score", labels=["a", "b"], values=["-2", "1/3"], absolute_bound="2"),
            typed_model(),
        ]
        validator = schema("typed_exchange.v2.schema.json")
        for value in values:
            with self.subTest(kind=value["kind"]):
                validator.validate(value)
                self.assertEqual(wire.exact_object(value), value)
                profiles = (wire.PERMANSSON,) if value["kind"] == "boolean" else (wire.PERMANSSON, wire.ENCABULATOR)
                for source in profiles:
                    for target in profiles:
                        raw = wire.native_bytes(source, value)
                        output, proof = wire.exchange(raw, source, target, value)
                        self.assertEqual(wire.decode(target, output), value)
                        self.assertEqual(wire.verify_exchange(raw, output, proof, value, source, target), proof)
                        schema("typed_exchange.v2.schema.json", "witness").validate(proof)

    def test_literal_matrix_bijection_and_inverse(self):
        value = typed("matrix", rows=["a", "b"], columns=["u", "v", "w"], shape=[2, 3],
                      values=[["1", "2", "3"], ["4", "5", "6"]])
        orders = {"rows": ["b", "a"], "columns": ["w", "u", "v"]}
        raw = wire.native_bytes(wire.PERMANSSON, value)
        output, proof = wire.exchange(raw, wire.PERMANSSON, wire.ENCABULATOR, value, orders)
        target = wire.decode(wire.ENCABULATOR, output)
        self.assertEqual(target["values"], [["6", "4", "5"], ["3", "1", "2"]])
        self.assertEqual(proof["permutations"]["columns"]["forward"], [2, 0, 1])
        self.assertEqual(proof["permutations"]["columns"]["inverse"], [1, 2, 0])
        self.assertEqual(wire.reorder(target, {"rows": ["a", "b"], "columns": ["u", "v", "w"]}), value)

    def test_zero_row_dimensions_are_not_erased(self):
        value = typed("matrix", rows=[], columns=["u", "v"], shape=[0, 2], values=[])
        mapped = wire.reorder(value, {"columns": ["v", "u"]})
        self.assertEqual(mapped["shape"], [0, 2])
        self.assertEqual(mapped["columns"], ["v", "u"])
        self.assertNotEqual(wire.native_bytes(wire.PERMANSSON, value),
                            wire.native_bytes(wire.PERMANSSON, dict(value, shape=[0, 0])))
        self.assert_rejected(dict(value, shape=[0, 0]))

    def test_raw_mass_and_repeated_count_atoms_stay_literal(self):
        value = typed("raw_mass", labels=["a", "b"], values=["2", "3"])
        self.assertEqual(wire.reorder(value, {"labels": ["b", "a"]})["values"], ["3", "2"])
        self.assert_rejected(dict(value, kind="probability"))
        count = typed("count_measure", labels=["a", "b"], atoms=[["a", "2"], ["a", "0"], ["b", "7"]])
        out = wire.reorder(count, {"labels": ["b", "a"]})
        self.assertEqual(out["atoms"], count["atoms"])
        self.assertEqual(wire.reorder(out, {"labels": ["a", "b"]}), count)
        normalized = typed("probability", labels=["a", "b"], values=["2/9", "7/9"])
        raw = wire.native_bytes(wire.PERMANSSON, count)
        with self.assertRaises(AppError):
            wire.exchange(raw, wire.PERMANSSON, wire.PERMANSSON, normalized)

    def test_zero_mass_is_not_probability(self):
        for kind in ("raw_mass", "subprobability"):
            value = typed(kind, labels=[], values=[])
            self.assertEqual(wire.exact_object(value), value)
        self.assert_rejected(typed("probability", labels=[], values=[]))
        self.assert_rejected(typed("subprobability", labels=["a"], values=["2"]))
        self.assert_rejected(typed("raw_mass", labels=["a"], values=["-1"]))
        self.assert_rejected(typed("count_measure", labels=["a"], atoms=[["a", "1/2"]]))
        self.assert_rejected(typed("count_measure", labels=["a"], atoms=[["a", "-1"]]))

    def test_scalar_reduction_sign_and_type(self):
        for value in ("2/4", "1/1", "-0", "00", "+1", "1.5", "1e2", "1/0", "0/2", 1, True, None):
            with self.subTest(value=value):
                self.assert_rejected(typed("rational", value=value))
        self.assertEqual(wire.rational("9" * 256), Fraction(int("9" * 256)))
        self.assert_rejected(typed("rational", value="9" * 257))

    def test_signed_score_checks_declared_absolute_bound(self):
        self.assertEqual(wire.exact_object(typed("signed_score", labels=["a"], values=["-3"],
                                                absolute_bound="3"))["values"], ["-3"])
        self.assert_rejected(typed("signed_score", labels=["a"], values=["-3"], absolute_bound="2"))
        self.assert_rejected(typed("signed_score", labels=["a"], values=["0"], absolute_bound="-1"))

    def test_missing_null_extra_and_boolean_integer_are_distinct(self):
        value = typed("rational", value="1")
        missing = dict(value)
        del missing["time"]
        for mutant in (missing, dict(value, time=None), dict(value, authority=None)):
            self.assert_rejected(mutant)
        self.assert_rejected(typed("boolean", value=1))
        self.assert_rejected(typed("matrix", rows=["a"], columns=["b"], shape=[True, 1], values=[["1"]]))
        self.assert_rejected(typed("matrix", rows=["a"], columns=["b"], shape=[1, 1], values=[[True]]))

    def test_native_profiles_preserve_their_different_unicode_order(self):
        value = {"\ue000": 1, "\U00010000": 2}
        self.assertEqual(wire.native_bytes(wire.PERMANSSON, value).decode(),
                         '{"\U00010000":2,"\ue000":1}')
        self.assertEqual(wire.native_bytes(wire.ENCABULATOR, value).decode(),
                         '{\n  "\ue000": 1,\n  "\U00010000": 2\n}\n')

    def test_invalid_unicode_duplicate_keys_noncanonical_and_floats(self):
        for raw in (b'{"a":1,"a":2}', b'{"a":"\\ud800"}', b'{"a":1.0}',
                    b'{"a":NaN}', b'\xef\xbb\xbf{"a":1}', b'{"a":1}\n', b'{"a":"\xff"}'):
            with self.subTest(raw=raw), self.assertRaises(AppError):
                wire.decode(wire.PERMANSSON, raw)
        with self.assertRaises(AppError):
            wire.native_bytes(wire.PERMANSSON, {"\ud800": "x"})
        with self.assertRaises(AppError):
            wire.native_bytes(wire.PERMANSSON, {"a": 2**53})

    def test_unsupported_boolean_conversion_is_explicit(self):
        value = typed("boolean", value=False)
        with self.assertRaisesRegex(AppError, "Boolean"):
            wire.exchange(wire.native_bytes(wire.PERMANSSON, value),
                          wire.PERMANSSON, wire.ENCABULATOR, value)
        self.assert_rejected(dict(value, value=0))

    def test_complete_label_permutations_and_no_implicit_axis(self):
        value = typed("probability", labels=["a", "b"], values=["1/3", "2/3"])
        for orders in ({"labels": ["a"]}, {"labels": ["a", "a"]}, {"labels": ["b", "c"]},
                       {"rows": ["a", "b"]}, {"labels": None}, []):
            with self.subTest(orders=orders), self.assertRaises(AppError):
                wire.reorder(value, orders)
        self.assert_rejected(dict(value, labels=["a", "a"]))

    def test_receiver_units_time_labels_and_values_cannot_be_substituted(self):
        value = typed("rational", value="1")
        raw = wire.native_bytes(wire.PERMANSSON, value)
        for changes in ({"unit": "seconds"}, {"time": "after_tick"}, {"value": "2"},
                        {"kind": "boolean", "value": True}):
            with self.subTest(changes=changes), self.assertRaises(AppError):
                wire.exchange(raw, wire.PERMANSSON, wire.PERMANSSON, dict(value, **changes))

    def test_tampered_witness_target_and_requested_order(self):
        value = typed("matrix", rows=["a", "b"], columns=["u"], shape=[2, 1], values=[["1"], ["2"]])
        raw = wire.native_bytes(wire.PERMANSSON, value)
        out, proof = wire.exchange(raw, wire.PERMANSSON, wire.ENCABULATOR, value, {"rows": ["b", "a"]})
        for key in ("source_sha256", "target_sha256", "semantic_sha256", "target_semantic_sha256"):
            mutant = deepcopy(proof)
            mutant[key] = "0" * 64
            with self.subTest(key=key), self.assertRaises(AppError):
                wire.verify_exchange(raw, out, mutant, value, wire.PERMANSSON, wire.ENCABULATOR,
                                     {"rows": ["b", "a"]})
        mutant = deepcopy(proof)
        mutant["permutations"]["rows"]["forward"] = [True, False]
        with self.assertRaises(AppError):
            wire.verify_exchange(raw, out, mutant, value, wire.PERMANSSON, wire.ENCABULATOR,
                                 {"rows": ["b", "a"]})
        with self.assertRaises(AppError):
            wire.verify_exchange(raw, out + b"\n", proof, value, wire.PERMANSSON, wire.ENCABULATOR,
                                 {"rows": ["b", "a"]})
        with self.assertRaises(AppError):
            wire.verify_exchange(raw, out, proof, value, wire.PERMANSSON, wire.ENCABULATOR)

    def test_finite_model_reorder_preserves_actual_labeled_kernel(self):
        original = typed_model()
        orders = {"strategic": ["s1", "s0"], "actions": ["right", "left"]}
        changed = wire.reorder(original, orders)
        self.assertEqual(changed["model"]["states"]["actions"], ["right", "left"])
        self.assertEqual(changed["model"]["alpha"][1]["weights"], {"left": "1/3", "right": "2/3"})
        first = induced_kernel(parse_finite_world(original["model"]))
        second = induced_kernel(parse_finite_world(changed["model"]))
        self.assertEqual(first, ((Fraction(1, 3), Fraction(2, 3)), (Fraction(1), Fraction(0))))
        self.assertEqual(second, tuple(tuple(first[i][j] for j in (1, 0)) for i in (1, 0)))
        self.assertEqual(wire.reorder(changed, {"strategic": ["s0", "s1"], "actions": ["left", "right"]}),
                         original)
        raw = wire.native_bytes(wire.ENCABULATOR, original)
        out, proof = wire.exchange(raw, wire.ENCABULATOR, wire.PERMANSSON, original, orders)
        wire.verify_exchange(raw, out, proof, original, wire.ENCABULATOR, wire.PERMANSSON, orders)

    def test_model_rejects_noncanonical_rows_probabilities_and_chronology(self):
        value = typed_model()
        for change in (dict(value, chronology="world_action_update"),
                       dict(value, model_profile="arbitrary_model")):
            self.assert_rejected(change)
        wrong = deepcopy(value)
        wrong["model"]["alpha"][0]["weights"] = {"left": "2/6", "right": "4/6"}
        self.assert_rejected(wrong)
        wrong = deepcopy(value)
        wrong["model"]["U"].pop()
        self.assert_rejected(wrong)
        wrong = deepcopy(value)
        wrong["model"]["alpha"].reverse()
        self.assert_rejected(wrong)

    def test_bounded_shapes_and_detached_returns(self):
        value = typed("rational", value="1")
        returned = wire.exact_object(value)
        returned["value"] = "2"
        self.assertEqual(value["value"], "1")
        self.assert_rejected(typed("raw_mass", labels=["a"] * 25, values=["0"] * 25))
        self.assert_rejected(typed("rational", value="1", unit="u" * 257))
        deep = {}
        for _ in range(wire.MAX_DEPTH + 1):
            deep = {"nested": deep}
        with self.assertRaises(AppError):
            wire.native_bytes(wire.PERMANSSON, deep)
        cycle = {}
        cycle["self"] = cycle
        with self.assertRaises(AppError):
            wire.native_bytes(wire.PERMANSSON, cycle)
        with self.assertRaises(AppError):
            wire.decode(wire.PERMANSSON, b" " * (wire.MAX_BYTES + 1))

    def test_schema_rejects_wrong_structural_types_and_extra_fields(self):
        validator = schema("typed_exchange.v2.schema.json")
        for value in (typed("boolean", value=1), typed("rational", value=None),
                      typed("rational", value="1", unexpected=True)):
            self.assertFalse(validator.is_valid(value))


class AuthorityV2Tests(unittest.TestCase):
    def test_five_execution_modes_are_bound_without_authority_promotion(self):
        for mode in sorted(authority.EXECUTION_MODES):
            used = {"assumption": b"finite premise"} if mode == "native_conditional" else {}
            p, o = observation(mode, used=used)
            with self.subTest(mode=mode):
                candidate = authority.observed_receipt(p, o)
                self.assertEqual(authority.bind_receipt(p, o, candidate), candidate)
                self.assertEqual(candidate["mode"], mode)
                self.assertTrue(all(v is False for v in candidate["authority"].values()))
                self.assertEqual("lean" in candidate, mode in authority.LEAN_MODES)
                schema("provider_execution.v2.schema.json").validate(candidate)
                schema("provider_execution.v2.schema.json", "receiver_policy").validate(p)

    def test_observation_cannot_be_taken_from_the_candidate_wire(self):
        p, o = observation()
        candidate = authority.observed_receipt(p, o)
        with self.assertRaises(AppError):
            authority.bind_receipt(p, dict(vars(o)), candidate)

    def test_exact_goal_subject_result_and_environment_binding(self):
        p, o = observation()
        candidate = authority.observed_receipt(p, o)
        for change in ({"goal": b"other goal"}, {"subject": b"other subject"},
                       {"result": b'{"answer":"1/3"}'}, {"environment": dict(o.environment, tree="c" * 40)},
                       {"environment": dict(o.environment, executable_sha256="1" * 64)},
                       {"environment": dict(o.environment, closure_sha256="1" * 64)}):
            with self.subTest(change=change), self.assertRaises(AppError):
                authority.bind_receipt(p, replace(o, **change), candidate)

    def test_logs_evidence_and_policy_flags_are_actual_bytes(self):
        p, o = observation()
        candidate = authority.observed_receipt(p, o)
        for change in ({"log": b"changed"}, {"evidence": b"other witness"}):
            with self.subTest(change=change), self.assertRaises(AppError):
                authority.bind_receipt(p, replace(o, **change), candidate)
        for flag in authority.AUTHORITY:
            for forged in (True, 0):
                mutant = deepcopy(candidate)
                mutant["authority"][flag] = forged
                with self.subTest(flag=flag, forged=forged), self.assertRaises(AppError):
                    authority.bind_receipt(p, o, mutant)

    def test_missing_or_changed_used_premise_rejected(self):
        p, o = observation("native_conditional", used={"a": b"premise one", "b": b"premise two"})
        candidate = authority.observed_receipt(p, o)
        for used in ({}, {"a": b"premise one"}, {"a": b"wrong", "b": b"premise two"},
                     {"a": b"premise one", "b": b"premise two", "c": b"extra"}):
            with self.subTest(used=used), self.assertRaises(AppError):
                authority.bind_receipt(p, replace(o, used=used), candidate)

    def test_conditional_cannot_be_relabelled_closed(self):
        p, o = observation("native_conditional", used={"a": b"premise"})
        candidate = authority.observed_receipt(p, o)
        candidate["mode"] = "native_closed"
        with self.assertRaises(AppError):
            authority.bind_receipt(p, o, candidate)
        p["mode"] = "native_closed"
        with self.assertRaises(AppError):
            authority.observed_receipt(p, replace(o, mode="native_closed"))

    def test_numeric_fields_do_not_require_or_allow_fake_lean(self):
        p, o = observation()
        with self.assertRaises(AppError):
            authority.observed_receipt(dict(p, expected_lean=None), o)
        with self.assertRaises(AppError):
            authority.observed_receipt(p, replace(o, lean={}))
        with self.assertRaises(AppError):
            authority.observed_receipt(dict(p, allowed_axioms=[]), o)

    def test_elaborated_type_universes_declaration_and_axioms_are_exact(self):
        p, o = observation("receiving_lean")
        candidate = authority.observed_receipt(p, o)
        for change in ({"elaborated_type": "False"}, {"universes": ["u"]},
                       {"declaration": "Synthetic.other"}, {"axioms": ["sorryAx"]}):
            with self.subTest(change=change), self.assertRaises(AppError):
                authority.bind_receipt(p, replace(o, lean=dict(o.lean, **change)), candidate)

    def test_ffbbp_empty_foundation_cannot_be_weakened(self):
        p, o = observation("source_lean", repo=authority.FFBBP)
        candidate = authority.observed_receipt(p, o)
        self.assertEqual(candidate["lean"]["axioms"], [])
        with self.assertRaises(AppError):
            authority.observed_receipt(dict(p, allowed_axioms=["propext"]), o)
        with self.assertRaises(AppError):
            authority.observed_receipt(p, replace(o, lean=dict(o.lean, axioms=["propext"])))
        with self.assertRaises(AppError):
            authority.observed_receipt(dict(p, mode="receiving_lean"), replace(o, mode="receiving_lean"))

    def test_unknown_foundation_or_axiom_is_not_admitted(self):
        p, o = observation("source_lean")
        for change in ({"allowed_axioms": ["arbitrary_axiom"]},
                       {"environment": environment("HMarcusWH/Riemann-Encabulator")}):
            with self.subTest(change=change), self.assertRaises(AppError):
                authority.observed_receipt(dict(p, **change), o)

    def test_reference_bytes_are_not_execution(self):
        text = b"def selected_reference := True\n"
        reference = {"repository": authority.RECEIVER, "commit": "a" * 40, "tree": "b" * 40,
                     "path": "PermanssonResearch/Selected.lean", "sha256": hash_bytes(text)}
        p = {"format": authority.POLICY, "mode": "evidence_reference", "capability": "reference.v2",
             "goal_sha256": hash_bytes(b"goal"), "subject_sha256": hash_bytes(b"subject"),
             "reference": reference}
        o = authority.Observation(mode="evidence_reference", goal=b"goal", subject=b"subject",
                                  evidence=text, reference=deepcopy(reference))
        candidate = authority.observed_receipt(p, o)
        self.assertEqual(candidate["status"], "REFERENCE_BYTES_MATCH")
        self.assertNotIn("result_sha256", candidate)
        self.assertNotIn("lean", candidate)
        schema("provider_execution.v2.schema.json").validate(candidate)
        schema("provider_execution.v2.schema.json", "receiver_policy").validate(p)
        with self.assertRaises(AppError):
            authority.observed_receipt(p, replace(o, succeeded=True))
        with self.assertRaises(AppError):
            authority.observed_receipt(p, replace(o, evidence=b"changed"))
        with self.assertRaises(AppError):
            authority.observed_receipt(dict(p, reference=dict(reference, path="../escape")), o)

    def test_unsupported_is_a_distinct_nonexecution_state(self):
        p = {"format": authority.POLICY, "mode": "unsupported", "capability": "future.v2",
             "goal_sha256": hash_bytes(b"goal"), "subject_sha256": hash_bytes(b"subject"),
             "reason": "UNQUALIFIED_PROVIDER"}
        o = authority.Observation(mode="unsupported", goal=b"goal", subject=b"subject",
                                  reason="UNQUALIFIED_PROVIDER")
        candidate = authority.observed_receipt(p, o)
        self.assertEqual(candidate["status"], "UNSUPPORTED")
        self.assertNotIn("result_sha256", candidate)
        schema("provider_execution.v2.schema.json").validate(candidate)
        schema("provider_execution.v2.schema.json", "receiver_policy").validate(p)
        with self.assertRaises(AppError):
            authority.observed_receipt(p, replace(o, succeeded=False))
        with self.assertRaises(AppError):
            authority.observed_receipt(p, replace(o, evidence=b"purported proof"))
        with self.assertRaises(AppError):
            authority.observed_receipt(dict(p, reason=[]), o)

    def test_failed_execution_cannot_produce_a_passing_observation(self):
        p, o = observation()
        for succeeded in (False, None, 1):
            with self.subTest(succeeded=succeeded), self.assertRaises(AppError):
                authority.observed_receipt(p, replace(o, succeeded=succeeded))

    def test_missing_null_and_extra_authority_fields_are_rejected(self):
        p, o = observation()
        candidate = authority.observed_receipt(p, o)
        for changes in ({"lean": None}, {"release_authorized": True}, {"mode": "unknown"}):
            with self.subTest(changes=changes), self.assertRaises(AppError):
                authority.bind_receipt(p, o, dict(candidate, **changes))
        with self.assertRaises(AppError):
            authority.observed_receipt(dict(p, environment=dict(p["environment"], repository=[])), o)

    def test_complete_receiving_discharges_keep_original_conditional_mode(self):
        premise = b"literal receiver premise"
        p, o = observation("native_conditional", used={"law": premise})
        base = authority.observed_receipt(p, o)
        pp, po = observation("receiving_lean", goal=premise, subject=b"discharge subject")
        proof = authority.observed_receipt(pp, po)
        pin = authority.receipt_identity(proof)
        discharges = {"law": authority.DischargeObservation(pp, po, proof)}
        result = authority.bind_discharges(p, o, base, expected={"law": pin}, discharges=discharges)
        self.assertEqual(result["original_mode"], "native_conditional")
        self.assertEqual(base["mode"], "native_conditional")
        self.assertEqual(result["discharged"], {"law": pin})
        schema("provider_execution.v2.schema.json").validate(result)
        self.assertEqual(authority.bind_discharges(p, o, base, expected={"law": pin},
                                                  discharges=discharges, claimed=result), result)

    def test_wrong_partial_unobserved_or_conditional_discharges_fail(self):
        premise = b"literal receiver premise"
        p, o = observation("native_conditional", used={"law": premise})
        base = authority.observed_receipt(p, o)
        pp, po = observation("receiving_lean", goal=premise)
        proof = authority.observed_receipt(pp, po)
        good = authority.DischargeObservation(pp, po, proof)
        expected = {"law": authority.receipt_identity(proof)}
        for discharges in ({}, {"law": proof}):
            with self.subTest(discharges=discharges), self.assertRaises(AppError):
                authority.bind_discharges(p, o, base, expected=expected, discharges=discharges)
        with self.assertRaises(AppError):
            authority.bind_discharges(p, o, base, expected={"law": "0" * 64}, discharges={"law": good})
        for mode, goal, used in (("native_closed", premise, {}),
                                ("receiving_lean", b"unrelated", {}),
                                ("receiving_lean", premise, {"unproved": b"another premise"})):
            qp, qo = observation(mode, goal=goal, used=used)
            wrong = authority.observed_receipt(qp, qo)
            with self.subTest(mode=mode, goal=goal), self.assertRaises(AppError):
                authority.bind_discharges(p, o, base,
                    expected={"law": authority.receipt_identity(wrong)},
                    discharges={"law": authority.DischargeObservation(qp, qo, wrong)})


if __name__ == "__main__":
    unittest.main()
