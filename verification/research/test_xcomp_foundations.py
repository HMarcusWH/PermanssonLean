import copy
import json
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from research.post_v201.compatibility.authority import (
    FFBBP, RECEIVER, Observation, bind_receipt, check_discharges, receipt_identity,
)
from research.post_v201.compatibility.census import inventory, verify_snapshot
from research.post_v201.compatibility.count_receipt import make_count_receipt, verify_count_receipt
from research.post_v201.compatibility.finite_law import CountMeasure, Probability, RawMass
from research.post_v201.compatibility.wire import (
    ENCABULATOR as E, PERMANSSON as P, decode, exact_object, exchange,
    native_bytes, rational, sha, verify_exchange,
)

ROOT = Path(__file__).resolve().parents[2]
COUNTS = {"kind": "count_measure", "time": "fixed-instant", "unit": "counts",
          "labels": ["a", "b", "c"], "atoms": [["a", "1"], ["a", "2"], ["b", "3"], ["c", "0"]]}


class WireTest(unittest.TestCase):
    def test_native_wire_roundtrip(self):
        source = native_bytes(P, COUNTS)
        other, witness = exchange(source, P, E, COUNTS)
        self.assertEqual(decode(E, other), COUNTS)
        self.assertTrue(other.endswith(b"\n"))
        self.assertEqual(verify_exchange(source, other, witness, COUNTS, P, E), witness)
        reverse, reverse_witness = exchange(other, E, P, COUNTS)
        self.assertEqual(reverse, source)
        self.assertEqual(witness["semantic_sha256"], reverse_witness["semantic_sha256"])

    def test_unicode_key_order(self):
        subject = {"\ue000": "a", "😀": "b"}
        self.assertEqual(native_bytes(P, subject), '{"😀":"b","\ue000":"a"}'.encode())
        self.assertEqual(native_bytes(E, subject), '{\n  "\ue000": "a",\n  "😀": "b"\n}\n'.encode())
        sys.path.insert(0, str(ROOT / "apps/permansson/application-successor/src"))
        try:
            from permansson_app.identity import canonical_bytes
            self.assertEqual(native_bytes(P, subject), canonical_bytes(subject))
        finally:
            sys.path.pop(0)

    def test_duplicate_key_rejected(self):
        with self.assertRaisesRegex(ValueError, "duplicate"):
            decode(P, b'{"a":1,"a":2}')

    def test_typed_bool_and_int_distinct(self):
        obj = {"kind": "boolean", "unit": "flag", "time": "initial", "value": True}
        raw = native_bytes(P, obj)
        self.assertEqual(exchange(raw, P, P, obj)[0], raw)
        with self.assertRaises(ValueError):
            exchange(raw, P, E, obj)
        for wrong in (1, None, "true"):
            with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                exact_object({**obj, "value": wrong})

    def test_native_hash_and_semantic_hash_distinct(self):
        raw = native_bytes(P, COUNTS)
        encoded, witness = exchange(raw, P, E, COUNTS)
        self.assertEqual(len({witness[k] for k in ("source_sha256", "target_sha256", "semantic_sha256")}), 3)
        for key in ("source_sha256", "target_sha256", "semantic_sha256", "mapping"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                verify_exchange(raw, encoded, {**witness, key: "wrong"}, COUNTS, P, E)
        for swapped in ({**COUNTS, "labels": ["b", "a", "c"]}, {**COUNTS, "time": "terminal"}):
            with self.assertRaises(ValueError):
                verify_exchange(raw, encoded, witness, swapped, P, E)

    def test_zero_row_shape_preserved(self):
        matrix = {"kind": "matrix", "unit": "q", "time": "step", "shape": [0, 2],
                  "rows": [], "columns": ["x", "y"], "values": []}
        raw = native_bytes(E, matrix)
        result, _ = exchange(raw, E, P, matrix)
        self.assertEqual(decode(P, result)["shape"], [0, 2])
        for shape in ([0, 0], [False, 2], [0, 2, 0]):
            with self.assertRaises(ValueError):
                exact_object({**matrix, "shape": shape})

    def test_checked_axis_permutations(self):
        matrix = {"kind": "matrix", "unit": "q", "time": "step", "shape": [2, 2],
                  "rows": ["a", "b"], "columns": ["x", "y"], "values": [["1","2"],["3","4"]]}
        raw = native_bytes(P,matrix)
        orders = {"columns":["y","x"],"rows":["b","a"]}
        other, witness = exchange(raw,P,E,matrix,orders)
        self.assertEqual(decode(E,other)["values"],[["4","3"],["2","1"]])
        self.assertEqual(verify_exchange(raw,other,witness,matrix,P,E,orders),witness)
        for wrong in ({},{"rows":["a","x"]},{"rows":["a","a"]}):
            with self.assertRaises(ValueError):
                verify_exchange(raw,other,witness,matrix,P,E,wrong)

    def test_noncanonical_wire_rejected(self):
        for data in (b'{ "a": 1}', b'{"a":1e2}', b'{"a":NaN}', b'{"a":9007199254740992}',
                     b'{"a":"\\ud800"}', b'{"a":0}\n'):
            with self.subTest(data=data), self.assertRaises(ValueError):
                decode(P, data)

    def test_reduced_rationals_and_intervals(self):
        for wrong in ("-0", "2/4", "1/1", "1/0", "01", "-1/-3", 1, True, "1.0"):
            with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                rational(wrong)
        self.assertEqual(rational("-1/3"), Q(-1, 3))
        with self.assertRaises(ValueError):
            exact_object({"kind":"interval","unit":"q","time":"t","lower":"1","upper":"0"})


class CountTests(unittest.TestCase):
    def test_repeated_atom_aggregation(self):
        counts = exact_object(COUNTS)
        self.assertEqual(counts.raw().values, (3, 3, 0))
        self.assertEqual(counts.normalized().values, (Q(1, 2), Q(1, 2), 0))
        self.assertEqual(counts.normalized().as_counts().normalized(), counts.normalized())

    def test_positive_scale_and_split_law_equality(self):
        raw = native_bytes(P, COUNTS)
        receipt = make_count_receipt(raw, COUNTS)
        self.assertEqual(verify_count_receipt(raw, COUNTS, receipt), receipt)
        for atoms in ([["a","3"],["b","3"]], [["a","6"],["b","6"]]):
            other = {**COUNTS, "atoms": atoms}
            other_raw = native_bytes(P, other)
            other_receipt = make_count_receipt(other_raw, other)
            self.assertEqual(receipt["probability"], other_receipt["probability"])
            self.assertNotEqual(receipt["subject_sha256"], other_receipt["subject_sha256"])
            with self.assertRaises(ValueError):
                verify_count_receipt(other_raw, other, receipt)
        for key in ("probability", "raw_mass", "total", "labels", "subject_sha256"):
            with self.assertRaises(ValueError):
                verify_count_receipt(raw, COUNTS, {**receipt, key: None})

    def test_zero_mass_not_normalized(self):
        source = {**COUNTS, "atoms": [["a","0"]]}
        receipt = make_count_receipt(native_bytes(P, source), source)
        self.assertIsNone(receipt["probability"])
        self.assertEqual(receipt["raw_mass"], ["0"] * 3)

    def test_subprobability_mass_preserved(self):
        obj = {"kind": "subprobability", "labels": ["a", "b"], "values": ["0", "1/4"],
               "time": "t1", "unit": "mass"}
        mass = exact_object(obj)
        self.assertIsInstance(mass, RawMass)
        self.assertEqual(mass.total, Q(1, 4))
        self.assertEqual(mass.normalized().values, (0, 1))
        with self.assertRaises(ValueError):
            exact_object({**obj, "kind": "probability"})

    def test_complete_support_and_half_l1(self):
        p = Probability(("a","b"), (Q(1,2), Q(1,2)))
        q = Probability(p.domain, (Q(3,4), Q(1,4)))
        self.assertEqual(p.tv(q), Q(1,4))
        with self.assertRaises(ValueError):
            p.tv(Probability(("b","a"), q.values))
        for invalid in ({**COUNTS, "labels": ["a","c"]}, {**COUNTS, "labels":["a","a","b","c"]},
                        {**COUNTS,"atoms":[["a", True]]}, {**COUNTS,"atoms":[["a", "-1"]]}):
            with self.assertRaises(ValueError):
                exact_object(invalid)

    def test_joint_law_differs_despite_equal_marginals(self):
        domain = ("00", "01", "10", "11")
        p = Probability(domain, (Q(1,2), Q(0), Q(0), Q(1,2)))
        q = Probability(domain, (Q(0), Q(1,2), Q(1,2), Q(0)))
        for i in (0, 1):
            mapping = {a: a[i] for a in domain}
            self.assertEqual(p.pushforward(("0","1"), mapping), q.pushforward(("0","1"), mapping))
        self.assertEqual(p.tv(q), 1)

    def test_exact_condition_and_null_event(self):
        law = exact_object(COUNTS).normalized()
        self.assertIsNone(law.condition(["c"]))
        self.assertEqual(law.condition(["a","c"]).values, (1, 0, 0))
        self.assertEqual(law.event(["a","b"]), 1)
        with self.assertRaises(ValueError):
            law.event(["z"])

    def test_channel_uses_each_row_normalizer(self):
        a = Probability(("a","b"), (Q(1,2),Q(1,2)))
        target = ("u","v")
        rows = {"a": CountMeasure(target, (("u", 1), ("v", 1))),
                "b": CountMeasure(target, (("v", 10),))}
        self.assertEqual(a.through(target, rows).values, (Q(1,4),Q(3,4)))
        with self.assertRaises(ValueError):
            a.through(target, {**rows,"b":CountMeasure(target, ())})


def evidence(mode, repository=None, axioms=None):
    lean = mode in {"source_lean","receiving_lean"}
    environment = {"repository": repository or RECEIVER, "commit":"1"*40,"tree":"2"*40,
                   "toolchain":"pinned-fixture-v1", **{k: sha(k.encode()) for k in
                   ("closure_sha256","verifier_sha256","rule_registry_sha256","resource_profile_sha256")}}
    used = {"p":b"p : X"} if mode == "native_conditional" else {}
    info = {"elaborated_type":"p : X", "universes":[], "axioms":axioms or []} if lean else None
    observation = Observation(mode, b"p : X", b"subject", b"proof", b"raw log", b"result", True,
                              used, environment, info)
    actual = {"mode": mode,"environment":dict(environment),"used":{k:sha(v) for k,v in used.items()}}
    actual.update({k + "_sha256":sha(getattr(observation,k)) for k in
                   ("goal","subject","evidence","log","result")})
    if lean:
        actual["lean"] = dict(info)
    policy = {"mode":mode, "environment":dict(environment),
              **{k:actual[k] for k in ("goal_sha256","subject_sha256","result_sha256")},
              "antecedents":{"p":sha(b"p : X"),"unused":sha(b"unused")}, "allowed_axioms":axioms or [],
              "expected_lean":{"elaborated_type":"p : X","universes":[]} if lean else None}
    return policy, observation, actual


class BindingTests(unittest.TestCase):
    def test_discriminated_replay_modes(self):
        for mode in ("native_numeric","native_closed","native_conditional","source_lean","receiving_lean"):
            with self.subTest(mode=mode):
                policy, obs, actual = evidence(mode)
                self.assertEqual(bind_receipt(policy, obs, actual), actual)

    def test_goal_source_and_mode_are_receiver_owned(self):
        policy, obs, actual = evidence("native_conditional")
        for field in ("goal_sha256","subject_sha256","result_sha256","mode"):
            with self.subTest(field=field), self.assertRaises(ValueError):
                bind_receipt({**policy,field: "wrong"}, obs, actual)
        for field in ("tree","commit","closure_sha256","toolchain","verifier_sha256",
                      "rule_registry_sha256","resource_profile_sha256"):
            with self.subTest(field=field), self.assertRaises(ValueError):
                bind_receipt({**policy,"environment":{**policy["environment"],field:"wrong"}},obs,actual)

    def test_no_self_approval_or_mode_promotion(self):
        policy, obs, actual = evidence("native_conditional")
        for mutation in ({"accepted":True},{"authenticated":True},{"lean":{}},{"mode":"native_closed"},
                         {"used":{}},{"used":{**actual["used"],"unused":sha(b"unused")}}):
            with self.assertRaises(ValueError):
                bind_receipt(policy, obs, {**actual, **mutation})

    def test_strict_axioms_and_receiving_environment(self):
        for mode, repo, axioms in (("source_lean",FFBBP,["propext"]),("receiving_lean",FFBBP,[]),
                                  ("source_lean",FFBBP.lower(),["propext"])):
            with self.assertRaises(ValueError):
                bind_receipt(*evidence(mode,repo,axioms))
        policy, obs, actual = evidence("receiving_lean",axioms=["propext"])
        with self.assertRaises(ValueError):
            bind_receipt({**policy,"allowed_axioms":[]}, obs, actual)
        with self.assertRaises(ValueError):
            bind_receipt({**policy,"expected_lean":{"elaborated_type":"other","universes":[]}},obs,actual)

    def test_complete_discharge_inventory(self):
        conditional = bind_receipt(*evidence("native_conditional"))
        local = bind_receipt(*evidence("receiving_lean"))
        expected = {"p":receipt_identity(local)}
        self.assertEqual(check_discharges(conditional,expected,{"p":local}), ("p",))
        for proofs in ({}, {"p":{**local,"used":{"q":sha(b"q")}}},
                       {"p":{**local,"goal_sha256":sha(b"x")}},
                       {"p":{**local,"subject_sha256":sha(b"other subject")}},
                       {"p":bind_receipt(*evidence("source_lean"))}):
            with self.assertRaises(ValueError):
                check_discharges(conditional,expected,proofs)


class CensusTests(unittest.TestCase):
    def test_snapshot_inventory(self):
        snapshots = inventory()
        self.assertEqual(len(set(s["repository"] for s in snapshots.values())),5)
        ids = [entry["id"] for s in snapshots.values() for entry in s["sources"]]
        self.assertEqual(len(ids), len(set(ids)))
        self.assertTrue({"P10","E211","F04","F05","F06","F20","Z02"}.issubset(ids))
        for s in snapshots.values():
            self.assertRegex(s["commit"],r"^[0-9a-f]{40}$")
            self.assertRegex(s["tree"],r"^[0-9a-f]{40}$")
            for e in s["sources"] + s["environment_files"]:
                self.assertRegex(e["sha256"],r"^[0-9a-f]{64}$")

    def test_source_mutations(self):
        with tempfile.TemporaryDirectory() as tmp:
            def git(*args):
                return subprocess.check_output(["git","-C",tmp,*args],stderr=subprocess.DEVNULL).decode().strip()
            git("init","--quiet")
            Path(tmp,"subject").write_bytes(b"v1")
            git("add","subject")
            git("-c","user.name=fixture","-c","user.email=f@invalid","commit","-qm","fixture")
            entry = {"path":"subject","blob":git("rev-parse","HEAD:subject"),"sha256":sha(b"v1")}
            snapshot = {"commit":git("rev-parse","HEAD"),"tree":git("rev-parse","HEAD^{tree}"),
                        "sources":[entry],"environment_files":[]}
            self.assertEqual(verify_snapshot(snapshot,tmp)["checked_records"],1)
            for field in ("blob","sha256"):
                corrupt=copy.deepcopy(snapshot)
                corrupt["sources"][0][field]="0"*len(entry[field])
                with self.assertRaises(ValueError):
                    verify_snapshot(corrupt,tmp)
            for change in ({"tree":"0"*40},{"commit":"HEAD"}):
                with self.assertRaises(ValueError):
                    verify_snapshot({**snapshot,**change},tmp)
