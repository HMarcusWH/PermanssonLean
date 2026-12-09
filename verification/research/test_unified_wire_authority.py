"""I02 exact-object and mode controls; no provider execution or proof authority."""
from copy import deepcopy
import itertools
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
APP = ROOT / "apps/permansson/application-successor/src"
sys.path.insert(0, str(APP))
from permansson_app.errors import AppError
from permansson_app.federation import typed_exchange_v2 as w

H = "a" * 64
PIN = {"repository": w.RECEIVER, "commit": "b" * 40, "tree": "c" * 40}


def typed(kind, **fields):
    return {"kind": kind, "unit": "dimensionless", "time": "step:0", **fields}


def matrix(rows=None, columns=None, values=None):
    r = ["r0", "r1"] if rows is None else rows
    c = ["c0", "c1"] if columns is None else columns
    return typed("matrix", shape=[len(r),len(c)], rows=r, columns=c,
                 values=[["1/2","-1"],["3","0"]] if values is None else values)


def execution(mode="native_numeric", source=None):
    proof = mode in ("native_closed", "native_conditional", "source_lean", "receiving_lean")
    return dict(format=w.EXECUTION, mode=mode, source=deepcopy(PIN if source is None else source),
                subject_sha256=H, goal_sha256=H if proof else None,
                result_sha256=None if mode=="unsupported" else H,
                used_antecedents={"p":H} if mode=="native_conditional" else {},
                discharged_antecedents={},
                lean=dict(declaration="Audit.target", type_sha256=H, universes=["u"], axioms=[])
                if mode in w.LEAN_MODES else None)


def convert(obj, orders=None, source=w.PERMANSSON, target=w.ENCABULATOR):
    raw=w.native_bytes(source,obj)
    converted,witness=w.exchange(raw,source,target,obj,orders)
    assert w.verify_exchange(raw,converted,witness,obj,source,target,orders)==witness
    return converted,witness


def world():
    return typed("finite_world", model={"format":"Permansson.App.FiniteStrategicWorld.v1",
        "states":{"strategic":["s"],"world":["x"],"actions":["a"]},
        "feasible":[{"s":"s","x":"x","actions":["a"]}],
        "alpha":[{"s":"s","x":"x","weights":{"a":"1"}}],
        "P":[{"s":"s","x":"x","a":"a","weights":{"x":"1"}}],
        "U":[{"s":"s","x":"x","a":"a","xp":"x","weights":{"s":"1"}}]})


class WireTests(unittest.TestCase):
    def test_strict_json_duplicates(self):
        for raw in (b'{"kind":"rational","kind":"boolean"}', b'{"a":{"b":1,"b":2}}',
                    b'{"x":1.0}',b'{"x":NaN}',b'\xef\xbb\xbf{}', b'{"x":"\\ud800"}'):
            with self.subTest(raw=raw),self.assertRaises(AppError): w.decode(w.PERMANSSON,raw)

    def test_reduced_rational(self):
        for val in ("2/4","-0","0/2","1/1","01","1/0","+1","1.0"," 1","1/01",True,1,"1"*257):
            with self.subTest(val=val),self.assertRaises(AppError):w.validate_object(typed("rational",value=val))
        for val in ("0","1","-3/7","1/2","9"*256):w.validate_object(typed("rational",value=val))

    def test_utf16_codepoint_orders(self):
        # U+10000 starts with a UTF-16 high surrogate and precedes U+E000 on the JCS wire.
        value={"\ue000":"a","\U00010000":"b"}
        self.assertEqual(w.native_bytes(w.PERMANSSON,value),'𐀀'.join(['{"','":"b","\ue000":"a"}']).encode())
        self.assertEqual(w.native_bytes(w.ENCABULATOR,value),'{\n  "\ue000": "a",\n  "𐀀": "b"\n}\n'.encode())

    def test_unicode_and_shape_bounds(self):
        for value in ({"\ud800":0},{"x":"\udfff"},{"x":2**53},{"x":1.5}):
            for profile in (w.PERMANSSON,w.ENCABULATOR):
                with self.assertRaises(AppError):w.native_bytes(profile,value)
        value={}; value["self"]=value
        with self.assertRaises(AppError):w.native_bytes(w.PERMANSSON,value)
        with self.assertRaises(AppError):w.native_bytes(w.PERMANSSON,{"x":"z"*(w.MAX_BYTES+1)})

    def test_exact_native_encoding(self):
        obj=typed("interval",lower="-3/7",upper="5/8")
        raw=w.native_bytes(w.PERMANSSON,obj)
        for bad in (raw+b'\n',json.dumps(obj).encode()):
            with self.assertRaises(AppError):w.decode(w.PERMANSSON,bad)
        target=w.native_bytes(w.ENCABULATOR,obj)
        with self.assertRaises(AppError):w.decode(w.ENCABULATOR,target[:-1])

    def test_matrix_permutations_independent(self):
        obj=matrix()
        for r,c in itertools.product(itertools.permutations(obj["rows"]),itertools.permutations(obj["columns"])):
            target,witness=convert(obj,dict(rows=list(r),columns=list(c)))
            found=w.decode(w.ENCABULATOR,target)
            self.assertEqual(found["values"],[[obj["values"][obj["rows"].index(x)][obj["columns"].index(y)] for y in c] for x in r])
            back,_=convert(found,{"rows":obj["rows"],"columns":obj["columns"]},w.ENCABULATOR,w.PERMANSSON)
            self.assertEqual(back,w.native_bytes(w.PERMANSSON,obj))

    def test_zero_dimensional_matrix(self):
        for obj in (matrix([],[],[]),matrix([],["a","b"],[]),matrix(["r"],[],[[]])):
            convert(obj,{"rows":list(reversed(obj["rows"])),"columns":list(reversed(obj["columns"]))})
        bad=matrix([],["a"],[]); bad["shape"]=[0,0]
        with self.assertRaises(AppError):w.validate_object(bad)
        bad=matrix();bad["shape"]=[True,2]
        with self.assertRaises(AppError):w.validate_object(bad)

    def test_axes_and_shape_rejected(self):
        for orders in ({"rows":["r0","r0"]},{"rows":["r1"]},{"columns":["c0","foreign"]},{"labels":[]},{"rows":None}):
            with self.assertRaises(AppError):convert(matrix(),orders)
        for obj in (matrix(["a","a"],["b"],[["0"],["1"]]),matrix(["r"],["c"],[[]])):
            with self.assertRaises(AppError):w.validate_object(obj)

    def test_witness_tamper_and_receiver_subject(self):
        obj=matrix();raw=w.native_bytes(w.PERMANSSON,obj);target,witness=convert(obj)
        for field in ("semantic_sha256","target_sha256","source_sha256","format","source_profile"):
            changed=dict(witness,**{field:H})
            with self.assertRaises(AppError):w.verify_exchange(raw,target,changed,obj,w.PERMANSSON,w.ENCABULATOR)
        bad=deepcopy(obj);bad["unit"]="dollars"
        with self.assertRaises(AppError):w.exchange(raw,w.PERMANSSON,w.ENCABULATOR,bad)
        bad=deepcopy(obj);bad["values"][0][0]="3/4"
        with self.assertRaises(AppError):w.verify_exchange(raw,w.native_bytes(w.ENCABULATOR,bad),witness,obj,w.PERMANSSON,w.ENCABULATOR)

    def test_boolean_null_absent_integer(self):
        obj=typed("boolean",value=True)
        convert(obj,target=w.PERMANSSON)
        with self.assertRaises(AppError):convert(obj)
        for bad in (typed("boolean",value=1),typed("boolean",value=None),typed("boolean"),typed("rational",value=True)):
            with self.assertRaises(AppError):w.validate_object(bad)
        self.assertNotEqual(w.native_bytes(w.PERMANSSON,{"v":True}),w.native_bytes(w.PERMANSSON,{"v":1}))

    def test_count_atom_order_and_scale_preserved(self):
        obj=typed("count_measure",labels=["x","y"],atoms=[["x","1"],["x","2"],["y","3"],["x","0"]])
        raw=w.native_bytes(w.PERMANSSON,obj);target,witness=convert(obj,{"labels":["y","x"]})
        found=w.decode(w.ENCABULATOR,target);self.assertEqual(found["atoms"],obj["atoms"])
        for atoms in ([["x","3"],["y","3"]],[["x","2"],["y","6"],["x","4"]],list(reversed(obj["atoms"]))):
            altered=dict(found,atoms=atoms)
            with self.assertRaises(AppError):w.verify_exchange(raw,w.native_bytes(w.ENCABULATOR,altered),witness,obj,w.PERMANSSON,w.ENCABULATOR,{"labels":["y","x"]})
        for atoms in ([["z","0"]],[["x","-1"]],[["x","1/2"]],[["x",1]]):
            with self.assertRaises(AppError):w.validate_object(dict(obj,atoms=atoms))

    def test_raw_not_normalized(self):
        for obj in (typed("raw_mass",labels=["x","y"],values=["2","3"]),typed("raw_mass",labels=["x"],values=["0"]),typed("subprobability",labels=["x"],values=["1/2"])):
            target,_=convert(obj);self.assertEqual(w.decode(w.ENCABULATOR,target),obj)
            with self.assertRaises(AppError):w.validate_object(dict(obj,kind="probability"))
        for obj in (typed("probability",labels=["x"],values=["0"]),typed("subprobability",labels=["x"],values=["2"]),typed("raw_mass",labels=["x"],values=["-1"]),typed("probability",labels=[],values=[])):
            with self.assertRaises(AppError):w.validate_object(obj)

    def test_complete_probabilities_and_signed_rewards(self):
        for obj in (typed("probability",labels=["x","y"],values=["1/3","2/3"]),typed("reward",labels=["x","y"],values=["-3/4","2"]),typed("interval",lower="0",upper="0")):
            convert(obj)
        with self.assertRaises(AppError):w.validate_object(typed("interval",lower="1",upper="0"))
        with self.assertRaises(AppError):w.validate_object(typed("reward",labels=["x","y"],values=["0"]))

    def test_actual_finite_world_canonical_parser(self):
        obj=world();convert(obj,target=w.PERMANSSON)
        with self.assertRaises(AppError):convert(obj)
        for field in ("P","U","alpha"):
            changed=deepcopy(obj);changed["model"][field][0]["weights"]={"bad":"1"}
            with self.assertRaises(AppError):w.validate_object(changed)
        changed=deepcopy(obj);changed["model"]["alpha"][0]["weights"]["a"]="2/2"
        with self.assertRaises(AppError):w.validate_object(changed)

    def test_modes_never_award_authority(self):
        for mode in sorted(w.MODES):
            found=w.validate_provider_execution(execution(mode),allowed_axioms=frozenset())
            self.assertEqual(found["status"],"CONTRACT_ONLY")
            for flag in ("proof_verified","origin_authenticated","permission_to_execute","independent_acceptance","release_authorized","empirical_identification"):
                self.assertIs(found[flag],False)

    def test_conditional_and_discharge_references(self):
        record=execution("native_conditional");record["discharged_antecedents"]={"p":H}
        self.assertEqual(w.validate_provider_execution(record,allowed_axioms=frozenset())["mode"],"native_conditional")
        with self.assertRaises(AppError):w.validate_provider_execution(dict(record,mode="native_closed"),allowed_axioms=frozenset())
        with self.assertRaises(AppError):w.validate_provider_execution(dict(record,used_antecedents={}),allowed_axioms=frozenset())
        with self.assertRaises(AppError):w.validate_provider_execution(dict(record,discharged_antecedents={"unknown":H}),allowed_axioms=frozenset())

    def test_axiom_policy_and_mode_separation(self):
        ff=dict(PIN,repository=w.FFBBP); rec=execution("source_lean",ff)
        w.validate_provider_execution(rec,allowed_axioms=frozenset())
        rec["lean"]["axioms"]=["propext"]
        for allowed in (frozenset(),frozenset({"propext"})):
            with self.assertRaises(AppError):w.validate_provider_execution(rec,allowed_axioms=allowed)
        rec=execution("receiving_lean",ff)
        with self.assertRaises(AppError):w.validate_provider_execution(rec,allowed_axioms=frozenset())
        rec=execution("receiving_lean");rec["lean"]["axioms"]=["propext"]
        w.validate_provider_execution(rec,allowed_axioms=frozenset({"propext"}))
        rec["lean"]["axioms"]=["sorryAx"]
        with self.assertRaises(AppError):w.validate_provider_execution(rec,allowed_axioms=frozenset({"sorryAx"}))

    def test_no_fabricated_lean_or_authority_fields(self):
        numeric=execution();lean=execution("source_lean")["lean"]
        for bad in (dict(numeric,lean=lean),dict(numeric,goal_sha256=H),dict(numeric,release_authorized=True),
                    dict(execution("unsupported"),result_sha256=H),dict(execution("evidence_reference"),used_antecedents={"p":H})):
            with self.assertRaises(AppError):w.validate_provider_execution(bad,allowed_axioms=frozenset())

    def test_policy_inactive_and_source_limits(self):
        policy=json.loads((ROOT/"research/post_v201/compatibility/foundational_policy.v2.json").read_text())
        self.assertEqual(set(policy["modes"]),w.MODES);self.assertEqual(set(policy["shared_kinds"]),w.SHARED)
        self.assertEqual(policy["strict_axiom_sets"][w.FFBBP],[]);self.assertTrue(all(v is False for v in policy["authority"].values()))
        for bad in (dict(PIN,commit="main"),dict(PIN,tree="b"*39),dict(PIN,repository="other/repo")):
            with self.assertRaises(AppError):w.validate_provider_execution(execution(source=bad),allowed_axioms=frozenset())


if __name__ == "__main__":unittest.main()
