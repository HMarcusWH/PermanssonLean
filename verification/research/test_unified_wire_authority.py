"""I02 controls across the installed adapter and preserved historical pilot."""
from copy import deepcopy
from dataclasses import replace
from hashlib import sha1, sha256
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / "apps/permansson/application-successor/src")]

from permansson_app.errors import AppError
from permansson_app.federation import authority_v2 as current
from permansson_app.federation import typed_exchange_v2 as wire
from research.post_v201.compatibility import authority as old_authority
from research.post_v201.compatibility import wire as old_wire


PROTECTED = {
    "research/post_v201/compatibility/wire.py": "20ec6debc8c04e0111a4a20074e151d53a11476a",
    "research/post_v201/compatibility/authority.py": "9ae1840ed91691db1cde777bc0007639f3d08453",
    "apps/permansson/application-successor/src/permansson_app/identity.py": "eaf0e4c2ce348df50c1b1b9cc46b30d08ac1b5d9",
    "apps/permansson/application-successor/src/permansson_app/federation/contracts.py": "5ced41b38780c10961394b29970b8467fa067c94",
}


def typed(kind, **fields):
    return {"format": wire.OBJECT, "kind": kind, "unit": "dimensionless", "time": "tick", **fields}


def bound(mode="native_numeric", used=None, repo=current.RECEIVER):
    used = {} if used is None else used
    hashes = {k: sha256(v).hexdigest() for k, v in
              {"goal": b"goal", "subject": b"subject", "result": b"result"}.items()}
    env = {"repository": repo, "commit": "a" * 40, "tree": "b" * 40, "toolchain": "synthetic",
           "closure_sha256": "c" * 64, "executable_sha256": "d" * 64,
           "verifier_sha256": "e" * 64, "rule_registry_sha256": "f" * 64,
           "resource_profile_sha256": "0" * 64}
    p = {"format": current.POLICY, "mode": mode, "capability": "synthetic.v2",
         "environment": env, "antecedents": {k: sha256(v).hexdigest() for k, v in used.items()},
         **{k + "_sha256": v for k, v in hashes.items()}}
    lean = None
    if mode in current.LEAN_MODES:
        p["allowed_axioms"] = []
        p["expected_lean"] = {"declaration": "Test.witness", "elaborated_type": "True", "universes": []}
        lean = {**p["expected_lean"], "axioms": []}
    o = current.Observation(mode, b"goal", b"subject", b"result", b"evidence", b"",
                            True, deepcopy(env), deepcopy(used), lean)
    return p, o


class WireAuthorityRegressionTests(unittest.TestCase):
    def test_historical_contract_blobs_are_unchanged(self):
        for path, expected in PROTECTED.items():
            raw = (ROOT / path).read_bytes()
            actual = sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
            with self.subTest(path=path):
                self.assertEqual(actual, expected)

    def test_shared_native_profiles_keep_old_exact_encoding(self):
        samples = [
            {"lower": "-7/3", "upper": "0", "unit": "score", "time": "tick"},
            {"\ue000": 1, "\U00010000": 2, "text": "\n\t\"\\"},
            {"shape": [0, 3], "rows": [], "columns": ["b", "a", "c"], "values": []},
            {"atoms": [["a", "2"], ["a", "0"], ["b", "7"]], "null_metadata": None},
        ]
        for profile in (wire.PERMANSSON, wire.ENCABULATOR):
            for value in samples:
                with self.subTest(profile=profile, value=value):
                    self.assertEqual(wire.native_bytes(profile, value), old_wire.native_bytes(profile, value))

    def test_existing_numeric_observation_core_is_preserved(self):
        p, o = bound()
        result = current.observed_receipt(p, o)
        environment = {k: v for k, v in o.environment.items() if k != "executable_sha256"}
        old = old_authority.Observation(o.mode, o.goal, o.subject, o.evidence,
                                         o.log, o.result, o.succeeded, o.used, environment)
        policy = {"mode": p["mode"], "goal_sha256": p["goal_sha256"],
                  "subject_sha256": p["subject_sha256"], "result_sha256": p["result_sha256"],
                  "environment": environment, "antecedents": p["antecedents"],
                  "allowed_axioms": [], "expected_lean": None}
        projection = {key: result[key] for key in
                      ("mode", "goal_sha256", "subject_sha256", "result_sha256",
                       "evidence_sha256", "log_sha256", "used")}
        projection["environment"] = environment
        self.assertEqual(old_authority.bind_receipt(policy, old, projection), projection)

    def test_I02_D01_duplicate_keys_and_rational_text(self):
        with self.assertRaises(AppError):
            wire.decode(wire.PERMANSSON, b'{"a":1,"a":2}')
        with self.assertRaises(AppError):
            wire.exact_object(typed("rational", value="2/4"))
        value = typed("rational", value="1/2")
        raw = wire.native_bytes(wire.PERMANSSON, value)
        self.assertEqual(wire.exchange(raw, wire.PERMANSSON, wire.ENCABULATOR, value)[0],
                         wire.native_bytes(wire.ENCABULATOR, value))

    def test_I02_D02_unicode_order_and_invalid_scalar(self):
        value = {"\U00010000": 2, "\ue000": 1}
        self.assertLess(wire.native_bytes(wire.PERMANSSON, value).index("\U00010000".encode()),
                        wire.native_bytes(wire.PERMANSSON, value).index("\ue000".encode()))
        self.assertLess(wire.native_bytes(wire.ENCABULATOR, value).index("\ue000".encode()),
                        wire.native_bytes(wire.ENCABULATOR, value).index("\U00010000".encode()))
        with self.assertRaises(AppError):
            wire.native_bytes(wire.PERMANSSON, {"bad": "\udfff"})

    def test_I02_D03_zero_rows_and_complete_axes(self):
        value = typed("matrix", shape=[0, 2], rows=[], columns=["a", "b"], values=[])
        mapped = wire.reorder(value, {"columns": ["b", "a"]})
        self.assertEqual(mapped["shape"], [0, 2])
        self.assertEqual(wire.reorder(mapped, {"columns": ["a", "b"]}), value)
        with self.assertRaises(AppError):
            wire.reorder(value, {"columns": ["a"]})

    def test_I02_D04_null_absence_boolean_integer(self):
        value = typed("boolean", value=False)
        self.assertEqual(wire.exact_object(value), value)
        for mutant in (dict(value, value=0), dict(value, value=None), dict(value, extra=None)):
            with self.subTest(mutant=mutant), self.assertRaises(AppError):
                wire.exact_object(mutant)
        missing = dict(value)
        del missing["value"]
        with self.assertRaises(AppError):
            wire.exact_object(missing)

    def test_I02_D05_raw_mass_cannot_be_normalized_by_exchange(self):
        raw_mass = typed("raw_mass", labels=["a", "b"], values=["2", "3"])
        normalized = typed("probability", labels=["a", "b"], values=["2/5", "3/5"])
        raw = wire.native_bytes(wire.PERMANSSON, raw_mass)
        out, receipt = wire.exchange(raw, wire.PERMANSSON, wire.ENCABULATOR, raw_mass)
        self.assertEqual(wire.decode(wire.ENCABULATOR, out)["values"], ["2", "3"])
        with self.assertRaises(AppError):
            wire.verify_exchange(raw, out, receipt, normalized, wire.PERMANSSON, wire.ENCABULATOR)

    def test_I02_D06_conditional_and_ffbbp_foundations(self):
        p, o = bound("native_conditional", used={"a": b"premise one", "b": b"premise two"})
        result = current.observed_receipt(p, o)
        with self.assertRaises(AppError):
            current.bind_receipt(p, replace(o, used={"a": b"premise one"}), result)
        with self.assertRaises(AppError):
            current.bind_receipt(p, o, dict(result, mode="native_closed"))
        p, o = bound("source_lean", repo=current.FFBBP)
        self.assertEqual(current.observed_receipt(p, o)["lean"]["axioms"], [])
        with self.assertRaises(AppError):
            current.observed_receipt(dict(p, allowed_axioms=["propext"]), o)

    def test_foundation_document_and_self_contained_schemas(self):
        policy = json.loads((ROOT / "research/post_v201/compatibility/foundational_policy.v2.json").read_bytes())
        self.assertEqual(set(policy["modes"]), current.MODES)
        self.assertEqual(policy["authority_defaults"], current.AUTHORITY)
        self.assertEqual({k: set(v) for k, v in policy["source_lean_axioms"].items()},
                         {k: set(v) for k, v in current.FOUNDATIONS.items()})
        self.assertEqual(set(policy["wire"]["object_kinds"]), wire.KINDS)
        self.assertEqual(policy["wire"]["limits"]["bytes"], wire.MAX_BYTES)
        self.assertFalse(policy["activation"])
        folder = ROOT / "apps/permansson/application-successor/src/permansson_app/data/schemas"
        for name in ("typed_exchange.v2.schema.json", "provider_execution.v2.schema.json"):
            value = json.loads((folder / name).read_bytes())
            pending = [value]
            while pending:
                item = pending.pop()
                if isinstance(item, dict):
                    if "$ref" in item:
                        self.assertTrue(item["$ref"].startswith("#/"), item["$ref"])
                    pending.extend(item.values())
                elif isinstance(item, list):
                    pending.extend(item)


if __name__ == "__main__":
    unittest.main()
