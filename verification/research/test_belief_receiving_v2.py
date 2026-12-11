"""Installed complete-belief reception and chronology discriminator controls.

Source generation is tested here; compilation and axiom evidence must come
from an actual receiving executor. These tests do not assert Lean success.
"""
import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from types import ModuleType
import unittest

ROOT = Path(__file__).resolve().parents[2]
APP = ROOT / "apps/permansson/application-successor/src"
sys.path.insert(0, str(APP))
sys.path.insert(0, str(ROOT / "verification/research"))

from permansson_app.composition_v2.belief import compute, verify
from permansson_app.errors import AppError
from permansson_app.proof.belief_law_v2 import emit_source
from test_composition_belief_feasibility_provider import fixture, request as fixture_request

EXAMPLES = APP / "permansson_app/data/examples"


def sample(name="belief_tree"):
    return json.loads((EXAMPLES / (name + ".v1.json")).read_bytes())


class BeliefReceivingV2(unittest.TestCase):
    def test_existing_full_law_and_both_chronology_phases(self):
        raw = sample()
        evidence = compute(raw)
        self.assertTrue(verify(raw, evidence))
        self.assertEqual(evidence["result"]["selected_terminal_law"], ["55/64", "9/64"])
        self.assertEqual((evidence["result"]["optimum"], evidence["result"]["blind"],
                          evidence["result"]["gain"]), ("55/64", "3/4", "7/64"))
        source, meta = emit_source(raw, evidence)
        for token in ("CompleteTreeChecks", "completeTreeChecks_sound", "completeBlindValue",
                      "initial_chronology", "successor_chronology", "initial_joint_law",
                      "successor_joint_law", "posterior_version_ae", "R.fst", "complete_law_guarantee"):
            self.assertIn(token, source)
        self.assertNotIn("checkBeliefTree ", source)
        self.assertNotIn("set_option maxHeartbeats 0", source)
        self.assertEqual(meta["lean_status"], "NOT_EXECUTED")
        self.assertFalse(meta["production_ready"])

    def test_dead_continuation_does_not_replace_negative_optimum(self):
        raw = fixture_request(fixture())
        evidence = compute(raw)
        self.assertEqual((evidence["result"]["optimum"], evidence["result"]["blind"]), ("-1", "-1"))
        first = evidence["provider"]["optimal_policy_tree"]["observations"][0]
        self.assertEqual(first["available_actions"], ["a0", "a1"])
        self.assertEqual(first["action_scores"], {"a1": "-1"})
        source, _ = emit_source(raw, evidence)
        self.assertIn("completeBlindValue_actual", source)
        self.assertIn("(-1 : ℚ)", source)
        forged = copy.deepcopy(evidence)
        forged["result"]["optimum"] = "0"
        self.assertFalse(verify(raw, forged))

    def test_absent_blind_value_remains_none(self):
        raw = fixture_request(fixture(reveal=True, mixed=True))
        evidence = compute(raw)
        self.assertEqual(evidence["result"]["optimum"], "-1")
        self.assertIsNone(evidence["result"]["blind"])
        self.assertIsNone(evidence["result"]["gain"])
        source, _ = emit_source(raw, evidence)
        self.assertIn("completeBlindValue_none_iff", source)
        self.assertIn("no_legal_sequence", source)
        forged = copy.deepcopy(evidence)
        forged["result"]["blind"] = "0"
        forged["result"]["gain"] = "-1"
        self.assertFalse(verify(raw, forged))

    def test_empty_common_menu_proves_policy_absence(self):
        raw = fixture_request(fixture(mixed=True, reward=0))
        evidence = compute(raw)
        self.assertIsNone(evidence["provider"])
        self.assertIsNone(evidence["result"]["optimum"])
        self.assertIsNone(evidence["result"]["selected_terminal_law"])
        source, meta = emit_source(raw, evidence)
        self.assertIn("completeRootValue_none_iff", source)
        self.assertIn("no_legal_policy", source)
        self.assertNotIn("complete_law_guarantee", source)
        self.assertEqual(meta["policy_status"], "ABSENT")

    def test_one_step_is_exactly_the_one_transition_law(self):
        raw = sample("belief")
        evidence = compute(raw)
        self.assertIsNotNone(evidence["one_step_provider"])
        self.assertEqual(evidence["one_step_provider"]["next_world_law"],
                         evidence["provider"]["terminal_joint_law"])
        source, _ = emit_source(raw, evidence)
        self.assertIn("Original request SHA-256: " + evidence["request_sha256"], source)
        self.assertNotEqual(evidence["request_sha256"], evidence["normalized_request_sha256"])

    def test_finite_null_branch_does_not_claim_nonatomic_impossibility(self):
        raw = sample()
        evidence = compute(raw)
        null = evidence["provider"]["optimal_policy_tree"]["observations"][2]
        self.assertEqual(null["observation_probability"], "0")
        self.assertIsNone(null["posterior"])
        self.assertIsNone(null["selected_action"])
        self.assertEqual(evidence["verification"]["null_scope"], "FINITE_ZERO_MASS_BRANCHES_ONLY")
        forged = copy.deepcopy(evidence)
        forged["verification"]["null_scope"] = "NULL_SINGLETON_IS_IMPOSSIBLE_IN_ANY_SPACE"
        self.assertFalse(verify(raw, forged))
        with self.assertRaises((ValueError, AppError)):
            compute({**raw, "nonatomic_support": True})

    def test_changed_marginal_cannot_reuse_posterior_evidence(self):
        raw = sample()
        evidence = compute(raw)
        changed = copy.deepcopy(raw)
        changed["likelihoods"][0]["weights"] = {"green": "1", "red": "0", "unseen": "0"}
        self.assertFalse(verify(changed, evidence))
        with self.assertRaises(ValueError):
            emit_source(changed, evidence)

    def test_hidden_state_policy_and_unknown_menu_are_rejected(self):
        raw = sample()
        original = compute(raw)
        for field in ("hidden", "action"):
            evidence = copy.deepcopy(original)
            row = evidence["provider"]["optimal_policy_tree"]["observations"][0]
            if field == "hidden":
                row["hidden_state_action"] = {"healthy": "leave", "damaged": "repair"}
            else:
                row["selected_action"] = "unknown"
            self.assertFalse(verify(raw, evidence))

    def test_terminal_law_chronology_and_authority_swap_fail(self):
        raw = sample()
        original = compute(raw)
        for field in ("law", "chronology", "authority", "source"):
            evidence = copy.deepcopy(original)
            if field == "law":
                evidence["provider"]["terminal_joint_law"] = ["1", "0"]
            elif field == "chronology":
                evidence["chronology"]["initial"] = "ACT_THEN_OBSERVE"
            elif field == "authority":
                evidence["verification"]["lean_status"] = "COMPILED"
            else:
                evidence["source_bundle_sha256"] = "0" * 64
            self.assertFalse(verify(raw, evidence))
            with self.assertRaises(ValueError):
                emit_source(raw, evidence)

    def test_private_source_namespace_is_not_adopted(self):
        key = "permansson_app._verified_complete_belief_v2"
        self.assertNotIn(key, sys.modules)
        sys.modules[key] = ModuleType(key)
        try:
            with self.assertRaises(ValueError):
                compute(sample())
        finally:
            sys.modules.pop(key, None)
        self.assertTrue(verify(sample(), compute(sample())))
        self.assertFalse(any(name.startswith(key) for name in sys.modules))

    def test_standalone_installed_source_with_hostile_research_package(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            installed, work = base / "installed", base / "work"
            work.mkdir()
            shutil.copytree(APP / "permansson_app", installed / "permansson_app",
                            ignore=shutil.ignore_patterns("__pycache__", "*.pyc"))
            poison = work / "verification"
            poison.mkdir()
            marker = work / "poisoned"
            (poison / "__init__.py").write_text(f"open({str(marker)!r},'w').close()\nraise RuntimeError('poison')\n")
            inp = work / "input.json"
            inp.write_text(json.dumps(fixture_request(fixture(reveal=True, mixed=True))))
            code = ("import sys,json;sys.path.insert(0,sys.argv[1]);"
                    "from permansson_app.composition_v2.belief import compute;"
                    "from permansson_app.proof.belief_law_v2 import emit_source;"
                    "raw=json.load(open(sys.argv[2]));e=compute(raw);s,m=emit_source(raw,e);"
                    "print(json.dumps({'evidence':e,'metadata':m,'source_bytes':len(s.encode())}))")
            process = subprocess.run([sys.executable, "-I", "-S", "-B", "-c", code, str(installed), str(inp)],
                                     cwd=work, env={**os.environ, "PYTHONPATH": str(work)},
                                     capture_output=True, timeout=30)
            self.assertEqual(process.returncode, 0, process.stderr.decode())
            output = json.loads(process.stdout)
            self.assertIsNone(output["evidence"]["result"]["blind"])
            self.assertGreater(output["source_bytes"], 1000)
            self.assertFalse(marker.exists())

    def test_capsule_modification_fails_before_source_execution(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            installed = base / "installed"
            shutil.copytree(APP / "permansson_app", installed / "permansson_app",
                            ignore=shutil.ignore_patterns("__pycache__", "*.pyc"))
            capsule = installed / "permansson_app/data/native_graph_sources.v2.json"
            obj = json.loads(capsule.read_bytes())
            obj["sources"]["verification/research/composition/complete_belief.py"] = "raise RuntimeError('foreign-code')\n"
            capsule.write_text(json.dumps(obj))
            inp = base / "input.json"
            inp.write_text(json.dumps(sample()))
            code = ("import sys,json;sys.path.insert(0,sys.argv[1]);"
                    "from permansson_app.composition_v2.belief import compute;compute(json.load(open(sys.argv[2])))")
            process = subprocess.run([sys.executable, "-I", "-S", "-B", "-c", code, str(installed), str(inp)],
                                     cwd=base, capture_output=True, timeout=30)
            self.assertNotEqual(process.returncode, 0)
            self.assertIn(b"receiver-owned digest", process.stderr)
            self.assertNotIn(b"foreign-code", process.stderr)


if __name__ == "__main__":
    unittest.main()
