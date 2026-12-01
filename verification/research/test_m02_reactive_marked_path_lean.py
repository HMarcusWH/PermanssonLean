"""M-05 actual source-bound proof execution; fail-closed semantic controls."""
from __future__ import annotations
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT=Path(__file__).resolve().parents[2]
NS="PermanssonResearch.MultiAgent.ReactiveMarkedHistory"
MODULES=["PermanssonResearch/MultiAgent/ReactiveMarkedHistoryRows.lean","PermanssonResearch/MultiAgent/ReactiveMarkedHistoryTransport.lean","PermanssonResearch/MultiAgent/ReactiveMarkedHistoryFixture.lean"]
PROTECTED={"PermanssonResearch/MultiAgent/MarkedStrategicPathCountermodel.lean":"913cdb37d28e2f144ad9e42ae83d460781016f97","PermanssonResearch/MultiAgent/M02ActualMarkedHistoryFixture.lean":"5c51e495cc35977e5634c26064efca8680a0ccb2","PermanssonResearch/MultiAgent/AutonomousMarkedKernel.lean":"761ee3c9d3d53159fe2fd83c803661998c10992d","PermanssonResearch/MultiAgent/MarkedCouplingCountermodel.lean":"f6eb298d0a5c3cea05b5727a52f224763181aa62","PermanssonResearch/MultiAgent/AutonomousKey.lean":"0a60e1f9c3a2c0bd0b4d09a14a0b484739b4d0da","PermanssonResearch/MultiAgent/AutonomousSupportClosure.lean":"e28c870c4df4c4a9135d75611a532d781f5a491d","PermanssonResearch/MultiAgent/AutonomousAEMechanisms.lean":"c02e660a25cfc6df5d9feed2fbe567c5f2a16d8b","PermanssonResearch/MultiAgent/BehavioralAutonomy.lean":"15793145838fc39a9f9dcf517b2352dfbb685653","PermanssonResearch/MultiAgent/ChronologicalPathLaw.lean":"f8cc631874da0a04efb96d1709c11f7dcb61fc46","PermanssonResearch/MultiAgent/EndogenousClockTransport.lean":"e757ea6e4477b63748fad4815ef2206f394ade96","PermanssonResearch/MultiAgent/ProductGame.lean":"5b66e6b064a15cba9ad1f93e206951841d558716","PermanssonResearch/MultiAgent/Protocols.lean":"ea38c5498e85c03d24c6cc6a553a5f33cde406f2","PermanssonLean/StrategicWorld/InducedKernel.lean":"9d8c1d37665e085c86e328477ba9b953d9b9fbba","PermanssonLean/Quotient/PathLaw.lean":"eec7e0410475daa67b45fb5de1010c4e30c79c32","PermanssonLean/Probability/TotalVariation.lean":"7daf0f63f9398cc5e81785df1fdafbc525e7dd29","verification/research/test_m02_marked_actual_source_lean.py":"1d17479b04a682a59e476046c6998f68d1fb8c7d","verification/research/test_m02_actual_history_kernel_lean.py":"ef77d5d295b1a894f7c703363c1b7ab1935a0b9a","verification/research/test_next03_m02_marked_coupling.py":"0d37763091974616bcba71239f0dc24d3392f5cf","verification/research/tranche10_m02_scope_receipt_addendum.lean":"8be280b68de5a125aad88b51ce49486d9a8dc2c3","verification/research/test_x1_normalized_literal_mutation.py":"0d441de6417c2f485f75f2cd0b105c02b1b0d717","verification/research/test_a04_actual_four_process.py":"a5c94c6d6079f5e4e3723e4f858d469f11729e3d","verification/research/test_a04_actual_four_process_lean.py":"a62190666bc508c56a6b12a5ed6e0d8ce73243bb","verification/research/pr113_a2_successor_identity.py":"ed85ef347b78c2fcfe445f43d30ed1b626cf8e3b","verification/research/pr113_a2_successor_identity_v2.py":"31b5b95f8ebe39d5cd5d17051cfd3711eaa1ea33","verification/research/localized_prefix_support.py":"93462e9546ba494e8384d75ce49ff9020f831216","research/paper_closures/post_merge_79/acceptance_decisions.json":"6ff36648923d62c2211f802663adea7fb25a345b","research/paper_closures/post_merge_112/acceptance_decisions.json":"5c4dfb241c33d6d9bd40f11ca5186ec0c2965378","PermanssonResearch/Perturbation/FourProcessFactorizationModel.lean":"59bb2bd79075e6d9aeefdaaf472e15acf947f3ac","PermanssonResearch/Perturbation/FourProcessFactorizationCountermodel.lean":"9f08e25e422d1195721d35686bee8280a9e4bca6","PermanssonResearch/Perturbation/FourProcessFactorizationPremises.lean":"d7393ef95d26cc041c826f1590d93f4ccc43e955"}
DECLS=["PermanssonResearch.MultiAgent.ReactiveMarkedHistory.same_opponent_mechanism","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.same_common_mechanism","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.same_physical_kernel","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.reactive_not_strict","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.fair_isProbability","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.fair_atom","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.historyRow_isProbability","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.markRow_isProbability","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.reactive_history_row_atom","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.reference_history_row_atom","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.reactive_history_row_actual","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.historyRow_mark","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.reactive_marked_row_actual","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.markRow_atom","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.reactive_marked_row_atom","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.markRow_key","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.traceKernel_isMarkov","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.traceRow_isProbability","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.traceKernel_row","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.traceKernel_const","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.traceKernel_state_row","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.traceRow_recorded","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.traceRow_mark","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.traceRow_key","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.traceLaw_isProbability","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.trace_state_pathLaw_eq","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.traceMarginal_isProbability","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.trace_law_product","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.trace_eval","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.trace_initial_exact","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.recorded_transition_consistent","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.map_succ_infinitePi","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.measurable_markStream","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.markedLaw_isProbability","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.reactive_marked_pathLaw_eq","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.markedLaw_eval","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.measurable_prefixEvent","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.reactive_marked_prefix_atom","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.reference_mark_atom","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.reactive_marked_prefix_reference","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.empty_marked_prefix","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.postKeyLaw_isProbability","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.postKeyLaw_product","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.unmarked_stream_laws_equal","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.keyMarginal_isProbability","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.keyLaw_product","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.full_key_path_laws_equal","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.keyLaw_original","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.initial_key_preserved","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.measurable_diagonalEvent","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.aligned_row_diagonal","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.crossed_row_diagonal","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.marked_diagonal_event_mass","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.marked_stream_ne","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.marked_stream_tv_one","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.unmarked_stream_tv_zero","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.no_unmarked_separating_event","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.different_strict_mechanisms","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.measurable_oldKeyMarkStream","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.measurable_firstKeyTrueEvent","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.marked_first_key_true","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.old_key_first_true_zero","PermanssonResearch.MultiAgent.ReactiveMarkedHistory.old_key_marked_law_ne"]
NEGATIVES={"false_marked_equal":["markedLaw false false = markedLaw true false","eq_false (marked_stream_ne false)"],"false_strict":["PermanssonResearch.MultiAgent.IsStrictlyNonReactive PermanssonResearch.MultiAgent.MarkedStrategicPathCountermodel.opponent","eq_false reactive_not_strict"],"false_same_strict_mechanism":["PermanssonResearch.MultiAgent.M02ActualMarkedHistoryFixture.strictAnchor false = PermanssonResearch.MultiAgent.M02ActualMarkedHistoryFixture.strictAnchor true","eq_false different_strict_mechanisms"],"false_old_key":["markedLaw false false = oldKeyMarkedLaw false false","eq_false (old_key_marked_law_ne false)"],"false_erased_separation":["(∃ E : Set (ℕ → Bool), postKeyLaw false false E = 1 ∧ postKeyLaw true false E = 0)","eq_false (no_unmarked_separating_event false)"],"false_crossed_diagonal":["markedLaw true false diagonalEvent = 1","(marked_diagonal_event_mass false).2"]}

def require(ok,message):
    if not ok:
        raise RuntimeError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def positive_probe():
    return ("import PermanssonResearch.MultiAgent.ReactiveMarkedHistoryFixture\n" +
            "".join(f"#check @{name}\n#print axioms {name}\n" for name in DECLS))

def negative_probe(positive,label):
    statement,rewrite=NEGATIVES[label]
    extra=("\nopen MeasureTheory ProbabilityTheory Set\n"
           "open scoped ENNReal ProbabilityTheory\n"
           "open PermanssonLean\n"
           f"open {NS}\nnamespace {NS}.Negative\n"
           f"theorem reject_{label} : {statement} := by\n"
           f"  rw [{rewrite}]\n  norm_num\n"
           f"end {NS}.Negative\n")
    lines=extra.splitlines()
    start=next(i for i,l in enumerate(lines) if l.startswith("theorem reject_"))
    end=next(i for i,l in enumerate(lines) if l.startswith("  norm_num"))
    return positive+extra,(len(positive.splitlines())+1+start,len(positive.splitlines())+1+end)

def run_audit(root, output_dir, timeout=600):
    from test_x1_normalized_literal_mutation import check_axioms, semantic_rejection, INVALID
    root, out = Path(root).resolve(), Path(output_dir).resolve()
    require(out != root and root not in out.parents, "evidence output must be outside checkout")
    out.mkdir(parents=True, exist_ok=False)
    report = {"status": "RUNNING", "scope": "M05_ACTUAL_REACTIVE_MARKED_HISTORY",
              "independent_acceptance": False, "authenticated_ci_receipt": False,
              "executions": {}, "negative_controls": {}}

    def save():
        (out / "receipt.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    def git(*args):
        return subprocess.check_output(["git", "--no-replace-objects", "-C", str(root), *args], timeout=30)

    def execute(label, args):
        try:
            run = subprocess.run(args, cwd=root, capture_output=True, timeout=timeout)
        except (OSError, subprocess.TimeoutExpired) as exc:
            raw = str(exc).encode("utf-8")
            (out / (label + ".out")).write_bytes(raw)
            report["executions"][label] = {"command": args, "returncode": None,
                                            "log_sha256": digest(raw), "status": "INVALID_ENVIRONMENT"}
            save()
            raise
        raw = run.stdout + b"\n" + run.stderr
        (out / (label + ".out")).write_bytes(raw)
        report["executions"][label] = {"command": args, "returncode": run.returncode,
                                        "log_sha256": digest(raw)}
        save()
        return run.returncode, raw.decode("utf-8", errors="replace")

    try:
        require(not git("status", "--porcelain=v1", "--untracked-files=all").strip(), "dirty source checkout")
        report["head"] = git("rev-parse", "HEAD").decode().strip()
        report["tree"] = git("rev-parse", "HEAD^{tree}").decode().strip()
        report["ci_context_unverified"] = {k: os.environ.get(k) for k in
            ("GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_JOB")}
        paths = list(PROTECTED) + list(MODULES) + ["PermanssonResearch.lean", "lean-toolchain",
            "lake-manifest.json", "verification/research/test_m02_reactive_marked_path.py",
            "verification/research/test_m02_reactive_marked_path_lean.py",
            "verification/research/m02_reactive_marked_fixture.json"]
        report["sources"] = {}
        for path in paths:
            raw = (root / path).read_bytes()
            require(raw == git("show", "HEAD:" + path), "non-Git source bytes: " + path)
            blob = git("rev-parse", "HEAD:" + path).decode().strip()
            if path in PROTECTED:
                require(blob == PROTECTED[path], "protected provider changed: " + path)
            report["sources"][path] = {"sha256": digest(raw), "git_blob": blob}
        require((root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.34.0", "wrong Lean pin")
        manifest = json.loads((root / "lake-manifest.json").read_bytes())
        require(any(p.get("name") == "mathlib" and p.get("rev") == "5ed2965256430c3649e86755f9576b54eca72435"
                    for p in manifest["packages"]), "wrong mathlib pin")
        cmd = ["lake", "env", "lean"]
        code, log = execute("compiler_version", cmd + ["--version"])
        require(code == 0 and "version 4.34.0," in log, "wrong measured compiler")
        for module in MODULES:
            code, log = execute(Path(module).stem, cmd + [str(root / module)])
            require(code == 0 and not INVALID.search(log), "module proof failed: " + module + "\n" + log[-3000:])
        positive = positive_probe()
        pos = out / "ReactiveMarkedPositive.lean"
        pos.write_bytes(positive.encode("utf-8"))
        report["positive_probe_sha256"] = digest(pos.read_bytes())
        code, log = execute("positive", cmd + [str(pos)])
        require(code == 0 and not INVALID.search(log), "positive audit failed: " + log[-3000:])
        report["axioms"] = check_axioms(log, DECLS)
        report["positive_type_and_axiom_output"] = log
        for label in NEGATIVES:
            candidate, span = negative_probe(positive, label)
            require(candidate.startswith(positive), "positive control changed")
            neg = out / (label + ".lean")
            neg.write_bytes(candidate.encode("utf-8"))
            code, log = execute(label, cmd + [str(neg)])
            accepted = semantic_rejection(code, log, span, neg)
            report["negative_controls"][label] = {"span": span, "probe_sha256": digest(neg.read_bytes()),
                "status": "EXPECTED_MATHEMATICAL_REJECTION" if accepted else "INVALID_REJECTION",
                "diagnostic": log[-1800:]}
            require(accepted, "not the intended negative " + label + ": " + log[-1800:])
        require(git("rev-parse", "HEAD").decode().strip() == report["head"], "source head changed")
        require(all(digest((root / p).read_bytes()) == v["sha256"] for p, v in report["sources"].items()),
                "source bytes changed")
        require(not git("status", "--porcelain=v1", "--untracked-files=all").strip(), "source checkout changed")
        report["status"] = "PASS_CANDIDATE_EXECUTION"
        return report
    except Exception as exc:
        report.update(status="FAIL", error=str(exc))
        raise
    finally:
        save()
        print("M05_REACTIVE_MARKED_CANDIDATE " + json.dumps(report, sort_keys=True), flush=True)




class ReactiveMarkedLean(unittest.TestCase):
    def test_negative_layout(self):
        self.assertEqual(len(DECLS),len(set(DECLS)))
        self.assertEqual(len(NEGATIVES),6)
        for label in NEGATIVES:
            pos=positive_probe()
            neg,(lo,hi)=negative_probe(pos,label)
            self.assertTrue(neg.startswith(pos))
            self.assertTrue(neg.splitlines()[lo-1].startswith("theorem reject_"))
            self.assertEqual(neg.splitlines()[hi-1],"  norm_num")

    def test_live_reactive_marked_path(self):
        timeout=int(os.environ.get("PERMANSSON_M05_CHECK_TIMEOUT","600"))
        parent=Path(tempfile.mkdtemp(prefix="permansson-m05-",dir=os.environ.get("RUNNER_TEMP")))
        result=run_audit(ROOT,parent/"candidate",timeout)
        self.assertEqual(result["status"],"PASS_CANDIDATE_EXECUTION")
        self.assertEqual(set(result["negative_controls"]),set(NEGATIVES))
        self.assertEqual(set(result["axioms"]),set(DECLS))

if __name__ == "__main__":
    unittest.main()
