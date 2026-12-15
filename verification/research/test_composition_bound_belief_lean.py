"""R5b source-bound actual provider replay and strict compiler-negative evidence."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from native_a01_provenance_v3 import current_source_pins

from test_x1_normalized_literal_mutation import check_axioms, semantic_rejection, INVALID
from test_a04_actual_four_process import check_exact_additive_root, check_research_root
from test_composition_providers_lean import failure_frames, compiler_summary
from test_composition_bound_belief import candidate
from verification.research.composition.belief_tree_emit import emit_bound_belief, GEN_DECLS

ROOT = Path(__file__).resolve().parents[2]
BASE = "e5455f29cc5b0c93c9110abc2928b5730800f283"
BASE_TREE = "4666e1f7db7af95a2313b1050f6e62e048e4cbd7"
MANIFEST = "research/post_v201/composition/a01c3b_evidence_manifest.json"
DRIVER = "verification/research/test_composition_bound_belief_lean.py"
MODULES = ["PermanssonResearch/Composition/BoundBeliefComposition.lean"]
DECLS = [
    "PermanssonResearch.Composition.checkBoundBelief_sound",
    "PermanssonResearch.Composition.bound_belief_initial_observation",
    "PermanssonResearch.Composition.bound_belief_later_observation",
    "PermanssonResearch.Composition.checked_bound_belief_optimum",
    "PermanssonResearch.Composition.checked_bound_belief_terminal",
    "PermanssonResearch.Composition.checked_bound_belief_blind",
    "PermanssonResearch.Composition.checked_bound_belief_gain",
    "PermanssonResearch.Composition.checked_bound_belief"
]
NEGATIVES = {
    "wrong_optimum": "checkBoundBelief subject { claim with optimum := 7/8, gain := 1/8 }",
    "wrong_blind": "checkBoundBelief subject { claim with blind := 55/64, gain := 0 }",
    "wrong_gain": "checkBoundBelief subject { claim with gain := 0 }",
    "swapped_terminal_law": "checkBoundBelief subject { claim with law := fun y => if y.2 = 0 then 9/64 else 55/64 }",
    "wrong_initial_readout": "decide ((∑ y : Joint 1 2, observe obsInput prior.weight (2 : Fin 3) y) = (1 : ℚ))"
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(raw):
    return sha256(raw).hexdigest()


def positive_probe():
    return ("import PermanssonResearch.Composition.BoundBeliefComposition\n" +
            "".join(f"#check @{n}\n#print axioms {n}\n" for n in DECLS))


def negative_probe(positive, label):
    expr = NEGATIVES[label]
    extra = ("\nnamespace PermanssonResearch.Composition.ReifiedBoundBelief.Negative\n"
             "open PermanssonResearch.Composition\n"
             "open PermanssonResearch.Composition.ReifiedBoundBelief\n"
             "open PermanssonResearch.ApplicationBridge.ReifiedBelief\n"
             "open PermanssonResearch.ApplicationBridge.BeliefTreeReceipt\n"
             "set_option maxHeartbeats 0\nset_option maxRecDepth 8192\n"
             f"theorem reject_{label} : {expr} = true := by\n"
             f"  have hf : {expr} = false := by decide +kernel\n"
             "  rw [hf]\n"
             "  clear hf\n"
             "  norm_num\n"
             "end PermanssonResearch.Composition.ReifiedBoundBelief.Negative\n")
    off = len(positive.splitlines())
    lines = extra.splitlines()
    lo = off + 1 + next(i for i, l in enumerate(lines) if l.startswith("theorem reject_"))
    hi = off + 1 + next(i for i, l in enumerate(lines) if l == "  norm_num")
    return positive + extra, (lo, hi)


def run_audit(root, output, timeout=600):
    root, out = Path(root).resolve(), Path(output).resolve()
    require(root != out and root not in out.parents, "output inside source")
    out.mkdir(parents=True, exist_ok=False)
    report = {"scope": "A01C3B_R5_BOUND_OBSERVE_FIRST_BELIEF_TREE",
              "status": "RUNNING", "independent_acceptance": False,
              "authenticated_ci_receipt": False, "sources": {},
              "executions": {}, "negative_controls": {}}

    def git(*args):
        return subprocess.check_output(
            ["git", "--no-replace-objects", "-C", str(root), *args], timeout=60)

    def recover(label, path):
        if path.is_file():
            for frame in failure_frames(label, path.read_bytes()):
                print("A01C3B_FAILURE_BYTES " + json.dumps(frame, sort_keys=True), flush=True)

    def execute(label, args, source=None):
        output_path = out / (label + ".out")
        try:
            r = subprocess.run(args, cwd=root, capture_output=True, timeout=timeout)
            raw = r.stdout + b"\n" + r.stderr
        except (OSError, subprocess.TimeoutExpired) as exc:
            raw = ((getattr(exc, "stdout", None) or b"") + b"\n" +
                   (getattr(exc, "stderr", None) or b"") + b"\n" +
                   str(exc).encode("utf-8"))
            output_path.write_bytes(raw)
            report["executions"][label] = {"command": args, "returncode": None,
                "log_sha256": digest(raw), "status": "INVALID_ENVIRONMENT"}
            if source is not None:
                recover(label + ":source", source)
            recover(label + ":log", output_path)
            raise
        output_path.write_bytes(raw)
        report["executions"][label] = {"command": args, "returncode": r.returncode,
                                      "log_sha256": digest(raw)}
        return r.returncode, raw.decode("utf-8", errors="replace")

    try:
        require(not git("status", "--porcelain=v1", "--untracked-files=all").strip(),
                "dirty source")
        report["head"] = git("rev-parse", "HEAD").decode().strip()
        report["tree"] = git("rev-parse", "HEAD^{tree}").decode().strip()
        report["ci_context_unverified"] = {k: os.environ.get(k) for k in
            ("GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_JOB")}
        manifest = json.loads((root / MANIFEST).read_bytes())
        require(manifest["baseline"] == BASE and manifest["baseline_tree"] == BASE_TREE
                and manifest["declarations"] == DECLS
                and manifest["generated_declarations"] == GEN_DECLS
                and manifest["negative_controls"] == list(NEGATIVES),
                "manifest contract changed")
        require(git("rev-parse", BASE + "^{tree}").decode().strip() == BASE_TREE,
                "foreign baseline")
        git("merge-base", "--is-ancestor", BASE, "HEAD")
        protected = manifest["protected_provider_blobs"]
        expected = {**protected, **manifest["source_blobs"], DRIVER: manifest["compiler_driver_blob"]}
        expected = current_source_pins(git, MANIFEST, expected, report)
        require(len(expected) == manifest["expected_pinned_sources"], "pin inventory mismatch")
        require(set(MODULES) <= set(manifest["source_blobs"]), "missing R5b modules")
        for path in [*expected, MANIFEST, "PermanssonResearch.lean"]:
            raw = (root / path).read_bytes()
            require(raw == git("show", "HEAD:" + path), "non-Git bytes: " + path)
            blob = git("rev-parse", "HEAD:" + path).decode().strip()
            require(path not in expected or blob == expected[path], "source blob mismatch: " + path)
            if path in protected:
                require(git("rev-parse", BASE + ":" + path).decode().strip() == protected[path],
                        "protected baseline mismatch: " + path)
            report["sources"][path] = {"git_blob": blob, "sha256": digest(raw)}
        require(len(report["sources"]) == manifest["expected_source_records"], "record inventory")
        require((root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.34.0",
                "wrong Lean pin")
        lock = json.loads((root / "lake-manifest.json").read_bytes())
        require(any(p.get("name") == "mathlib" and p.get("rev") ==
                    "5ed2965256430c3649e86755f9576b54eca72435" for p in lock["packages"]),
                "wrong mathlib pin")

        def research_paths(rev):
            return {p.decode("utf-8", "strict") for p in
                    git("ls-tree", "-r", "-z", "--name-only", rev,
                        "--", "PermanssonResearch/").split(b"\0") if p.endswith(b".lean")}

        before, after = research_paths(BASE), research_paths("HEAD")
        require(before <= after and set(MODULES) <= after - before, "research inventory")
        additions = {("import " + p.removesuffix(".lean").replace("/", ".") + "\n").encode()
                     for p in after - before}
        current = (root / "PermanssonResearch.lean").read_bytes()
        require(check_exact_additive_root(current, git("show", BASE + ":PermanssonResearch.lean"),
                                          additions) == len(additions), "root inverse")
        require(check_research_root(current.decode("utf-8"),
                {p.removesuffix(".lean").replace("/", ".") for p in after}) == len(after),
                "root import coverage")
        code, log = execute("compiler_version", ["lake", "env", "lean", "--version"])
        require(code == 0 and "version 4.34.0," in log, "wrong measured compiler")
        for path in MODULES:
            code, log = execute(Path(path).stem, ["lake", "env", "lean", str(root / path)],
                                root / path)
            if code != 0 or INVALID.search(log):
                recover(Path(path).stem + ":source", root / path)
                recover(Path(path).stem + ":log", out / (Path(path).stem + ".out"))
                raise RuntimeError("R5b module failed: " + compiler_summary(log))
        source = positive_probe()
        probe = out / "BoundBeliefStatic.lean"
        probe.write_bytes(source.encode("utf-8"))
        try:
            code, log = execute("static", ["lake", "env", "lean", str(probe)], probe)
            require(code == 0 and not INVALID.search(log), "static: " + compiler_summary(log))
            report["static_axioms"] = check_axioms(log, DECLS)
            report["static_type_and_axiom_output"] = log
        except Exception:
            recover("static:source", probe)
            recover("static:log", out / "static.out")
            raise
        raw, wire, checked = candidate()
        source, meta = emit_bound_belief(raw, wire)
        require(checked["status"] == "VERIFIED_EXACT_RATIONAL_CANDIDATE"
                and checked["result"]["optimum"] == "55/64"
                and checked["result"]["blind"] == "3/4"
                and checked["result"]["gain"] == "7/64"
                and checked["result"]["initial_observation_law"] == ["1/2", "1/2", "0"]
                and checked["result"]["complete_plans"] == 64
                and meta["theorem_qualified_names"] == GEN_DECLS
                and meta["source_sha256"] == digest(source.encode("utf-8"))
                and meta["request_bytes_sha256"] == digest(raw)
                and meta["receipt_bytes_sha256"] == digest(wire)
                and meta["provider_receipt_sha256"] == checked["provider_receipt_sha256"]
                and meta["lean_status"] == "NOT_EXECUTED"
                and meta["origin_authenticated"] is False
                and meta["independent_acceptance"] is False
                and meta["empirical_identification"] == "NOT_IDENTIFIED",
                "R5b exact generated-source identity contract")
        generated = out / "ReifiedBoundBelief.lean"
        generated.write_bytes(source.encode("utf-8"))
        (out / "generated_request.json").write_bytes(raw)
        (out / "generated_candidate_receipt.json").write_bytes(wire)
        report["generated_source_metadata"] = meta
        report["exact_path_result"] = checked["result"]
        try:
            code, log = execute("generated", ["lake", "env", "lean", str(generated)], generated)
            require(code == 0 and not INVALID.search(log), "generated: " + compiler_summary(log))
            report["generated_axioms"] = check_axioms(log, GEN_DECLS)
            report["generated_type_and_axiom_output"] = log
        except Exception:
            recover("generated:source", generated)
            recover("generated:log", out / "generated.out")
            raise
        for label in NEGATIVES:
            mutated, span = negative_probe(source, label)
            require(mutated.startswith(source), "positive source changed")
            neg = out / (label + ".lean")
            neg.write_bytes(mutated.encode("utf-8"))
            code, log = execute(label, ["lake", "env", "lean", str(neg)], neg)
            ok = semantic_rejection(code, log, span, neg)
            try:
                check_axioms(log, GEN_DECLS)
            except ValueError:
                ok = False
            report["negative_controls"][label] = {
                "span": span, "probe_sha256": digest(neg.read_bytes()),
                "status": "EXPECTED_MATHEMATICAL_REJECTION" if ok else "INVALID_REJECTION",
                "diagnostic": log[-1800:]}
            if not ok:
                recover(label + ":source", neg)
                recover(label + ":log", out / (label + ".out"))
                raise RuntimeError(label + ": " + compiler_summary(log))
        require(git("rev-parse", "HEAD").decode().strip() == report["head"], "head moved")
        require(all(digest((root / p).read_bytes()) == v["sha256"]
                    for p, v in report["sources"].items()), "source changed")
        require(not git("status", "--porcelain=v1", "--untracked-files=all").strip(),
                "checkout changed")
        report["status"] = "PASS_CANDIDATE_EXECUTION"
        return report
    except Exception as exc:
        report.update(status="FAIL", error=str(exc))
        raise
    finally:
        (out / "receipt.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print("A01C3B_BELIEF_RESIDENCE_CANDIDATE " + json.dumps(report, sort_keys=True), flush=True)


class BoundBeliefLean(unittest.TestCase):
    def test_negative_layout(self):
        self.assertEqual(len(DECLS), 8)
        self.assertEqual(len(set(DECLS)), 8)
        self.assertEqual(len(GEN_DECLS), 17)
        self.assertEqual(len(set(GEN_DECLS)), 17)
        self.assertEqual(len(NEGATIVES), 5)
        for label in NEGATIVES:
            positive = positive_probe()
            source, (lo, hi) = negative_probe(positive, label)
            self.assertTrue(source.startswith(positive))
            self.assertEqual(source.splitlines()[lo-1], f"theorem reject_{label} : {NEGATIVES[label]} = true := by")
            self.assertEqual(source.splitlines()[hi-1], "  norm_num")

    def test_live_bound_belief(self):
        parent = Path(tempfile.mkdtemp(prefix="permansson-a01c3b-",
                                      dir=os.environ.get("RUNNER_TEMP")))
        report = run_audit(ROOT, parent / "candidate",
                           int(os.environ.get("PERMANSSON_A01C3B_CHECK_TIMEOUT", "600")))
        self.assertEqual(report["status"], "PASS_CANDIDATE_EXECUTION")
        self.assertEqual(set(report["static_axioms"]), set(DECLS))
        self.assertEqual(set(report["generated_axioms"]), set(GEN_DECLS))
        self.assertEqual(set(report["negative_controls"]), set(NEGATIVES))


if __name__ == "__main__":
    unittest.main()
