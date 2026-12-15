"""A-01b literal finite provider binding, generated replay and strict negatives."""
from __future__ import annotations

import base64
import hashlib
import re
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from native_a01_provenance_v3 import current_source_pins

from test_x1_normalized_literal_mutation import check_axioms, semantic_rejection, INVALID
from test_a04_actual_four_process import check_exact_additive_root, check_research_root

ROOT = Path(__file__).resolve().parents[2]
BASE = "70569629d99427e3dab4c7d737dbb02d37603e0d"
BASE_ROOT = "18664b33adf18804ba340854f96894da75ff5442"
NS = "PermanssonResearch.Composition"
FIX = NS + ".ProviderFixture"
MANIFEST = "research/post_v201/composition/a01b_evidence_manifest.json"
MODULES = [
    "PermanssonResearch/Composition/FiniteProviderSubject.lean",
    "PermanssonResearch/Composition/InducedKernelBinding.lean",
    "PermanssonResearch/Composition/FinitePropertyBinding.lean",
    "PermanssonResearch/Composition/CQ1CertificateBinding.lean",
    "PermanssonResearch/Composition/CQ1TransportBinding.lean",
    "PermanssonResearch/Composition/FiniteProviderPipeline.lean",
    "PermanssonResearch/Composition/FiniteProviderFixtures.lean"
]
DECLS = [
    "PermanssonResearch.Composition.original_held_fixed",
    "PermanssonResearch.Composition.approximate_held_fixed",
    "PermanssonResearch.Composition.matrix_eq_of_entries",
    "PermanssonResearch.Composition.matrixBinding_eq",
    "PermanssonResearch.Composition.checkMatrixBinding_sound",
    "PermanssonResearch.Composition.bound_matrix_atom",
    "PermanssonResearch.Composition.checked_matrices",
    "PermanssonResearch.Composition.checked_bound_survival",
    "PermanssonResearch.Composition.checked_bound_prefix",
    "PermanssonResearch.Composition.checked_survival_pair",
    "PermanssonResearch.Composition.checked_cq1_binding",
    "PermanssonResearch.Composition.checked_transport_binding",
    "PermanssonResearch.Composition.provider_earlier",
    "PermanssonResearch.Composition.provider_local_sound",
    "PermanssonResearch.Composition.finite_provider_pipeline_sound",
    "PermanssonResearch.Composition.finite_provider_final",
    "PermanssonResearch.Composition.ProviderFixture.mix_held_fixed",
    "PermanssonResearch.Composition.ProviderFixture.fixture_original",
    "PermanssonResearch.Composition.ProviderFixture.fixture_approximate",
    "PermanssonResearch.Composition.ProviderFixture.fixture_matrix_checks",
    "PermanssonResearch.Composition.ProviderFixture.fixture_survival_checks",
    "PermanssonResearch.Composition.ProviderFixture.fixture_cq1_check",
    "PermanssonResearch.Composition.ProviderFixture.fixture_transport_check",
    "PermanssonResearch.Composition.ProviderFixture.fixture_provider_external",
    "PermanssonResearch.Composition.ProviderFixture.fixture_provider_receipts",
    "PermanssonResearch.Composition.ProviderFixture.fixture_provider_final",
    "PermanssonResearch.Composition.ProviderFixture.fixture_transport_margin",
    "PermanssonResearch.Composition.ProviderFixture.wrong_matrix_check",
    "PermanssonResearch.Composition.ProviderFixture.wrong_property_check",
    "PermanssonResearch.Composition.ProviderFixture.wrong_horizon_check",
    "PermanssonResearch.Composition.ProviderFixture.dropped_comparison_check",
    "PermanssonResearch.Composition.ProviderFixture.retention_without_certificate",
    "PermanssonResearch.Composition.ProviderFixture.false_transport_budget",
    "PermanssonResearch.Composition.ProviderFixture.wrong_target_rejected",
    "PermanssonResearch.Composition.pipeline_sound",
    "PermanssonResearch.ApplicationBridge.FiniteWorldInput.inducedAtom_eq_primitives",
    "PermanssonResearch.ApplicationBridge.MenuReceipt.checked_survival_table_canonical",
    "PermanssonResearch.ApplicationBridge.FiniteScoreReceipt.baseline_value",
    "PermanssonResearch.ApplicationBridge.FiniteScoreReceipt.checked_finite_constitutive_certificate",
    "PermanssonResearch.ApplicationBridge.CQ1TransportReceipt.checked_transported_certificate"
]
NEGATIVES = {
    "wrong_matrix": [
        "checkMatrixBinding baseInput (inducedMatrix treatedInput) = true",
        "rw [wrong_matrix_check]"
    ],
    "wrong_property": [
        "checkCQ1 (inducedMatrix baseInput) (inducedMatrix treatedInput) fixtureRegion fixtureRegion fixtureRegion {2} 1 0 1 0 1 = true",
        "rw [wrong_property_check]"
    ],
    "wrong_horizon": [
        "checkCQ1 (inducedMatrix baseInput) (inducedMatrix treatedInput) fixtureRegion fixtureRegion fixtureRegion fixtureRegion 0 0 1 0 1 = true",
        "rw [wrong_horizon_check]"
    ],
    "dropped_comparison": [
        "checkCQ1 (inducedMatrix baseInput) (inducedMatrix treatedInput) fixtureRegion fixtureRegion {0} fixtureRegion 1 0 1 0 1 = true",
        "rw [dropped_comparison_check]"
    ],
    "retention_as_certificate": [
        "checkCQ1 (inducedMatrix baseInput) (inducedMatrix baseInput) fixtureRegion fixtureRegion fixtureRegion fixtureRegion 1 0 1 0 1 = true",
        "rw [retention_without_certificate.2]"
    ],
    "false_transport": [
        "checkTransport (inducedMatrix baseInput) (inducedMatrix treatedInput) (inducedMatrix approxBaseInput) (inducedMatrix approxTreatedInput) 1 1 1 1 = true",
        "rw [false_transport_budget]"
    ],
    "wrong_target": [
        "sourcePairAdmissible .update baseInput treatedInput",
        "rw [eq_false wrong_target_rejected]"
    ]
}
GENERATED_DECLS = [
    "PermanssonResearch.Composition.ReifiedFiniteProvider.original_checked",
    "PermanssonResearch.Composition.ReifiedFiniteProvider.approximate_checked",
    "PermanssonResearch.Composition.ReifiedFiniteProvider.matrix_checked",
    "PermanssonResearch.Composition.ReifiedFiniteProvider.survival_checked",
    "PermanssonResearch.Composition.ReifiedFiniteProvider.cq1_checked",
    "PermanssonResearch.Composition.ReifiedFiniteProvider.transport_checked",
    "PermanssonResearch.Composition.ReifiedFiniteProvider.external_checked",
    "PermanssonResearch.Composition.ReifiedFiniteProvider.receipts_checked",
    "PermanssonResearch.Composition.ReifiedFiniteProvider.composed",
    "PermanssonResearch.Composition.ReifiedFiniteProvider.literal_margin"
]
GENERATED_NEGATIVE = "wrong_generated_matrix"
# Keep the original raw bytes outside the checkout. Publish recoverable,
# bounded frames on unexpected generated replay failures without changing
# the protected CI workflow or treating these observations as authentication.
FAILURE_CHUNK_BYTES = 3072
MAX_FAILURE_BYTES = 2 * 1024 * 1024


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def failure_frames(label, raw):
    """Losslessly frame the retained prefix, with explicit completeness."""
    published = min(len(raw), MAX_FAILURE_BYTES)
    sha = digest(raw)
    for offset in range(0, published, FAILURE_CHUNK_BYTES):
        chunk = raw[offset:min(published, offset + FAILURE_CHUNK_BYTES)]
        yield {"label": label, "offset": offset, "total_bytes": len(raw),
               "published_bytes": published, "complete": published == len(raw),
               "sha256": sha, "base64": base64.b64encode(chunk).decode("ascii")}


def compiler_summary(log):
    # The first located error, not just the downstream axiom output.
    match = re.search(r"(?m)^[^\n]+?:\d+:\d+: error:", log)
    start = match.start() if match else 0
    return (log[start:start + 6000] + "\n--- final compiler context ---\n"
            + log[-3000:])


def positive_probe():
    return ("import PermanssonResearch.Composition.FiniteProviderFixtures\n"
            + "".join(f"#check @{name}\n#print axioms {name}\n" for name in DECLS))


def negative_probe(positive, label):
    statement, rewrite = NEGATIVES[label]
    extra = ("\nopen PermanssonResearch.Composition\n"
             "open PermanssonResearch.ApplicationBridge.ControlTableReceipt\n"
             "open PermanssonResearch.ApplicationBridge.FiniteScoreReceipt\n"
             "open PermanssonResearch.ApplicationBridge.CQ1TransportReceipt\n"
             f"open {FIX}\n"
             f"namespace {FIX}.Negative\n"
             f"theorem reject_{label} : {statement} := by\n"
             + (f"  {rewrite}\n" if rewrite else "")
             + "  norm_num\n"
             f"end {FIX}.Negative\n")
    lines = extra.splitlines()
    start = next(i for i,l in enumerate(lines) if l.startswith("theorem reject_"))
    end = next(i for i,l in enumerate(lines) if l.startswith("  norm_num"))
    return positive + extra, (len(positive.splitlines())+1+start,
                             len(positive.splitlines())+1+end)


def generated_negative_probe(positive, module):
    # Preserve every checked positive declaration and append only the
    # intended false matrix binding.  After rewriting with the independently
    # kernel-checked equality, remove the now-unused local hypothesis so the
    # strict shared rejection parser sees a genuinely closed False goal.
    require(positive.endswith("\n"), "generated positive source lacks final newline")
    extra=("\nnamespace "+module+"\n"
           "open PermanssonResearch.Composition\n"
           "theorem reject_generated_matrix : checkMatrixBinding baseInput matrix1 = true := by\n"
           "  have hf : checkMatrixBinding baseInput matrix1 = false := by decide +kernel\n"
           "  rw [hf]\n"
           "  clear hf\n"
           "  norm_num\n"
           "end "+module+"\n")
    off=len(positive.splitlines())
    lines=extra.splitlines()
    start=off+1+next(i for i,l in enumerate(lines) if l.startswith("theorem reject_"))
    end=off+1+next(i for i,l in enumerate(lines) if l.startswith("  norm_num"))
    return positive+extra, (start,end)


def run_audit(root, output_dir, timeout=600):
    root, out = Path(root).resolve(), Path(output_dir).resolve()
    require(root != out and root not in out.parents, "output must be outside source")
    out.mkdir(parents=True, exist_ok=False)
    report = {"scope": "A01B_LITERAL_FINITE_PROVIDER_COMPOSITION", "status": "RUNNING",
              "independent_acceptance": False, "authenticated_ci_receipt": False,
              "executions": {}, "negative_controls": {}, "sources": {}}

    def save():
        (out/"receipt.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")

    def git(*args):
        return subprocess.check_output(["git","--no-replace-objects","-C",str(root),*args],
                                       timeout=60)

    def execute(label,args):
        try:
            run = subprocess.run(args,cwd=root,capture_output=True,timeout=timeout)
        except (OSError,subprocess.TimeoutExpired) as exc:
            # TimeoutExpired carries partial captured bytes; do not discard
            # the diagnostics that preceded the timeout.
            raw=((getattr(exc, "stdout", None) or b"") + b"\n"
                 + (getattr(exc, "stderr", None) or b"") + b"\n"
                 + str(exc).encode("utf-8"))
            (out/(label+".out")).write_bytes(raw)
            report["executions"][label]={"command":args,"returncode":None,
                                          "log_sha256":digest(raw),"status":"INVALID_ENVIRONMENT"}
            save()
            raise
        raw=run.stdout+b"\n"+run.stderr
        (out/(label+".out")).write_bytes(raw)
        report["executions"][label]={"command":args,"returncode":run.returncode,
                                      "log_sha256":digest(raw)}
        save()
        return run.returncode,raw.decode("utf-8",errors="replace")

    def retain_generated_failure(label, source_path):
        retained = {}
        for kind, path in (("source", source_path), ("compiler_log", out/(label+".out"))):
            if not path.is_file():
                retained[kind] = {"status": "UNAVAILABLE"}
                continue
            raw = path.read_bytes()
            published = min(len(raw), MAX_FAILURE_BYTES)
            retained[kind] = {"sha256": digest(raw), "bytes": len(raw),
                              "published_bytes": published,
                              "published_complete": published == len(raw),
                              "retained_locally": True}
            for frame in failure_frames(label + ":" + kind, raw):
                print("A01B_FAILURE_BYTES " + json.dumps(frame, sort_keys=True), flush=True)
        report.setdefault("generated_failure_evidence", {})[label] = retained
        save()

    try:
        require(not git("status","--porcelain=v1","--untracked-files=all").strip(),
                "dirty source checkout")
        report["head"]=git("rev-parse","HEAD").decode().strip()
        report["tree"]=git("rev-parse","HEAD^{tree}").decode().strip()
        report["ci_context_unverified"]={k:os.environ.get(k) for k in
            ("GITHUB_SHA","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_JOB")}
        manifest=json.loads((root/MANIFEST).read_bytes())
        require(manifest["baseline"]==BASE and manifest["declarations"]==list(DECLS)
                and manifest["negative_controls"]==list(NEGATIVES)
                and manifest["generated_declarations"]==list(GENERATED_DECLS)
                and manifest["generated_negative_controls"]==[GENERATED_NEGATIVE], "manifest contract changed")
        require(set(manifest["modules"])==set(MODULES), "module inventory mismatch")
        expected=dict(manifest["protected_provider_blobs"])
        expected.update(manifest["modules"])
        expected.update(manifest["fixture_and_test_blobs"])
        expected["verification/research/test_composition_providers_lean.py"]=manifest["compiler_driver_blob"]
        expected = current_source_pins(git, MANIFEST, expected, report)
        paths=list(expected)+[MANIFEST,"PermanssonResearch.lean"]
        for path in paths:
            raw=(root/path).read_bytes()
            require(raw==git("show","HEAD:"+path),"non-Git bytes: "+path)
            blob=git("rev-parse","HEAD:"+path).decode().strip()
            require(path not in expected or blob==expected[path],"source blob mismatch: "+path)
            report["sources"][path]={"git_blob":blob,"sha256":digest(raw)}
        require((root/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.34.0",
                "wrong Lean pin")
        lock=json.loads((root/"lake-manifest.json").read_bytes())
        require(any(p.get("name")=="mathlib" and p.get("rev")=="5ed2965256430c3649e86755f9576b54eca72435"
                    for p in lock["packages"]),"wrong mathlib pin")
        git("merge-base","--is-ancestor",BASE,"HEAD")
        require(git("rev-parse",BASE+":PermanssonResearch.lean").decode().strip()==BASE_ROOT,
                "wrong historical root")
        def research_paths(rev):
            raw=git("ls-tree","-r","-z","--name-only",rev,"--","PermanssonResearch/")
            return {p.decode("utf-8","strict") for p in raw.split(b"\0") if p.endswith(b".lean")}
        before,after=research_paths(BASE),research_paths("HEAD")
        require(before <= after and set(MODULES) <= after-before,"research source inventory")
        additions={("import "+p.removesuffix(".lean").replace("/",".")+"\n").encode()
                   for p in after-before}
        current=(root/"PermanssonResearch.lean").read_bytes()
        require(check_exact_additive_root(current,git("show",BASE+":PermanssonResearch.lean"),additions)
                == len(additions),"root is not exactly additive")
        require(check_research_root(current.decode("utf-8"),
                {p.removesuffix(".lean").replace("/",".") for p in after})==len(after),
                "research import coverage")
        cmd=["lake","env","lean"]
        code,log=execute("compiler_version",cmd+["--version"])
        require(code==0 and "version 4.34.0," in log,"wrong measured compiler")
        for module in MODULES:
            code,log=execute(Path(module).stem,cmd+[str(root/module)])
            require(code==0 and not INVALID.search(log),"module failed: "+module+"\n"+log[-3000:])
        positive=positive_probe()
        pos=out/"FiniteProviderPositive.lean"
        pos.write_bytes(positive.encode("utf-8"))
        report["positive_probe_sha256"]=digest(pos.read_bytes())
        code,log=execute("positive",cmd+[str(pos)])
        require(code==0 and not INVALID.search(log),"positive audit failed: "+log[-3000:])
        report["axioms"]=check_axioms(log,DECLS)
        report["positive_type_and_axiom_output"]=log
        for label in NEGATIVES:
            candidate,span=negative_probe(positive,label)
            require(candidate.startswith(positive),"positive source changed")
            neg=out/(label+".lean")
            neg.write_bytes(candidate.encode("utf-8"))
            code,log=execute(label,cmd+[str(neg)])
            accepted=semantic_rejection(code,log,span,neg)
            report["negative_controls"][label]={"span":span,"probe_sha256":digest(neg.read_bytes()),
                "status":"EXPECTED_MATHEMATICAL_REJECTION" if accepted else "INVALID_REJECTION",
                "diagnostic":log[-1800:]}
            require(accepted,"not the designated semantic rejection: "+label+"\n"+log[-1800:])

        # The generated source is reconstructed from actual independently checked
        # wire receipts in the same genuine checkout, not a supplied log.
        app=root/"apps/permansson/application-successor/src"
        for path in (root,app):
            if str(path) not in sys.path:
                sys.path.insert(0,str(path))
        from permansson_app.identity import canonical_bytes
        from verification.research.composition.provider_executor import execute_providers
        from verification.research.composition.provider_emit import emit_provider_source, MODULE
        fixture=json.loads((root/"verification/research/composition/provider_fixtures.json").read_bytes())
        raw=canonical_bytes(fixture["reified_four_state"])
        wire,checked=execute_providers(raw)
        source,meta=emit_provider_source(raw,wire)
        require(checked["status"]=="VERIFIED_EXACT_RATIONAL_CANDIDATE"
                and meta["lean_status"]=="NOT_EXECUTED"
                and meta["theorem_qualified_names"]==list(GENERATED_DECLS)
                and meta["request_bytes_sha256"]==digest(raw)
                and meta["receipt_bytes_sha256"]==digest(wire)
                and meta["source_sha256"]==digest(source.encode("utf-8")),
                "generated source/receipt binding")
        generated=out/"ReifiedFiniteProvider.lean"
        generated.write_bytes(source.encode("utf-8"))
        (out/"generated_request.json").write_bytes(raw)
        (out/"generated_candidate_receipt.json").write_bytes(wire)
        (out/"generated_source_metadata.json").write_bytes(canonical_bytes(meta))
        report["generated_source_metadata"]=meta
        save()
        try:
            code,log=execute("generated_positive",cmd+[str(generated)])
            require(code==0 and not INVALID.search(log),
                    "literal provider replay failed: "+compiler_summary(log))
            report["generated_axioms"]=check_axioms(log,GENERATED_DECLS)
            report["generated_type_and_axiom_output"]=log
        except Exception:
            retain_generated_failure("generated_positive", generated)
            raise
        # Keep every positive declaration; add precisely one false theorem
        # comparing the actual base source with a different validated matrix.
        negative_source,(start,end)=generated_negative_probe(source,MODULE)
        require(negative_source.startswith(source),"generated positive source changed")
        negative=out/"WrongGeneratedMatrix.lean"
        negative.write_bytes(negative_source.encode("utf-8"))
        try:
            code,log=execute(GENERATED_NEGATIVE,cmd+[str(negative)])
            accepted=semantic_rejection(code,log,(start,end),negative)
            report["generated_negative_controls"]={GENERATED_NEGATIVE:{
                "span":[start,end],"probe_sha256":digest(negative.read_bytes()),
                "status":"EXPECTED_MATHEMATICAL_REJECTION" if accepted else "INVALID_REJECTION",
                "diagnostic":log[-1800:]}}
            require(accepted,"not the designated generated-source rejection: "+compiler_summary(log))
        except Exception:
            retain_generated_failure(GENERATED_NEGATIVE, negative)
            raise
        require(git("rev-parse","HEAD").decode().strip()==report["head"],"head moved")
        require(all(digest((root/p).read_bytes())==v["sha256"]
                    for p,v in report["sources"].items()),"source bytes changed")
        require(not git("status","--porcelain=v1","--untracked-files=all").strip(),
                "checkout changed")
        report["status"]="PASS_CANDIDATE_EXECUTION"
        return report
    except Exception as exc:
        report.update(status="FAIL",error=str(exc))
        raise
    finally:
        save()
        print("A01B_PROVIDER_COMPOSITION_CANDIDATE "+json.dumps(report,sort_keys=True),flush=True)


class FiniteProviderLean(unittest.TestCase):
    def test_negative_layout(self):
        self.assertEqual(len(DECLS),len(set(DECLS)))
        self.assertEqual(len(DECLS),40)
        self.assertEqual(len(NEGATIVES),7)
        for label in NEGATIVES:
            positive=positive_probe()
            neg,(lo,hi)=negative_probe(positive,label)
            self.assertTrue(neg.startswith(positive))
            self.assertTrue(neg.splitlines()[lo-1].startswith("theorem reject_"))
            self.assertEqual(neg.splitlines()[hi-1],"  norm_num")
        # Synthetic diagnostic/parser checks: these exercise the exact shared
        # parser contract, not a fabricated compiler pass.
        module = "PermanssonResearch.Composition.ReifiedFiniteProvider"
        positive = "import PermanssonResearch.Composition.FiniteProviderPipeline\n\n"
        neg,(lo,hi) = generated_negative_probe(positive,module)
        self.assertTrue(neg.startswith(positive))
        probe = neg.splitlines()
        self.assertEqual(probe[lo-1],
            "theorem reject_generated_matrix : checkMatrixBinding baseInput matrix1 = true := by")
        self.assertEqual(probe[lo:hi],[
            "  have hf : checkMatrixBinding baseInput matrix1 = false := by decide +kernel",
            "  rw [hf]", "  clear hf", "  norm_num"])
        path = Path("WrongGeneratedMatrix.lean")
        header = f"{path}:{lo}:81: error: unsolved goals\n"
        tail = "\nwarning: manifest out of date\n"
        closed = header + "⊢ False\n" + tail
        with_context = header + "hf : checkMatrixBinding baseInput matrix1 = false\n⊢ False\n" + tail
        self.assertTrue(semantic_rejection(1,closed,(lo,hi),path))
        self.assertFalse(semantic_rejection(1,with_context,(lo,hi),path))
        self.assertFalse(semantic_rejection(0,closed,(lo,hi),path))
        self.assertFalse(semantic_rejection(1,closed,(hi+1,hi+2),path))
        self.assertFalse(semantic_rejection(1,closed,(lo,hi),Path("Foreign.lean")))
        self.assertFalse(semantic_rejection(1,closed+closed,(lo,hi),path))
        sample = b"primary compiler error\n" + b"x" * 8192 + b"\x00\xff"
        frames = list(failure_frames("test", sample))
        self.assertEqual(b"".join(base64.b64decode(f["base64"], validate=True)
                                  for f in frames), sample)
        self.assertEqual([f["offset"] for f in frames],
                         list(range(0, len(sample), FAILURE_CHUNK_BYTES)))
        self.assertTrue(all(f["complete"] and f["sha256"] == digest(sample)
                            and f["total_bytes"] == len(sample) for f in frames))
        oversized = b"x" * (MAX_FAILURE_BYTES + 1)
        clipped = list(failure_frames("oversized", oversized))
        self.assertTrue(all(not f["complete"] and f["published_bytes"] == MAX_FAILURE_BYTES
                            for f in clipped))
        self.assertEqual(sum(len(base64.b64decode(f["base64"])) for f in clipped),
                         MAX_FAILURE_BYTES)
        diagnostic = "prefix\nfixture.lean:17:4: error: primary diagnostic\n" + "x" * 12000
        self.assertIn("fixture.lean:17:4: error: primary diagnostic", compiler_summary(diagnostic))
        self.assertNotIn("primary diagnostic", diagnostic[-3000:])

    def test_live_provider_composition(self):
        timeout=int(os.environ.get("PERMANSSON_A01B_CHECK_TIMEOUT","600"))
        parent=Path(tempfile.mkdtemp(prefix="permansson-a01b-",dir=os.environ.get("RUNNER_TEMP")))
        report=run_audit(ROOT,parent/"candidate",timeout)
        self.assertEqual(report["status"],"PASS_CANDIDATE_EXECUTION")
        self.assertEqual(set(report["axioms"]),set(DECLS))
        self.assertEqual(set(report["negative_controls"]),set(NEGATIVES))
        self.assertEqual(set(report["generated_axioms"]),set(GENERATED_DECLS))
        self.assertEqual(set(report["generated_negative_controls"]),{GENERATED_NEGATIVE})


if __name__=="__main__":
    unittest.main()
