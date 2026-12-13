"""Deterministic synthetic replay and temporary Ed25519 keys only. No network."""
from __future__ import annotations

from copy import deepcopy
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import zipfile

from verification.research import historical_case_review_intake_v2 as intake
from verification.research.historical_case_review_intake_v2 import export, h, q

sys.path.insert(0, str(q.ROOT / "apps/permansson/application-successor/src"))
from permansson_app.identity import canonical_bytes

CASE = "original_45/D-08"
ROLE = "mathematical"
WHO = "reviewer"
SLOT = WHO + "|" + CASE + "|" + ROLE


def raw(obj):
    return q.canonical(obj) + b"\n"


def config():
    return {"format": "Permansson.HistoricalReviewSelection.v2", "repository": intake.REPOSITORY,
            "pull_request": 72, "source_commit": "c" * 40, "source_tree": "d" * 40,
            "head_sha": "a" * 40, "source_author_ids": ["author"],
            "pr_run": {"run_id": 11, "run_attempt": 1, "check_run_id": 13},
            "push_run": {"run_id": 21, "run_attempt": 2, "check_run_id": 23},
            "assignments": {CASE: {ROLE: [WHO]}},
            "qualification_sha256": "1" * 64, "historical_sha256": "2" * 64}


class FixtureAPI:
    """The two events have different run, check, job and source identities."""

    def __init__(self, s):
        self.records = {"/pulls/72": {"number": 72, "merged": True, "user": {"login": "author"},
                                    "base": {"ref": "main", "repo": {"full_name": intake.REPOSITORY}},
                                    "head": {"sha": s["head_sha"]}, "merge_commit_sha": s["source_commit"]}}
        self.blobs = {}
        for event, run, sha, checked in (("pull_request", s["pr_run"], s["head_sha"], "e" * 40),
                                        ("push", s["push_run"], s["source_commit"], s["source_commit"])):
            rid, n, chk = run["run_id"], run["run_attempt"], run["check_run_id"]
            repo = {"full_name": intake.REPOSITORY}
            ok = {"head_sha": sha, "status": "completed", "conclusion": "success"}
            path = f"/actions/runs/{rid}"
            self.records[path] = {**ok, "event": event, "id": rid, "run_attempt": n, "repository": repo,
                                  "head_branch": "main" if event == "push" else "feature", "path": intake.WORKFLOW}
            self.records[path + f"/attempts/{n}/jobs?per_page=100"] = {"total_count": 1, "jobs": [{
                **ok, "id": rid + 100, "run_id": rid, "run_attempt": n, "name": "research",
                "started_at": "2026-01-01T10:00:00Z", "completed_at": "2026-01-01T11:00:00Z",
                "check_run_url": intake.CHECK_URL + str(chk)}]}
            self.records[f"/commits/{sha}/check-runs?check_name=research&filter=latest&per_page=100"] = {
                "total_count": 1, "check_runs": [{**ok, "id": chk, "name": "research", "app": {"slug": "github-actions"}}]}
            ctx = {"format": "Permansson.Hardening.CIContext.v1", "event": event, "repository": intake.REPOSITORY,
                   "run_id": rid, "run_attempt": n, "checked_sha": checked, "checked_tree": s["source_tree"],
                   "event_sha256": "0" * 64, "pr_number": 72 if event == "pull_request" else None,
                   "head_sha": s["head_sha"] if event == "pull_request" else None, "base_sha": "b" * 40}
            buf = io.BytesIO()
            with zipfile.ZipFile(buf, "w") as z:
                z.writestr(zipfile.ZipInfo("required-source.json"), raw(ctx))
            blob = buf.getvalue()
            self.blobs[f"/actions/artifacts/{rid + 300}/zip"] = blob
            self.records[path + "/artifacts?per_page=100"] = {"total_count": 1, "artifacts": [{
                "id": rid + 300, "name": "legacy-research-source-context", "expired": False,
                "workflow_run": {"id": rid, "head_sha": sha}, "size_in_bytes": len(blob),
                "digest": "sha256:" + h.digest(blob), "created_at": "2026-01-01T10:59:00Z"}]}
            self.records["/git/commits/" + checked] = {
                "sha": checked, "tree": {"sha": s["source_tree"]}, "parents": [{"sha": "b" * 40}, {"sha": s["head_sha"]}]}

    def json(self, path):
        return self.records[path]

    def bytes(self, path):
        return self.blobs[path]


class HistoricalReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.dossier = h.build_dossier()
        cls.case = next(c for c in cls.dossier["cases"] if c["case_key"] == CASE)
        folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(folder.cleanup)
        cls.home = Path(folder.name)
        cls.private = cls.home / "demo.pem"
        cls.openssl("genpkey", "-algorithm", "ED25519", "-out", str(cls.private))
        cls.public = cls.openssl("pkey", "-in", str(cls.private), "-pubout", "-outform", "DER")[-32:].hex()

    @staticmethod
    def openssl(*args):
        return subprocess.run(["/usr/bin/openssl", *args], env={"OPENSSL_CONF": "/dev/null"},
                              capture_output=True, check=True, timeout=5).stdout

    def setUp(self):
        self.s = config()
        self.api = FixtureAPI(self.s)
        self.context = intake.provenance(self.api, self.s)
        self.fixture = {"hashes": {"run/qualification.json": self.s["qualification_sha256"]},
                        "compiler_sha256": "5" * 64,
                        "displays": {(r["source"], r["declaration"]): {"display": r["declaration"] + " : True"}
                                     for r in self.case["historical_required_declarations"]},
                        "outcomes": {r["test_id"].removeprefix("verification.research."): "PASS"
                                     for r in self.case["control_candidates"]}}
        self.packet = self.make_packet()
        self.policy = {"format": "Permansson.HistoricalReviewPolicy.v2", "status": "OWNER_CONFIGURED",
                       "audience": "synthetic", "issued_at": 900, "expires_at": 1100,
                       "max_review_age_seconds": 3600, "revoked_review_ids": [], "latest_review_ids": {SLOT: "id-1"},
                       "keys": {"demo": {"reviewer_id": WHO, "public_key": self.public, "repository": intake.REPOSITORY,
                                         "roles": [ROLE], "case_keys": [CASE], "valid_from": 800, "valid_until": 2000,
                                         "revoked": False, "independence_reviewed": True}}}

    def make_packet(self):
        return intake.packet(self.s, h.digest(raw(self.s)), self.context, self.fixture, self.case)

    def sign(self, decision="APPROVED", **changes):
        statement = {"format": "Permansson.HistoricalReviewDecision.v2", "algorithm": "Ed25519",
                     "purpose": "historical_case_review", "audience": "synthetic", "key_id": "demo",
                     "reviewer_id": WHO, "review_id": "id-1", "role": ROLE, "decision": decision,
                     "issued_at": 950, "expires_at": 1050, "scope": self.packet["scope"], **changes}
        path = self.home / "signing-input"
        path.write_bytes(canonical_bytes(statement))
        sig = self.openssl("pkeyutl", "-sign", "-inkey", str(self.private), "-rawin", "-in", str(path))
        return raw({"statement": statement, "signature": sig.hex()})

    def assess(self, *envelopes, now=1000):
        return intake.assess({CASE: self.packet}, self.s, envelopes, policy_raw=raw(self.policy),
                             policy_pin=h.digest(raw(self.policy)), now=now)

    def test_selection_rejects_omitted_roles_and_self_review(self):
        data = raw(self.s)
        self.assertEqual(intake.selection(data, h.digest(data)), self.s)
        with self.assertRaises(ValueError):
            intake.selection(data, "f" * 64)
        for bad in ({}, {CASE: {}}, {CASE: {ROLE: []}}, {CASE: {ROLE: ["author"]}},
                    {CASE: {ROLE: [WHO, WHO]}}, {"later_11/D-08": {ROLE: [WHO]}}):
            changed = raw(dict(self.s, assignments=bad))
            with self.assertRaises(ValueError):
                intake.selection(changed, h.digest(changed))

    def test_wrong_run_attempt_check_context_or_parent_blocks(self):
        for mode in ("attempt", "check", "artifact", "parent", "head", "conclusion"):
            api = FixtureAPI(self.s)
            if mode == "attempt":
                api.records["/actions/runs/21"]["run_attempt"] += 1
            if mode == "check":
                api.records["/actions/runs/21/attempts/2/jobs?per_page=100"]["jobs"][0]["check_run_url"] += "1"
            if mode == "artifact":
                api.blobs["/actions/artifacts/321/zip"] = api.blobs["/actions/artifacts/311/zip"]
            if mode == "parent":
                api.records["/git/commits/" + self.s["source_commit"]]["parents"].reverse()
            if mode == "head":
                api.records["/pulls/72"]["head"]["sha"] = "f" * 40
            if mode == "conclusion":
                api.records["/actions/runs/11"]["conclusion"] = "cancelled"
            with self.subTest(mode=mode), self.assertRaises(ValueError):
                intake.provenance(api, self.s)

    def test_exact_reproduction_and_authority_ceiling(self):
        self.assertEqual(raw(self.packet), raw(self.make_packet()))
        self.assertEqual(self.packet["scope"]["run_id"], 21)
        result = self.assess(self.sign())
        self.assertTrue(result["all_assigned_roles_approved"])
        self.assertEqual(result["cases"][CASE]["status"], "OWNER_DECISION_REQUIRED")
        for row in (result, result["cases"][CASE], self.packet):
            for key in intake.DENIALS:
                self.assertIs(row[key], False)
        self.assertFalse(self.case["independent_case_accepted"])

    def test_one_subject_cannot_substitute_for_another(self):
        signed = self.sign()
        self.fixture["hashes"]["run/qualification.json"] = "7" * 64
        self.packet = self.make_packet()
        self.assertFalse(self.assess(signed)["all_assigned_roles_approved"])
        self.packet["subject"]["case"] = dict(self.case, historical_objections=[])
        self.packet["subject"]["case"]["frozen_limitation"] = "altered"
        with self.assertRaises(ValueError):
            self.assess(signed)

    def test_incomplete_multi_role_duplicate_and_withdrawn_votes(self):
        self.assertFalse(self.assess()["all_assigned_roles_approved"])
        self.assertFalse(self.assess(self.sign(), self.sign())["all_assigned_roles_approved"])
        for disposition in ("WITHDRAWN", "CHANGES_REQUESTED"):
            decision = self.assess(self.sign(disposition))["cases"][CASE]
            self.assertEqual(decision["dispositions"], [disposition])
            self.assertFalse(decision["all_assigned_roles_approved"])
        self.s["assignments"][CASE]["engineering"] = [WHO]
        self.packet = self.make_packet()
        self.policy["keys"]["demo"]["roles"].append("engineering")
        self.policy["latest_review_ids"][WHO + "|" + CASE + "|engineering"] = "id-2"
        math = self.sign()
        eng = self.sign(role="engineering", review_id="id-2")
        self.assertFalse(self.assess(math)["all_assigned_roles_approved"])
        self.assertTrue(self.assess(math, eng)["all_assigned_roles_approved"])
        veto = self.sign("CHANGES_REQUESTED", role="engineering", review_id="id-2")
        self.assertFalse(self.assess(math, veto)["all_assigned_roles_approved"])
        conflict = self.assess(math, eng, veto)
        self.assertFalse(conflict["all_assigned_roles_approved"])
        self.assertEqual(conflict["invalid_submissions"][0]["reason"], "conflicting decisions")

    def test_superseded_revoked_stale_and_self_authored_are_blocked(self):
        signed = self.sign()
        self.assertFalse(self.assess(signed, now=1050)["all_assigned_roles_approved"])
        for field, value in (("latest_review_ids", {SLOT: "id-2"}), ("revoked_review_ids", ["id-1"]),
                             ("latest_review_ids", {SLOT: "id-1", "other|" + CASE + "|" + ROLE: "id-3"})):
            policy = deepcopy(self.policy)
            self.policy[field] = value
            self.assertFalse(self.assess(signed)["all_assigned_roles_approved"])
            self.policy = policy
        self.s["source_author_ids"].append(WHO)
        self.assertFalse(self.assess(signed)["all_assigned_roles_approved"])

    def test_wrong_case_pr_source_check_role_and_artifact_never_count(self):
        scope = self.packet["scope"]
        for field, bad in (("case_key", "later_11/D8"), ("pull_request", 71), ("run_attempt", True),
                           ("check_run_id", 13), ("run_id", 11), ("source_commit", "0" * 40),
                           ("source_tree", "1" * 40), ("evidence_subject_sha256", "c" * 64)):
            result = self.assess(self.sign(scope={**scope, field: bad}))
            self.assertTrue(result["invalid_submissions"])
            self.assertFalse(result["all_assigned_roles_approved"])
        self.assertFalse(self.assess(self.sign(role="engineering"))["all_assigned_roles_approved"])
        signed = self.sign()
        self.s["source_commit"] = "f" * 40
        with self.assertRaisesRegex(ValueError, "packet subject differs"):
            self.assess(signed)

    def test_full_detached_inputs_bind_all_56_cases_and_reject_changed_log(self):
        # Fabricated display strings exercise the parser only. There is no live
        # exporter, receiver configuration or independent approval in this test.
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            def emit(name, body):
                path = folder / name
                path.parent.mkdir(exist_ok=True)
                data = body if isinstance(body, bytes) else raw(body)
                path.write_bytes(data)
                return h.digest(data)
            targets = export._targets(self.dossier)
            owners = {m: value for (m, _), value in targets.items()}
            closure = {owner: {"root": "fresh", "files": {".olean": "a" * 64}} for owner in owners}
            def theorem(module, name):
                return {"module": module, "theorem": name, "universes": "[]", "type": "True", "axioms": []}
            rows = [theorem(m, n) for m, n in targets if n not in intake.DISPLAY_ONLY]
            rows.extend(theorem(m, m + ".fixture") for m in sorted(owners))
            compiled = {"records": rows, "fingerprints": q.observed_kernel(sorted(owners), rows),
                        "closure": closure, "fresh_source_compilations": {
                owner: {"source_sha256": pin, "object_sha256": "a" * 64} for owner, pin in owners.items()}}
            names = sorted((r["source"], r["declaration"]) for row in self.dossier["cases"]
                           for r in row["historical_required_declarations"])
            display = "".join(f"PERMANSSON_TYPE_BEGIN {n}\n{n} : True\n'{n}' does not depend on any axioms\n"
                              f"PERMANSSON_TYPE_END {n}\n" for _, n in sorted(set(names)))
            log = (display + export.IMPORT_PREFIX + json.dumps(sorted(owners)) + "\n").encode()
            parsed, _ = export.parse_observation(log, self.dossier)
            source = {"commit": self.s["source_commit"], "tree": self.s["source_tree"]}
            compiler = h.read_json((q.ROOT / "research/post_v201/compatibility/toolchain_matrix.v1.json").read_bytes())
            hist = {"format": "Permansson.HistoricalCaseExecution.v2", "source": source,
                    "status": "LOCAL_KERNEL_EXPORT_OBSERVED_REVIEW_REQUIRED", "case_count": 56,
                    "local_kernel_execution_observed": True, "required_declarations": 259,
                    "compiler_sha256": compiler["profiles"]["opica"]["linux_x86_64_binaries"]["bin/lean"],
                    "dossier_sha256": h.object_digest(self.dossier), "owning_modules": sorted(owners),
                    "probe_sha256": emit("hist/HistoricalTypes.lean", export.probe(self.dossier).encode()),
                    "fresh_compilation": compiled, "observations": [],
                    "compiled_closure_sha256": emit("hist/compiled_closure.json", closure),
                    "declarations_sha256": emit("hist/declarations.json", parsed)}
            for phase in ("discovery", "observed"):
                sha = emit("hist/" + phase + ".log", log)
                hist["observations"].append({"phase": phase, "command": {"exit_code": 0, "log_sha256": sha},
                                             "log_sha256": sha, "compiled_closure_sha256": intake.digest_json(closure)})
            self.s["historical_sha256"] = emit("hist/report.json", hist)
            scope_path = q.AREA / "qualification_scope.v2.json"
            policy = h.read_json(scope_path.read_bytes())
            modules = policy["new_theorem_modules"]
            kernel = [theorem(m, m + ".synthetic") for m in modules]
            objects = {m: {"root": "fresh", "files": {".olean": "f" * 64}} for m in modules}
            frozen = {"format": q.FORMAT, "status": "FROZEN_BEFORE_EXECUTION", "source": source,
                      "authority": q.AUTHORITY, "scope_sha256": q.digest(scope_path),
                      "test_methods": policy["test_methods"], "lean_targets": list(q.TARGETS),
                      "external_gates": list(q.EXTERNAL_GATES), "new_theorem_modules": modules,
                      "kernel_fingerprints": q.observed_kernel(modules, kernel), "import_trust_level": 1,
                      "compiled_closure": objects, "compiled_closure_sha256": intake.digest_json(objects)}
            freeze = emit("freeze/freeze.json", frozen)
            results = {name: {"status": "PASS", "exit_code": 0, "wall_seconds": 0.1,
                              "log_sha256": emit(f"run/{name}.log", b"Synthetic\n")}
                       for name in (*q.TARGETS, *q.AREAS)}
            results["kernel_types"] = {
                "status": "PASS", "declarations": len(kernel), "import_trust_level": 1,
                "compiled_closure_sha256": frozen["compiled_closure_sha256"],
                "fingerprints": frozen["kernel_fingerprints"],
                "records_sha256": emit("run/kernel_records.json", kernel),
                "fresh_source_compilations": {
                    m: {"exit_code": 0, "object_sha256": "f" * 64,
                        "source_sha256": q.digest(q.ROOT / (m.replace(".", "/") + ".lean"))}
                    for m in modules}}
            records = {}
            for area, ids in policy["test_methods"].items():
                records[area] = {"format": "Permansson.UnifiedTestMethods.v2", "discovered": ids,
                                 "outcomes": dict.fromkeys(ids, "PASS"), "errors": []}
                results[area].update(method_count=len(ids),
                                     record_sha256=emit(f"run/{area}.execution.json", records[area]))
            control = intake.control_execution(source, policy, records)
            control.update(freeze_sha256=freeze,
                           execution_sha256={a: results[a]["record_sha256"] for a in q.AREAS})
            run = {"format": q.REPORT, "phase": "all", "source": source, "authority": q.AUTHORITY,
                   "local_complete": True, "release_complete": False, "observations": results,
                   "freeze_sha256": freeze, "control_execution_sha256": emit("run/control_execution.v2.json", control),
                   "external_gates": {g: {"status": "REQUIRES_SEPARATE_SOURCE_BOUND_EXECUTION"}
                                      for g in q.EXTERNAL_GATES}}
            self.s["qualification_sha256"] = emit("run/qualification.json", run)
            observed = intake.evidence(folder, self.s, self.dossier)
            self.s["assignments"] = {key: {ROLE: [WHO]} for key in h.CASE_KEYS}
            pin = h.digest(raw(self.s))
            subjects = {intake.packet(self.s, pin, self.context, observed, row)["scope"]["evidence_subject_sha256"]
                        for row in self.dossier["cases"]}
            self.assertEqual(len(subjects), 56)
            def reject(changed_run=run, changed_hist=hist):
                selection = dict(self.s, qualification_sha256=emit("run/qualification.json", changed_run),
                                 historical_sha256=emit("hist/report.json", changed_hist))
                with self.assertRaises(ValueError):
                    intake.evidence(folder, selection, self.dossier)

            for area in (*q.TARGETS, *q.AREAS, "kernel_types"):
                reject(dict(run, observations={**results, area: {"status": "PASS"}}))
            for key in ("freeze_sha256", "control_execution_sha256"):
                reject({k: v for k, v in run.items() if k != key})
            reject(dict(run, freeze_sha256="0" * 64))
            for changed in (dict(control, rows=control["rows"][:-1]), dict(control, freeze_sha256="0" * 64),
                            dict(control, execution_sha256={})):
                reject(dict(run, control_execution_sha256=emit("run/control_execution.v2.json", changed)))
            emit("run/control_execution.v2.json", control)
            for area in q.AREAS:
                emit(f"run/{area}.execution.json", dict(records[area], outcomes={}))
                reject()
                emit(f"run/{area}.execution.json", records[area])
            for incomplete in ([], rows[1:]):
                # Even freshly recomputed per-module fingerprints cannot hide a missing theorem.
                changed = dict(compiled, records=incomplete,
                               fingerprints=q.observed_kernel(sorted(owners), incomplete) if incomplete else {})
                reject(changed_hist=dict(hist, fresh_compilation=changed))
            emit("hist/report.json", hist)
            emit("hist/discovery.log", log + b"x")
            with self.assertRaisesRegex(ValueError, "bytes differ"):
                intake.evidence(folder, self.s, self.dossier)


if __name__ == "__main__":
    unittest.main()
