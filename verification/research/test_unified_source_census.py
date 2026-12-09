"""Pure recovery controls plus a canonical Git reader fixture.

The pure controls can run on a source-only copy; the GitRepo fixture uses the
repository's existing integrity module. Full anchor audit is a separate CLI.
"""
import copy
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest

import unified_source_census as u


A, B = "a" * 40, "b" * 40


def row(oid=A):
    return ("100644", "blob", oid)


def observations():
    return [dict(name=name, id=rid, head_sha=u.BASE, event="push", head_branch="main",
                 status="completed", conclusion="success", run_attempt=1)
            for name, rid in u.RUNS.items()]


def plan_fixture():
    packages = []
    for i in range(31):
        name = f"I{i:02}"
        packages.append(dict(id=name, master_workorders=[name], depends_on=[] if i == 0 else ["I00"],
                             optional_research=i >= 28, existing_provider_routes=[],
                             proposed_paths=[f"research/{name}/f{j}" for j in range(6 if i < 4 else 5)],
                             mandatory_discriminators=[dict(id=f"{name}.D{j:02}") for j in range(1, 7)]))
    # Synthetic inventory with exact required cardinalities; not the historical plan.
    plan = dict(baseline=dict(commit=u.BASE, tree=u.TREE), work_packages=packages,
                xcomp_original_work_orders=[dict(id=f"XCOMP-{i:02}", successor_candidate_work_packages=["I00"]) for i in range(1, 14)],
                n00_n17_original_work_orders=[dict(id=f"N{i:02}", successor_candidate_work_packages=["I00"]) for i in range(18)],
                xcomp_original_qualification_slices=[dict(id=f"XC-T{i:02}", successor_packages=["I00"]) for i in range(1, 11)])
    crosswalk = dict(packages=[u.plan_projection(p) for p in packages],
                     inherited_xcomp=[dict(id=p["id"], packages=p["successor_candidate_work_packages"]) for p in plan["xcomp_original_work_orders"]],
                     inherited_N=[dict(id=p["id"], packages=p["successor_candidate_work_packages"]) for p in plan["n00_n17_original_work_orders"]],
                     inherited_slices=[dict(id=p["id"], packages=p["successor_packages"]) for p in plan["xcomp_original_qualification_slices"]])
    ledger = dict(baseline=u.BASE, previous_reports_not_execution_evidence=True, old_workspace="SOURCE_NOT_RECOVERED",
                  independent_acceptance=False, production_activation=False, publication_authorized=False,
                  packages=[dict(id=p["id"], depends_on=p["depends_on"], optional_research=p["optional_research"],
                                 controls=[dict(id=d["id"], status="NOT_EXECUTED") for d in p["mandatory_discriminators"]]) for p in packages])
    return plan, crosswalk, ledger


class ContractTests(unittest.TestCase):
    def test_exact_identity(self):
        c = SimpleNamespace(oid=u.BASE, tree=u.TREE, parents=u.PARENTS)
        u.verify_identity(c, u.BASE, u.TREE, u.PARENTS)

    def test_stale_tree_or_head(self):
        c = SimpleNamespace(oid=u.BASE, tree=u.TREE, parents=u.PARENTS)
        for head, tree in ((A, u.TREE), (u.BASE, A), (u.BASE[:8], u.TREE)):
            with self.subTest(head=head, tree=tree), self.assertRaises(ValueError):
                u.verify_identity(c, head, tree)

    def test_ordered_parents(self):
        c = SimpleNamespace(oid=u.BASE, tree=u.TREE, parents=u.PARENTS[::-1])
        with self.assertRaisesRegex(ValueError, "parents"):
            u.verify_identity(c, u.BASE, u.TREE, u.PARENTS)

    def test_inventory_duplicate_and_unsafe(self):
        valid = ["research/a", "100644", "blob", A]
        self.assertEqual(u.inventory([valid]), {"research/a": row()})
        for bad in ([valid, valid], [["research/../x", *valid[1:]]],
                    [["research/.git/x", *valid[1:]]], [["research/\nx", *valid[1:]]],
                    [["research/x", "120000", "blob", A]], [["research/x", "100644", "blob", A[:7]]]):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                u.inventory(bad)

    def test_additive_delta(self):
        before = {"PermanssonLean/F.lean": row(), "PermanssonResearch.lean": row()}
        after = dict(before, **{"PermanssonResearch.lean": row(B), "PermanssonResearch/F.lean": row(B)})
        self.assertEqual([x["status"] for x in u.compare_delta(before, after)], ["M", "A"])

    def test_protected_source_change_and_addition(self):
        before = {"PermanssonLean/F.lean": row(), ".github/workflows/lean.yml": row()}
        for after in (dict(before, **{"PermanssonLean/F.lean": row(B)}),
                      dict(before, **{".github/workflows/new.yml": row()}),
                      dict(before, **{"paper2/v2.0.1/new.pdf": row()})):
            with self.assertRaisesRegex(ValueError, "protected"):
                u.compare_delta(before, after)

    def test_unapproved_source_edit_delete_mode(self):
        before = {"lean-toolchain": row(), "PermanssonResearch.lean": row()}
        for after in ({"PermanssonResearch.lean": row()}, dict(before, **{"lean-toolchain": row(B)}),
                      dict(before, **{"PermanssonResearch.lean": ("100755", "blob", B)}),
                      dict(before, **{"README.md": row()})):
            with self.assertRaises(ValueError):
                u.compare_delta(before, after)

    def test_root_append_binds_actual_module(self):
        old = b"import PermanssonResearch.A\n"
        new = old + b"import PermanssonResearch.B\n"
        u.verify_research_append(old, new, {"PermanssonResearch/B.lean": row()})
        for invalid, files in ((new, {}), (b"import PermanssonResearch.B\n", {}),
                               (old + b"def x := 1\n", {}), (old + b"\n", {}), (old + old, {})):
            with self.assertRaises(ValueError):
                u.verify_research_append(old, invalid, files)

    def test_historical_replay_rejects_enlarged_source(self):
        for pr, (head, tree, path) in u.HISTORICAL.items():
            self.assertEqual(u.historical_runner(pr, head, tree), path)
            for h, t in ((A, tree), (head, A)):
                with self.assertRaisesRegex(ValueError, "exact anchor"):
                    u.historical_runner(pr, h, t)
        with self.assertRaises(ValueError):
            u.historical_runner(156, u.BASE, u.TREE)

    def test_missing_mandatory_test_cannot_hide_behind_count(self):
        u.require_test_identities(["A", "B"], ["B", "A"])
        for observed in (["A"], ["A", "C"], ["A", "A"], ["A", "B", "C"]):
            with self.assertRaisesRegex(ValueError, "identities"):
                u.require_test_identities(["A", "B"], observed)

    def test_workflow_observation_not_independent_acceptance(self):
        result = u.verify_main_observations(observations())
        self.assertFalse(result["authenticated_ci_receipt"])
        self.assertFalse(result["independent_acceptance"])
        self.assertEqual(result["status"], "REMOTE_OBSERVATION_ONLY")

    def test_stale_or_wrong_run(self):
        for patch in (dict(head_sha=A), dict(event="pull_request"), dict(head_branch="candidate"),
                      dict(status="queued"), dict(conclusion="failure"), dict(run_attempt=True), dict(id=1)):
            runs = observations()
            runs[0].update(patch)
            with self.assertRaises(ValueError):
                u.verify_main_observations(runs)
        runs = observations()
        runs[-1] = runs[0]
        with self.assertRaises(ValueError):
            u.verify_main_observations(runs)

    def test_plan_and_ledger_scope(self):
        self.assertEqual(u.verify_plan(*plan_fixture()), dict(packages=31, planned_paths=159, controls=186))

    def test_plan_dependency_and_control_mutations(self):
        for mutate in (lambda p, c, l: p["work_packages"][0]["depends_on"].append("I30"),
                       lambda p, c, l: c["packages"][0]["mandatory_discriminators"].pop(),
                       lambda p, c, l: l["packages"][1]["controls"].pop(),
                       lambda p, c, l: c["inherited_xcomp"].pop(),
                       lambda p, c, l: p["work_packages"][1]["proposed_paths"].pop()):
            p, c, l = plan_fixture()
            mutate(p, c, l)
            with self.assertRaises(ValueError):
                u.verify_plan(p, c, l)

    def test_historical_claim_does_not_authorize_acceptance(self):
        for flag in ("independent_acceptance", "production_activation", "publication_authorized",
                     "previous_reports_not_execution_evidence"):
            p, c, l = plan_fixture()
            l[flag] = not l[flag]
            with self.assertRaises(ValueError):
                u.verify_plan(p, c, l)


class CanonicalGitFixtureTests(unittest.TestCase):
    def test_existing_canonical_git_reader_and_dirty_index(self):
        from verification.integrity.git_objects import GitRepo
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            def git(*args):
                return subprocess.check_output(["git", "-C", td, *args], stderr=subprocess.STDOUT).decode().strip()
            git("init", "-q")
            git("config", "user.name", "Fixture")
            git("config", "user.email", "fixture@example.invalid")
            (root / "a").write_bytes(b"first\n")
            git("add", "a")
            git("commit", "-qm", "fixture")
            head, tree = git("rev-parse", "HEAD"), git("rev-parse", "HEAD^{tree}")
            repo = GitRepo(root)
            try:
                u.clean_head(repo, head)
                u.verify_identity(repo.commit(head), head, tree)
                self.assertEqual(u.git_inventory(repo, head), {"a": row(git("rev-parse", "HEAD:a"))})
                (root / "untracked").write_text("dirty")
                with self.assertRaisesRegex(ValueError, "dirty"):
                    u.clean_head(repo, head)
                (root / "untracked").unlink()
                git("update-index", "--assume-unchanged", "a")
                with self.assertRaisesRegex(ValueError, "hidden"):
                    u.clean_head(repo, head)
            finally:
                repo.close()


if __name__ == "__main__":
    unittest.main()
