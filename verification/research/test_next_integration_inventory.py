import copy
import json
import unittest

from next_integration_inventory import BASE, ROOT, SCOPE, verify_context, verify_protected, verify_receipt
from verification.integrity.ci_context import capture_context
from verification.integrity.git_objects import GitRepo


class BaselineTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.repo = GitRepo(ROOT)
        cls.addClassCleanup(cls.repo.close)
        cls.head = cls.repo.run("rev-parse","HEAD").decode().strip()
        cls.ctx = capture_context(cls.repo,cls.head,__import__("os").getenv("GITHUB_EVENT_PATH"))
        cls.manifest = json.loads((SCOPE/"source_baseline.v1.json").read_text())

    def test_moved_head(self):
        with self.assertRaisesRegex(ValueError,"moved"):
            verify_context(self.ctx,"0"*40,self.ctx.checked_tree)

    def test_foreign_tree(self):
        with self.assertRaisesRegex(ValueError,"different source tree"):
            verify_context(self.ctx,self.head,"0"*40)

    def test_stale_ci_receipt(self):
        run = dict(head_sha=BASE,event="push",status="completed",conclusion="success")
        verify_receipt(BASE,run)
        for diff in (dict(head_sha="1"*40),dict(event="pull_request"),dict(status="queued"),dict(conclusion="cancelled")):
            with self.assertRaises(ValueError):
                verify_receipt(BASE,dict(run,**diff))

    def test_protected_source_changed(self):
        from verification.research.test_unified_source_census import PRE_RELEASE, check_native_transition
        original = self.repo.run("show", PRE_RELEASE+":research/post_v201/next_integration/source_baseline.v1.json")
        self.assertEqual(self.manifest, json.loads(original))
        check_native_transition(self, self.repo, self.head, self.manifest, verify_protected)
        altered = copy.deepcopy(self.manifest)
        altered["protected"]["PermanssonLean"] = "0"*40
        with self.assertRaisesRegex(ValueError,"baseline object"):
            verify_protected(self.repo,PRE_RELEASE,altered)

    def test_frozen_inputs_and_dependency_order(self):
        orders = json.loads((SCOPE/"obligations.v1.json").read_text())
        self.assertEqual([o["id"] for o in orders],[f"N{i:02}" for i in range(18)])
        seen = set()
        for order in orders:
            self.assertTrue(set(order["dependencies"]) <= seen)
            seen.add(order["id"])
            controls = order["discriminators"]
            self.assertEqual([d["id"] for d in controls],[f'{order["id"]}.D{i:02}' for i in range(1,len(controls)+1)])
            self.assertEqual(len(set(d["method"] for d in controls)),len(controls))
        self.assertEqual(self.manifest["predecessor_root_imports"],780)

    def test_historical_review_and_release_are_independent(self):
        from collections import Counter
        import re
        path = "docs/reference/CASE_SOURCE_CROSSWALK.md"
        source = self.repo.run("show", BASE+":"+path)
        self.assertEqual(self.repo.run("show", self.head+":"+path), source)
        rows = re.findall(rb"^\| `(original_45|later_11)/[^`]+` \| `([A-Z_]+)`", source, re.M)
        self.assertEqual(Counter(rows), {(b"original_45", b"PENDING"):15,
                                       (b"original_45", b"PARTIAL_SCOPE"):30,
                                       (b"later_11", b"SOURCE_PRESENT_REVIEW_PENDING"):11})
        entry = json.loads((SCOPE/"candidate_registry.v1.json").read_text())
        self.assertIs(entry["production_qualified"], False)
        self.assertIs(entry["active_registry_change"], False)

    def test_control_crosswalk_resolves_to_required_methods(self):
        orders = json.loads((SCOPE/"obligations.v1.json").read_text())
        frozen = {d["id"]: d["method"] for order in orders for d in order["discriminators"]}
        crosswalk = json.loads((SCOPE/"control_crosswalk.v1.json").read_text())
        methods = json.loads((SCOPE/"qualification_scope.v1.json").read_text())["focused_tests"]
        self.assertEqual(len(frozen), len(crosswalk))
        self.assertEqual(frozen, {row["id"]: row["frozen_method"] for row in crosswalk})
        for row in crosswalk:
            self.assertTrue(row["discovered"] and set(row["discovered"]) <= set(methods), row)
