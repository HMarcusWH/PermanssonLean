"""Receiver-owned proof sources and literal transcript/attempt binding.

Transcript fixtures here are synthetic contract tests and do not claim a Lean
run. The local runner is exercised separately against a real clean checkout.
"""
from copy import deepcopy
from importlib.resources import files
import json
from pathlib import Path
import tempfile
import sys
import unittest
from unittest.mock import patch

import jsonschema

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from permansson_app.errors import AppError
from permansson_app.expert.nonfinite_contract import FORMAT, DUALITY, ATTAINMENT
from permansson_app.federation.provider_registry_v2 import registry
from permansson_app.generalized_candidate import compute
from permansson_app.identity import canonical_bytes
from permansson_app.proof import receiving_execution_v2 as execution
from permansson_app.proof import subject_binding_v2 as binding


MODEL = {"format": FORMAT, "theorem": DUALITY, "left_dirac_atom": -2, "right_dirac_atom": 3, "anchor": 0}
DESCRIPTOR = {"format": binding.FORMAT, "profile": "expert.real_dirac_first_moment.v1",
              "request": MODEL, "receipt": None}


def fixture(descriptor=DESCRIPTOR):
    selected = binding.subject(deepcopy(descriptor))
    declarations = [{"declaration": name, "elaborated_type": 'Expr.const "SyntheticExpectedType" []',
                     "universes": [], "axioms": ["propext"]} for name in selected.declarations]
    audit = b"".join(binding.PREFIX.encode() + canonical_bytes(row) + b"\n" for row in declarations)
    version = b"Lean (version 4.34.0, x86_64-unknown-linux-gnu, commit " + b"a" * 40 + b", Release)\n"
    dependencies = canonical_bytes({"synthetic": {"commit": "a" * 40, "tree": "b" * 40}})
    objects = canonical_bytes({"scope": "DIRECT_IMPORTS_ONLY", "objects": []})
    source = {"repository": execution.REPOSITORY, "source_commit": "1" * 40, "source_tree": "2" * 40,
              "toolchain": execution.TOOLCHAIN, "manifest_sha256": "3" * 64,
              "dependencies_sha256": binding.digest(dependencies),
              "direct_objects_sha256": binding.digest(objects),
              "compiler_executable_sha256": "4" * 64,
              "compiler_version_sha256": binding.digest(version)}
    attempt = {"kind": "local", "id": "synthetic-attempt", "run_id": None, "run_attempt": 1,
               "job_id": None, "checkout_commit": source["source_commit"]}
    negative = (f"Mutation.lean:{selected.mutation_line}:8: error: Type mismatch\n"
                f"  {selected.declarations[0]}\nhas type\n  SyntheticExpectedType\n"
                "but is expected to have type\n  False\n").encode()
    artifacts = {"Subject.json": selected.descriptor, "Instance.lean": selected.source,
                 "Mutation.lean": selected.mutation, "Audit.lean": selected.audit,
                 "positive.log": b"", "negative.log": negative, "audit.log": audit,
                 "version.log": version, "dependencies.log": b"/synthetic/Module.olean\n",
                 "dependencies.json": dependencies, "objects.json": objects}
    commands = {role: {"exit_code": 1 if role == "negative" else 0, "wall_ns": 10,
                       "argv_sha256": "5" * 64, "log_sha256": binding.digest(artifacts[role + ".log"])}
                for role in ("positive", "negative", "audit")}
    meta = {"format": execution.EXECUTION, "subject_sha256": selected.subject_sha256,
            "goal_sha256": selected.goal_sha256, "source": source, "attempt": attempt,
            "commands": commands, "enforcement": execution.ENFORCEMENT,
            "declarations_sha256": binding.digest(canonical_bytes(declarations))}
    artifacts["Execution.json"] = canonical_bytes(meta)
    expected = execution.expectation(selected, source, attempt, declarations)
    return selected, artifacts, expected


class SubjectBindingV2Tests(unittest.TestCase):
    def test_receipt_schema_distinguishes_transcript_local_and_signed_origin(self):
        schema = json.loads(files("permansson_app").joinpath(
            "data/schemas/proof_execution_receipt.v2.schema.json").read_text())
        jsonschema.Draft202012Validator.check_schema(schema)
        validator = jsonschema.Draft202012Validator(schema)
        selected, artifacts, expected = fixture()
        report = execution.assess(artifacts, selected, expected)
        validator.validate(report)
        local = dict(report, status="LOCAL_COMPILER_OBSERVED_REVIEW_REQUIRED", origin_authenticated=False)
        validator.validate(local)
        signed = dict(report, status="SIGNED_RECEIVING_EVIDENCE_MATCHED_REVIEW_REQUIRED",
                      origin_authenticated=True, key_id="test-key", manifest_sha256="1" * 64,
                      files_checked=len(execution.FILES), scope={
                          "provider": "test-provider", "repository": execution.REPOSITORY,
                          "capability": selected.profile, "subject_sha256": selected.subject_sha256,
                          "source_commit": expected["source"]["source_commit"],
                          "source_tree": expected["source"]["source_tree"],
                      })
        validator.validate(signed)
        for invalid in (dict(report, origin_authenticated=True), dict(local, origin_authenticated=True),
                        dict(signed, hosted_run_authenticated=True), dict(signed, permission_to_execute=True),
                        dict(signed, aggregate_enforcement_qualified=True),
                        dict(signed, compiled_object_source_correspondence=True),
                        dict(signed, files_checked=0)):
            with self.subTest(invalid=invalid["status"]), self.assertRaises(jsonschema.ValidationError):
                validator.validate(invalid)
        for name, value in (("subject", DESCRIPTOR), ("expectation", expected),
                            ("execution_metadata", json.loads(artifacts["Execution.json"]))):
            target = {"$defs": schema["$defs"], "$ref": "#/$defs/" + name}
            jsonschema.Draft202012Validator(target).validate(value)

    def test_registered_source_and_conclusion_mutation_are_receiver_generated(self):
        selected = binding.subject(DESCRIPTOR)
        self.assertIn(b"firstMoment_couplingW1_eq_dual_supremum", selected.source)
        self.assertEqual(selected.mutation.splitlines()[selected.mutation_line - 1],
                         ("  exact " + selected.declarations[0]).encode())
        self.assertIn(b"collectAxioms", selected.audit)
        self.assertIn(b"reprStr info.type", selected.audit)
        changed = deepcopy(DESCRIPTOR)
        changed["request"]["left_dirac_atom"] = 9
        other = binding.subject(changed)
        self.assertNotEqual(other.source, selected.source)
        self.assertNotEqual(other.subject_sha256, selected.subject_sha256)
        self.assertNotEqual(other.goal_sha256, selected.goal_sha256)

    def test_all_registered_profiles_have_real_fixed_generators(self):
        data = files("permansson_app").joinpath("data")
        for profile, name in (("r6.finite_survival.v1", "r6"), ("history.deterministic_one_tick.v1", "history"),
                              ("ct.endpoint.interval.v1", "ct_endpoint")):
            request = json.loads(data.joinpath("generalized_" + name + ".v1.json").read_text())
            selected = binding.subject({"format": binding.FORMAT, "profile": profile,
                                        "request": request, "receipt": compute(request)})
            self.assertTrue(selected.declarations)
            self.assertNotIn(b"sorry", selected.source)
        for quantity, profile in (
            ("signed_endpoint", "ct.signed_endpoint.interval.v1"),
            ("killed", "ct.killed.point_start.interval.v1"),
            ("error", "ct.error_expression.interval.v1"),
            ("margin", "ct.margin_expression.interval.v1"),
        ):
            s = {"profile": "finite.poisson_uniformization.interval.candidate.v1",
                 "quantity": quantity, "clock_rate": "1", "time": "0", "order": 0, "threshold": "0"}
            if quantity in ("error", "margin"):
                s["baseline"] = {"initial_tv": "0", "tick_tv": "0"}
                if quantity == "margin":
                    s.update(intervention={"initial_tv": "0", "tick_tv": "0"}, reference_margin="1/2")
            else:
                s.update(kernel=[["1"]], initial=["1"])
                if quantity == "signed_endpoint":
                    s.update(score=["-1"], score_bound="1")
                else:
                    s["region"] = [True]
            request = {"format": "Permansson.Research.GeneralizedCandidateRequest.v1",
                       "capability": "ct_uniformization", "mode": "interval", "subject": s}
            with self.subTest(profile=profile):
                selected = binding.subject({"format": binding.FORMAT, "profile": profile,
                                            "request": request, "receipt": compute(request)})
                self.assertTrue(selected.declarations)
        for theorem in (DUALITY, ATTAINMENT):
            value = deepcopy(DESCRIPTOR)
            value["request"]["theorem"] = theorem
            self.assertTrue(binding.subject(value).declarations)
        from permansson_app.successor_candidate_v2 import compute as unified
        requests = json.loads(data.joinpath("successor_candidate_examples.v2.json").read_bytes())["cases"]
        for request in requests.values():
            if request["mode"] != "receiving_source":
                continue
            raw = canonical_bytes(request) + b"\n"
            receipt = unified(raw)
            descriptor = {"format": binding.FORMAT, "profile": "unified.receiving.v2",
                          "request": {"raw_utf8": raw.decode()}, "receipt": receipt}
            selected = binding.subject(descriptor)
            self.assertEqual(selected.source, receipt["generated_source"].encode())
            self.assertTrue(selected.declarations)
            changed = deepcopy(descriptor)
            changed["request"]["raw_utf8"] = raw.decode().strip()
            with self.assertRaises((AppError, ValueError)):
                binding.subject(changed)
        self.assertEqual(len(registry()), 9)

    def test_catalogue_evidence_and_unregistered_source_cannot_execute(self):
        for changed in (dict(DESCRIPTOR, profile="theorem_evidence"),
                        dict(DESCRIPTOR, source="theorem fake : False := by sorry"),
                        dict(DESCRIPTOR, receipt={}),
                        dict(DESCRIPTOR, profile=["expert.real_dirac_first_moment.v1"])):
            with self.subTest(changed=changed), self.assertRaises((AppError, ValueError)):
                binding.subject(changed)

    def test_transcript_consistency_is_not_observed_execution_or_independent_acceptance(self):
        selected, artifacts, expected = fixture()
        result = execution.assess(artifacts, selected, expected)
        self.assertEqual(result["status"], "TRANSCRIPT_CONSISTENT_ONLY")
        for field in ("hosted_run_authenticated", "permission_to_execute", "application_release_authorized",
                      "independent_math_certification", "scientific_claims_verified",
                      "aggregate_enforcement_qualified", "compiled_object_source_correspondence"):
            self.assertIs(result[field], False)
        self.assertNotIn("origin_authenticated", result)

    def test_I03_D01_source_goal_receipt_and_generated_artifact_substitution(self):
        selected, artifacts, expected = fixture()
        for name in ("Subject.json", "Instance.lean", "Mutation.lean", "Audit.lean"):
            with self.subTest(name=name), self.assertRaises(AppError):
                execution.assess({**artifacts, name: b"other source"}, selected, expected)
        wrong = deepcopy(expected)
        wrong["goal_sha256"] = "0" * 64
        with self.assertRaises(AppError):
            execution.assess(artifacts, selected, wrong)

    def test_I03_D02_equal_numeric_answer_cannot_substitute_goal(self):
        # Both selected Dirac distances equal five. The proof subject still
        # contains different measures, so literal numeric agreement is weaker.
        other = deepcopy(DESCRIPTOR)
        other["request"].update(left_dirac_atom=4, right_dirac_atom=9)
        selected, _, expected = fixture()
        replacement, artifacts, _ = fixture(other)
        self.assertEqual(MODEL["right_dirac_atom"] - MODEL["left_dirac_atom"],
                         other["request"]["right_dirac_atom"] - other["request"]["left_dirac_atom"])
        self.assertNotEqual(selected.goal_sha256, replacement.goal_sha256)
        with self.assertRaises(AppError):
            execution.assess(artifacts, selected, expected)

    def test_binary_identity_is_separate_from_version_output_and_source(self):
        selected, artifacts, expected = fixture()
        meta = json.loads(artifacts["Execution.json"])
        for field in ("source_commit", "source_tree", "manifest_sha256", "compiler_executable_sha256"):
            mutant = deepcopy(meta)
            mutant["source"][field] = "9" * (40 if field in ("source_commit", "source_tree") else 64)
            with self.subTest(field=field), self.assertRaises(AppError):
                execution.assess({**artifacts, "Execution.json": canonical_bytes(mutant)}, selected, expected)
        self.assertNotEqual(expected["source"]["compiler_executable_sha256"],
                            expected["source"]["compiler_version_sha256"])
        with self.assertRaises(AppError):
            execution.assess({**artifacts, "version.log": artifacts["version.log"].replace(b"4.34.0", b"4.35.0")},
                             selected, expected)

    def test_wrong_attempt_job_checkout_and_stale_run(self):
        selected, artifacts, expected = fixture()
        original = json.loads(artifacts["Execution.json"])
        for change in ({"id": "older-attempt"}, {"run_attempt": 2}, {"checkout_commit": "9" * 40},
                       {"kind": "github_actions", "run_id": 1, "job_id": 2}):
            meta = deepcopy(original)
            meta["attempt"].update(change)
            with self.subTest(change=change), self.assertRaises(AppError):
                execution.assess({**artifacts, "Execution.json": canonical_bytes(meta)}, selected, expected)

    def test_I03_D05_compiler_failure_cannot_be_a_semantic_negative(self):
        selected, artifacts, expected = fixture()
        for code, log in ((0, artifacts["negative.log"]), (-9, artifacts["negative.log"]),
                          (1, b"unknown module"), (1, b"out of memory"),
                          (1, artifacts["negative.log"].replace(b"False", b"True")),
                          (1, artifacts["negative.log"].replace(b"Mutation.lean:", b"Other.lean:")),
                          (1, artifacts["negative.log"].replace(b"Mutation.lean:", b"OtherMutation.lean:")),
                          (1, artifacts["negative.log"] + b"error: unrelated receiving failure\n"),
                          (1, b"Other.lean:5:4: error: invalid proof\n" + artifacts["negative.log"])):
            with self.subTest(code=code, log=log), self.assertRaises(AppError):
                binding.semantic_rejection(code, log, selected)
        # A genuine expected error cannot conceal a later resource or loader failure.
        for fault in (b"memory_exception", b"excessive memory", b"stack overflow",
                      b"maximum recursion depth", b"invalid header", b"failed to load object",
                      b"failed to read file 'Dependency.olean.private'"):
            with self.subTest(fault=fault), self.assertRaises(AppError):
                binding.semantic_rejection(1, artifacts["negative.log"] + b"\n" + fault, selected)
        bad = deepcopy(artifacts)
        meta = json.loads(bad["Execution.json"])
        meta["commands"]["positive"]["exit_code"] = 1
        bad["Execution.json"] = canonical_bytes(meta)
        with self.assertRaises(AppError):
            execution.assess(bad, selected, expected)
        with tempfile.TemporaryDirectory() as work:
            repo = Path(work) / "repo"
            repo.mkdir()
            output = Path(work) / "output"
            with self.assertRaises(FileNotFoundError):
                execution.run_local(DESCRIPTOR, repo, Path(work) / "missing/lean", output,
                                    head="1" * 40, tree="2" * 40, compiler_sha256="3" * 64)
            self.assertFalse(output.exists())

            # Pin synchronous elaboration and Lean's internal -M4500 for every
            # control. Check the unchanged OS caps and recorded stack bound.
            for role, filename in (("positive", "Instance.lean"), ("audit", "Audit.lean"),
                                   ("negative", "Mutation.lean")):
                with self.subTest(role=role), patch.object(execution.subprocess, "Popen") as start, \
                        patch.object(execution.os, "killpg", create=True):
                    start.return_value.wait.return_value = 0
                    args = execution._control_args(role, Path(filename))
                    result = execution._command(Path("/fixture/lean"), args, repo, {}, repo / (role + ".log"))
                    self.assertEqual(args, ["-j1", "-M4500", "-DElab.async=false", filename])
                    actual = start.call_args.args[0]
                    expected = [str(Path("/fixture/lean")), "-s65536", *args]
                    self.assertIn("--as=8589934592:8589934592", actual)
                    self.assertIn("--cpu=450:450", actual)
                    self.assertIn("--fsize=4194304:4194304", actual)
                    self.assertEqual(actual[-len(expected):], expected)
                    self.assertEqual(result["argv_sha256"], execution.digest(canonical_bytes(expected)))

    def test_I03_D04_dropped_premise_type_wrong_universe_and_axiom(self):
        selected, artifacts, expected = fixture()
        original = deepcopy(expected["declarations"])
        for change in ({"elaborated_type": 'Expr.const "DifferentPremiseType" []'},
                       {"universes": ["u"]}, {"axioms": ["sorryAx"]}):
            changed = deepcopy(original)
            changed[0].update(change)
            audit = b"".join(binding.PREFIX.encode() + canonical_bytes(row) + b"\n" for row in changed)
            meta = json.loads(artifacts["Execution.json"])
            meta["commands"]["audit"]["log_sha256"] = binding.digest(audit)
            meta["declarations_sha256"] = binding.digest(canonical_bytes(changed))
            with self.subTest(change=change), self.assertRaises(AppError):
                execution.assess({**artifacts, "audit.log": audit, "Execution.json": canonical_bytes(meta)},
                                 selected, expected)

    def test_missing_extra_duplicate_and_misreported_enforcement(self):
        selected, artifacts, expected = fixture()
        missing = dict(artifacts)
        missing.pop("positive.log")
        for invalid in (missing, dict(artifacts, **{"extra.lean": b"source"})):
            with self.assertRaises(AppError):
                execution.assess(invalid, selected, expected)
        with self.assertRaises(AppError):
            binding.records(artifacts["audit.log"] * 2, selected)
        meta = json.loads(artifacts["Execution.json"])
        meta["enforcement"] = "aggregate_cgroup_qualified"
        with self.assertRaises(AppError):
            execution.assess({**artifacts, "Execution.json": canonical_bytes(meta)}, selected, expected)

        with tempfile.TemporaryDirectory() as work:
            root = Path(work).resolve()
            compiler, project = root / "lean", root / "project"
            compiler.mkdir()
            project.mkdir()
            init, other, shadow = compiler / "Init.olean", project / "Example.olean", project / "Init.olean"
            for path in (init, other, shadow):
                path.write_bytes(b"fixture")

            def inventory(*paths):
                raw = "".join(str(path) + "\n" for path in paths).encode()
                return execution._objects(raw, (project,), compiler)

            # Lean 4.34 --deps reports the implicit Init twice before explicit imports.
            snapshot = inventory(init, init, other)
            self.assertEqual(snapshot, inventory(init, other))
            self.assertEqual([r["resolved_path"] for r in json.loads(snapshot)["objects"]],
                             [str(init), str(other)])
            for paths in ((init, init, init, other), (other, init, init), (init, init, other, other),
                          (other, other), (shadow, shadow, other), (init, compiler / ".." / "lean" / init.name)):
                with self.subTest(paths=paths), self.assertRaises(AppError):
                    inventory(*paths)
            init.write_bytes(b"changed")
            self.assertNotEqual(snapshot, inventory(init, init, other))
            init.unlink()
            with self.assertRaises(FileNotFoundError):
                inventory(init, init, other)

    def test_atomic_publication_does_not_replace_existing_directory(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            staged, destination = folder / "stage", folder / "destination"
            staged.mkdir()
            destination.mkdir()
            (staged / "new").write_text("new")
            with self.assertRaises(FileExistsError):
                execution._publish_directory(staged, destination)
            self.assertTrue((staged / "new").exists())
            self.assertEqual(list(destination.iterdir()), [])
            destination.rmdir()
            execution._publish_directory(staged, destination)
            self.assertEqual((destination / "new").read_text(), "new")


if __name__ == "__main__":
    unittest.main()
