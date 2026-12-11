"""Versioned dispatch, literal binding, authority and bounded-publication controls."""
from copy import deepcopy
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from importlib.resources import files
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

APP = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(APP / "src"))
from permansson_app.candidate_registry_v2 import PROFILES, registry, require_worker_platform
from permansson_app.errors import AppError
from permansson_app.identity import canonical_bytes
from permansson_app.successor_candidate_v2 import compute, run

DATA = files("permansson_app").joinpath("data")
CASES = json.loads(DATA.joinpath("successor_candidate_examples.v2.json").read_bytes())["cases"]


class SuccessorDispatchV2Tests(unittest.TestCase):
    def request(self, name="scalar_exp"):
        return deepcopy(CASES[name])

    def test_registry_resource_and_full_mode_coverage(self):
        self.assertEqual(registry(), json.loads(DATA.joinpath("successor_candidate_registry.v2.json").read_bytes()))
        expected = {(name, mode) for name, profile in PROFILES.items() for mode in profile.modes}
        self.assertEqual({(r["profile"], r["mode"]) for r in CASES.values()}, expected)
        self.assertFalse(registry()["production_qualified"])

    def test_wildcards_unknown_and_non_string_selectors(self):
        for field in ("profile", "mode"):
            for value in ("*", "", "active", True, ["scalar_exp"], {"profile": "scalar_exp"}):
                request = self.request()
                request[field] = value
                with self.subTest(field=field, value=value), self.assertRaises((AppError, ValueError)):
                    compute(canonical_bytes(request))

    def test_legacy_requests_are_not_implicitly_upgraded(self):
        old = DATA.joinpath("generalized_r6.v1.json").read_bytes()
        with self.assertRaises(ValueError):
            compute(old)
        request = self.request()
        request["format"] = "Permansson.Research.GeneralizedCandidateRequest.v1"
        with self.assertRaises(ValueError):
            compute(canonical_bytes(request))

    def test_interval_receiving_source_is_not_compiled_or_exact(self):
        result = compute(canonical_bytes(self.request("ct_endpoint_receiving_source")))
        self.assertEqual(result["status"]["interval"], "ENCLOSURE_ONLY")
        self.assertEqual(result["status"]["receiving_source"], "GENERATED_ONLY")
        self.assertEqual(result["status"]["lean_execution"], "NOT_EXECUTED")
        self.assertEqual(sha256(result["generated_source"].encode()).hexdigest(),
                         result["generated_source_sha256"])
        self.assertFalse(any(result["authority"].values()))

    def test_conditional_and_source_only_dimensions_remain_distinct(self):
        conditional = compute(canonical_bytes(self.request("identified_conditional")))
        self.assertEqual(conditional["status"]["conditions"], "RETAINED")
        evidence = compute(canonical_bytes(self.request("theorem_reference")))
        self.assertEqual(evidence["status"]["numeric"], "NOT_APPLICABLE")
        self.assertEqual(evidence["status"]["source_evidence"], "REFERENCE_ONLY")
        self.assertNotIn("generated_source", evidence)

    def test_exact_finite_and_wire_adapters_recheck(self):
        for name in ("r6_exact_numeric", "history_exact_numeric", "identified_exact",
                     "typed_rational", "source_lineage", "outer_exact_numeric", "belief_exact_numeric"):
            with self.subTest(name=name):
                raw = canonical_bytes(self.request(name))
                receipt = compute(raw)
                self.assertEqual(compute(raw, receipt), receipt)
                self.assertFalse(any(receipt["authority"].values()))

    def test_equal_semantics_do_not_substitute_literal_request_bytes(self):
        request = self.request()
        raw = canonical_bytes(request)
        prior = compute(raw)
        whitespace = json.dumps(request, indent=2).encode()
        self.assertEqual(compute(whitespace)["request_semantic_sha256"], prior["request_semantic_sha256"])
        with self.assertRaises(ValueError):
            compute(whitespace, prior)

    def test_prior_receipt_rejects_answer_status_scope_and_origin_changes(self):
        raw = canonical_bytes(self.request())
        prior = compute(raw)
        for field, value in (("scope", "UNIVERSAL"), ("mode", "exact_numeric"),
                             ("request_bytes_sha256", "0" * 64)):
            changed = deepcopy(prior)
            changed[field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                compute(raw, changed)
        for field in prior["authority"]:
            changed = deepcopy(prior)
            changed["authority"][field] = True
            with self.subTest(authority=field), self.assertRaises(ValueError):
                compute(raw, changed)
        changed = deepcopy(prior)
        changed["result"]["interval"] = ["0", "100"]
        with self.assertRaises(ValueError):
            compute(raw, changed)

    def test_caller_cannot_activate_a_registry_or_choose_executable(self):
        for field in ("active", "production_qualified", "provider", "executable", "platform", "graph"):
            request = self.request()
            request[field] = True
            with self.subTest(field=field), self.assertRaises(ValueError):
                compute(canonical_bytes(request))

    def test_unsupported_platform_is_refused_before_execution(self):
        for name in ("windows-x86_64-cpython-3.13", "linux-aarch64-cpython-3.13",
                     "linux-x86_64-cpython-3.14", "linux-x86_64-pypy-3.12"):
            with patch("permansson_app.candidate_registry_v2.platform_identity", return_value=name):
                with self.subTest(name=name), self.assertRaises(AppError):
                    require_worker_platform()

    def test_duplicate_keys_and_nonliteral_bytes_are_rejected(self):
        with self.assertRaises((ValueError, AppError)):
            compute(b'{"format":"x","format":"y"}')
        for raw in (self.request(), "{}", b"x" * (1024 * 1024 + 1)):
            with self.assertRaises(ValueError):
                compute(raw)

    def test_packaged_request_schema_checks_every_fixed_case(self):
        from jsonschema import Draft202012Validator
        schema = json.loads(DATA.joinpath("schemas/successor_candidate_request.v2.schema.json").read_bytes())
        result_schema = json.loads(DATA.joinpath("schemas/successor_candidate_result.v2.schema.json").read_bytes())
        Draft202012Validator.check_schema(schema)
        Draft202012Validator.check_schema(result_schema)
        validator = Draft202012Validator(schema)
        result_validator = Draft202012Validator(result_schema)
        self.assertEqual(set(result_schema["properties"]["profile"]["enum"]), set(PROFILES))
        self.assertEqual(set(result_schema["properties"]["scope"]["enum"]), {p.scope for p in PROFILES.values()})
        self.assertEqual({(r["profile"], r["mode"]) for r in CASES.values()},
                         {(name, mode) for name, profile in PROFILES.items() for mode in profile.modes})
        # The capsule-backed benchmark and native graph routes require one
        # fresh bounded worker per request. Never call compute repeatedly in
        # this unittest process: imports from an earlier capsule must not
        # satisfy a later request. The installed mirror exercises the same
        # public entry point and the actual installed package resources.
        with tempfile.TemporaryDirectory(prefix="permansson-all-candidate-receipts-") as folder:
            root = Path(folder)
            capsule_cases = []
            for name, request in CASES.items():
                with self.subTest(name=name):
                    validator.validate(request)
                    request_path = root / (name + ".request")
                    output = root / (name + ".receipt")
                    raw = canonical_bytes(request)
                    request_path.write_bytes(raw)
                    report = run(request_path, output)
                    receipt_bytes = output.read_bytes()
                    receipt = json.loads(receipt_bytes)
                    self.assertEqual(report["receipt_sha256"], sha256(receipt_bytes).hexdigest())
                    self.assertEqual(report["receipt_bytes"], len(receipt_bytes))
                    self.assertEqual(report["enforcement"], "single_worker_no_fork")
                    self.assertIs(report["verified_prior"], False)
                    self.assertIs(report["release_authorized"], False)
                    self.assertEqual(receipt_bytes, canonical_bytes(receipt) + b"\n")
                    self.assertEqual(receipt["request_bytes_sha256"], sha256(raw).hexdigest())
                    self.assertEqual(receipt["request_semantic_sha256"], sha256(canonical_bytes(request)).hexdigest())
                    result_validator.validate(receipt)
                    self.assertEqual(receipt["profile"], request["profile"])
                    self.assertEqual(receipt["mode"], request["mode"])
                    self.assertEqual(receipt["scope"], PROFILES[request["profile"]].scope)
                    self.assertFalse(any(receipt["authority"].values()))
                    self.assertFalse(result_validator.is_valid(dict(receipt, scope="unregistered_scope")))
                    other_scope = next(p.scope for p in PROFILES.values() if p.scope != receipt["scope"])
                    self.assertFalse(result_validator.is_valid(dict(receipt, scope=other_scope)))
                    wrong_mode = next(mode for mode in result_schema["properties"]["mode"]["enum"]
                                      if mode != "receiving_source" and mode not in PROFILES[request["profile"]].modes)
                    wrong = deepcopy(receipt)
                    wrong["mode"] = wrong_mode
                    wrong.pop("generated_source", None)
                    wrong.pop("generated_source_sha256", None)
                    wrong["status"]["receiving_source"] = "NOT_REQUESTED"
                    self.assertFalse(result_validator.is_valid(wrong))
                    for flag in receipt["authority"]:
                        changed_receipt = deepcopy(receipt)
                        changed_receipt["authority"][flag] = True
                        self.assertFalse(result_validator.is_valid(changed_receipt))
                    if request["mode"] == "receiving_source":
                        self.assertEqual(receipt["generated_source_sha256"],
                                         sha256(receipt["generated_source"].encode("utf-8")).hexdigest())
                        self.assertEqual(receipt["status"]["receiving_source"], "GENERATED_ONLY")
                        for field in ("generated_source", "generated_source_sha256"):
                            changed_receipt = deepcopy(receipt)
                            del changed_receipt[field]
                            self.assertFalse(result_validator.is_valid(changed_receipt))
                    else:
                        self.assertNotIn("generated_source", receipt)
                        self.assertNotIn("generated_source_sha256", receipt)
                        self.assertEqual(receipt["status"]["receiving_source"], "NOT_REQUESTED")
                        changed_receipt = dict(receipt, generated_source="foreign source")
                        self.assertFalse(result_validator.is_valid(changed_receipt))
                    if request["profile"] in ("benchmark", "native_r1_r5"):
                        capsule_cases.append((name, request_path, output))
            # Reverse the actual capsule execution order in fresh workers.
            # The original bytes, not a reconstructed synthetic receipt,
            # must be accepted by the independent prior-receipt comparison.
            self.assertEqual({name for name, _, _ in capsule_cases},
                             {name for name, request in CASES.items()
                              if request["profile"] in ("benchmark", "native_r1_r5")})
            for name, request_path, prior in reversed(capsule_cases):
                with self.subTest(replay=name):
                    output = root / (name + ".replay")
                    report = run(request_path, output, prior)
                    replay_bytes = output.read_bytes()
                    self.assertIs(report["verified_prior"], True)
                    self.assertEqual(report["receipt_sha256"], sha256(replay_bytes).hexdigest())
                    self.assertEqual(replay_bytes, prior.read_bytes())
                    result_validator.validate(json.loads(replay_bytes))
        changed = self.request()
        changed["mode"] = "exact_numeric"
        self.assertTrue(list(validator.iter_errors(changed)))

    def test_atomic_worker_replay_and_racing_publication(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            request, output, replay = (root / n for n in ("request", "result", "replay"))
            request.write_bytes(canonical_bytes(self.request()))
            def attempt():
                try:
                    return run(request, output)
                except FileExistsError:
                    return None
            with ThreadPoolExecutor(max_workers=2) as pool:
                results = list(pool.map(lambda _: attempt(), range(2)))
            self.assertEqual(sum(r is not None for r in results), 1)
            report = next(r for r in results if r is not None)
            self.assertEqual(report["receipt_sha256"], sha256(output.read_bytes()).hexdigest())
            self.assertEqual(report["enforcement"], "single_worker_no_fork")
            self.assertTrue(run(request, replay, output)["verified_prior"])
            self.assertEqual(replay.read_bytes(), output.read_bytes())
            self.assertFalse(report["verified_prior"])
            invalid, rejected = root / "invalid-prior", root / "rejected"
            for value in (b"null", b"[]", b'"receipt"', b"0", b"false"):
                with self.subTest(prior=value):
                    invalid.write_bytes(value)
                    with self.assertRaisesRegex(ValueError, "prior receipt must be a JSON object"):
                        run(request, rejected, invalid)
                    self.assertFalse(rejected.exists())
                    self.assertEqual(output.read_bytes(), replay.read_bytes())
            invalid.write_bytes(b"{}")
            with self.assertRaisesRegex(ValueError, "prior receipt has a different subject"):
                run(request, rejected, invalid)
            self.assertFalse(rejected.exists())
            self.assertEqual({p.name for p in root.iterdir()}, {"request", "result", "replay", "invalid-prior"})

    def test_exhausted_output_limit_leaves_no_receipt(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            request, output = root / "request", root / "output"
            request.write_bytes(canonical_bytes(self.request()))
            with patch.dict(os.environ, {"PERMANSSON_RUN_BUDGET": '{"stream_bytes":64,"output_bytes":64}'}):
                with self.assertRaises((ValueError, OSError)):
                    run(request, output)
            self.assertFalse(output.exists())
            self.assertEqual(list(root.iterdir()), [request])


if __name__ == "__main__":
    unittest.main()
