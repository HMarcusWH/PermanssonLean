"""Synthetic compiler transcript controls: no test fixture is a real Lean run."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

APP = Path(__file__).resolve().parents[1] / "src"
sys.path.insert(0,str(APP))
from permansson_app.errors import AppError
from permansson_app.identity import canonical_bytes as canon
from permansson_app.federation.typed_exchange_v2 import hash_bytes as sha, EXECUTION
from permansson_app.federation.provider_registry_v2 import FORMAT as REGISTRY, select
from permansson_app.proof.subject_binding_v2 import (FORMAT as POLICY, ARTIFACTS, ENVIRONMENT_PINS,
    SUBJECT_FILES, SOURCE_FILES, expected_scope, selection_digest, validate_policy)
from permansson_app.proof.receiving_execution_v2 import (FORMAT as RECEIPT, ReceiverObservation,
    compare_receiver_observation, verify_transcript)

DECL = "Audit.target"
TYPE = "∀ (n : Nat), n = n"


def fixture(origin="local_observed", event="local", repo="HMarcusWH/PermanssonLean"):
    # The bytes below intentionally model transcripts rather than run a compiler.
    a = {"Request.json":canon({"request":"neutral fixture"}), "Subject.json":canon({"n":"1"}),
         "Goal.txt":TYPE.encode(), "Result.json":canon({"result":"1"}),
         "Instance.lean":b"theorem Audit.target (n : Nat) : n = n := rfl\n",
         "Mutation.lean":b"example : False :=\n  exact Audit.target\n",
         "Audit.lean":b"#print axioms Audit.target\n",
         "DependencyManifest.json":canon({"packages":[]}),
         "Closure.json":canon({"format":"Permansson.App.CompilerClosure.v2","entries":[dict(module="Init",source_path="lib/Init.lean",source_sha256="1"*64,object_path="lib/Init.olean",object_sha256="2"*64)]}),
         "RuleRegistry.json":canon({"rules":["fixture"]}),"ResourceProfile.json":canon({"memory_bytes":1024}),
         "compiler.log":b"Lean (version 4.34.0, synthetic fixture)\n",
         "positive.log":b"","build.log":b"synthetic successful build fixture\n",
         "audit.log":b"'Audit.target' does not depend on any axioms\n",
         "negative.log":("Mutation.lean:2:9: error: Type mismatch\n  "+DECL+"\nhas type\n  "+TYPE+"\nbut is expected to have type\n  False\n").encode()}
    used = {"p":sha(b"declared premise")}
    info = dict(declaration=DECL,elaborated_type=TYPE,universes=[],axioms=[],used_antecedents=used)
    a["Type.json"] = canon(info)
    source=dict(repository=repo,commit="a"*40,tree="b"*40)
    env=dict(toolchain="leanprover/lean4:v4.35.0" if repo.endswith("FFBBP") else "leanprover/lean4:v4.34.0",compiler_executable_sha256="c"*64)
    for name,key in ENVIRONMENT_PINS.items():env[key]=sha(a[name])
    p=dict(provider="fixture-provider",capability="neutral-proof.v2",mode="source_lean" if repo.endswith("FFBBP") else "receiving_lean",origin=origin,source=source,environment=env,allowed_axioms=[])
    context=dict(event=event,checked_commit=source["commit"],checked_tree=source["tree"],head_sha=None,base_sha=None,run_id=None,job_id=None,run_attempt=None)
    if event=="push":context.update(head_sha=source["commit"],run_id=12,job_id=23,run_attempt=1)
    if event=="pull_request":context.update(head_sha="d"*40,base_sha="e"*40,run_id=12,job_id=23,run_attempt=1)
    policy=dict(format=POLICY,profile=p,context=context,expected_files={name:sha(a[name]) for name in sorted(SUBJECT_FILES|SOURCE_FILES)},
                expected_lean=dict(declaration=DECL,type_sha256=sha(TYPE.encode()),universes=[]),used_antecedents=used,
                negative=dict(line=2,term=DECL,actual_type_sha256=sha(TYPE.encode()),expected_type="False"))
    return policy, reseal(policy,a)


def reseal(policy,a):
    # A hostile producer can recompute every digest of its own bundle. It still
    # cannot change the receiver's selected input, type, premises or attempt.
    a=dict(a); info=json.loads(a["Type.json"])
    execution=dict(format=EXECUTION,mode=policy["profile"]["mode"],source=deepcopy(policy["profile"]["source"]),
        subject_sha256=sha(a["Subject.json"]),goal_sha256=sha(a["Goal.txt"]),result_sha256=sha(a["Result.json"]),
        used_antecedents=deepcopy(info["used_antecedents"]),discharged_antecedents={},
        lean=dict(declaration=info["declaration"],type_sha256=sha(info["elaborated_type"].encode()),universes=info["universes"],axioms=sorted(info["axioms"])))
    a["Execution.json"]=canon(dict(format=RECEIPT,selection_sha256=selection_digest(policy),execution=execution,
        context=deepcopy(policy["context"]),environment=deepcopy(policy["profile"]["environment"]),
        artifacts={name:sha(a[name]) for name in sorted(ARTIFACTS)},exit_codes=dict(build=0,compile=0,audit=0,mutation=1)))
    return a


def mutate_receipt(bundle,func):
    a=dict(bundle);r=json.loads(a["Execution.json"]);func(r);a["Execution.json"]=canon(r);return a


class SubjectTests(unittest.TestCase):
    def test_selected_fixture_no_kernel_or_acceptance_claim(self):
        policy,bundle=fixture();found=verify_transcript(policy,bundle)
        self.assertEqual(found["status"],"TRANSCRIPT_CONSISTENT_ONLY")
        self.assertEqual(found["execution"]["used_antecedents"],policy["used_antecedents"])
        for k in ("compiler_executable_verified_by_this_check","kernel_checked_proof","origin_authenticated","hosted_run_authenticated","permission_to_execute","independent_acceptance","release_authorized","empirical_identification"):
            self.assertIs(found[k],False)

    def test_exact_receiver_registry(self):
        p,_=fixture();reg=dict(format=REGISTRY,profiles=[p["profile"]])
        profile=p["profile"]
        found=select(reg,provider=profile["provider"],capability=profile["capability"],mode=profile["mode"])
        self.assertEqual(found,profile);self.assertIsNot(found,profile)
        for bad in (dict(reg,profiles=[profile,profile]),dict(reg,profiles=[dict(profile,source=dict(profile["source"],commit="main"))]),dict(reg,profiles=[dict(profile,release_authorized=True)])):
            with self.assertRaises(AppError):select(bad,provider=profile["provider"],capability=profile["capability"],mode=profile["mode"])
        with self.assertRaises(AppError):select(reg,provider="unknown",capability=profile["capability"],mode=profile["mode"])

    def test_request_result_source_bindings(self):
        policy,bundle=fixture()
        for name in SUBJECT_FILES|SOURCE_FILES:
            changed=dict(bundle);changed[name]+=b"changed"
            with self.subTest(name=name),self.assertRaises(AppError):verify_transcript(policy,reseal(policy,changed))

    def test_forged_bytes_and_artifact_inventory(self):
        policy,bundle=fixture()
        for name in ("positive.log","negative.log","build.log","Closure.json","Type.json","compiler.log"):
            changed=dict(bundle);changed[name]+=b"changed"
            with self.subTest(name=name),self.assertRaises(AppError):verify_transcript(policy,changed)
        missing=dict(bundle);missing.pop("Audit.lean")
        with self.assertRaises(AppError):verify_transcript(policy,missing)
        with self.assertRaises(AppError):verify_transcript(policy,dict(bundle,**{"Unexpected.lean":b""}))

    def test_wrong_proposition_equal_numeric_result(self):
        policy,bundle=fixture();info=json.loads(bundle["Type.json"])
        for diff in (dict(elaborated_type="∀ (n : Nat), n = 0"),dict(declaration="Audit.other"),dict(universes=["u"]),dict(used_antecedents={})): 
            bad=dict(bundle,**{"Type.json":canon(dict(info,**diff))})
            with self.assertRaises(AppError):verify_transcript(policy,reseal(policy,bad))

    def test_unbound_discharge_not_accepted(self):
        policy,bundle=fixture()
        changed=mutate_receipt(bundle,lambda r:r["execution"]["discharged_antecedents"].update(p="0"*64))
        with self.assertRaises(AppError):verify_transcript(policy,changed)

    def test_stale_attempt_and_wrong_compiler(self):
        policy,bundle=fixture(event="pull_request")
        for key,value in (("run_attempt",2),("run_id",13),("job_id",24),("head_sha","0"*40),("checked_tree","0"*40)):
            changed=mutate_receipt(bundle,lambda r:r["context"].update({key:value}))
            with self.assertRaises(AppError):verify_transcript(policy,changed)
        changed=mutate_receipt(bundle,lambda r:r["environment"].update(compiler_executable_sha256="0"*64))
        with self.assertRaises(AppError):verify_transcript(policy,changed)
        wrong=deepcopy(policy);wrong["context"]["run_attempt"]=True
        with self.assertRaises(AppError):validate_policy(wrong)

    def test_source_toolchain_and_axiom_policy(self):
        policy,bundle=fixture(repo="HMarcusWH/FFBBP");verify_transcript(policy,bundle)
        bad=deepcopy(policy);bad["profile"]["allowed_axioms"]=["propext"]
        with self.assertRaises(AppError):validate_policy(bad)
        bad=deepcopy(policy);bad["profile"]["environment"]["toolchain"]="leanprover/lean4:v4.34.0"
        with self.assertRaises(AppError):validate_policy(bad)
        info=json.loads(bundle["Type.json"]);info["axioms"]=["propext"]
        changed=dict(bundle,**{"Type.json":canon(info),"audit.log":b"'Audit.target' depends on axioms: [propext]\n"})
        with self.assertRaises(AppError):verify_transcript(policy,reseal(policy,changed))

    def test_target_qualified_mutation_not_infrastructure_failure(self):
        policy,bundle=fixture()
        for raw in (b"lean: command not found\n",b"Mutation.lean:2:9: error: unknown identifier 'Audit.target'\n",bundle["negative.log"].replace(b"Mutation.lean:2:",b"Mutation.lean:3:"),bundle["negative.log"].replace(b"  False\n",b"  True\n"),bundle["negative.log"]+b"Other.lean:1:1: error: parse error\n",bundle["negative.log"].replace(b"Audit.target",b"Audit.other")):
            with self.assertRaises(AppError):verify_transcript(policy,reseal(policy,dict(bundle,**{"negative.log":raw})))
        for value in (True,127,0):
            altered=mutate_receipt(bundle,lambda r:r["exit_codes"].update(mutation=value))
            with self.assertRaises(AppError):verify_transcript(policy,altered)

    def test_audit_wrong_declaration_and_missing_build(self):
        policy,bundle=fixture()
        for raw in (b"'Other.target' does not depend on any axioms\n",bundle["audit.log"]+bundle["audit.log"],b"'Audit.target' depends on axioms: [propext]\n"):
            with self.assertRaises(AppError):verify_transcript(policy,reseal(policy,dict(bundle,**{"audit.log":raw})))
        with self.assertRaises(AppError):verify_transcript(policy,reseal(policy,dict(bundle,**{"build.log":b""})))

    def test_closure_paths_and_actual_selected_bytes(self):
        policy,bundle=fixture()
        for path in ("../Init.lean","/Init.lean","lib//Init.lean","lib\\Init.lean","lib/.git/Init.lean","lib/Init.txt"):
            p=deepcopy(policy);cl=json.loads(bundle["Closure.json"]);cl["entries"][0]["source_path"]=path
            changed=dict(bundle,**{"Closure.json":canon(cl)});p["profile"]["environment"]["closure_sha256"]=sha(changed["Closure.json"])
            with self.assertRaises(AppError):verify_transcript(p,reseal(p,changed))

    def test_independent_observation_boundary(self):
        policy,bundle=fixture();obs=ReceiverObservation(dict(bundle),deepcopy(policy["profile"]["environment"]),deepcopy(policy["context"]))
        found=compare_receiver_observation(policy,bundle,obs)
        self.assertEqual(found["status"],"RECEIVER_OBSERVATION_MATCHED_NOT_QUALIFIED");self.assertFalse(found["kernel_checked_proof"])
        for wrong in (ReceiverObservation(bundle,obs.measured_environment,obs.measured_context),ReceiverObservation(dict(bundle,**{"build.log":b"different"}),obs.measured_environment,obs.measured_context),ReceiverObservation(dict(bundle),dict(obs.measured_environment,compiler_executable_sha256="0"*64),obs.measured_context)):
            with self.assertRaises(AppError):compare_receiver_observation(policy,bundle,wrong)

    def test_scope_binds_policy_and_attempt(self):
        policy,_=fixture(origin="signed_detached",event="pull_request");before=expected_scope(policy)
        p=deepcopy(policy);p["context"]["run_attempt"]+=1
        self.assertNotEqual(before["subject_sha256"],expected_scope(p)["subject_sha256"])
        p=deepcopy(policy);p["expected_files"]["Request.json"]="f"*64
        self.assertNotEqual(before["subject_sha256"],expected_scope(p)["subject_sha256"])

    def test_receipt_schema(self):
        from jsonschema import Draft202012Validator
        _,bundle=fixture();r=json.loads(bundle["Execution.json"])
        schema=json.loads((APP/"permansson_app/data/schemas/proof_execution_receipt.v2.schema.json").read_text())
        Draft202012Validator.check_schema(schema);v=Draft202012Validator(schema);v.validate(r)
        self.assertFalse(v.is_valid(dict(r,exit_codes=dict(r["exit_codes"],mutation=True))))
        self.assertFalse(v.is_valid(dict(r,proof_verified=True)))
