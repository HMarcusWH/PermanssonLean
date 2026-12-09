"""Actual ephemeral Ed25519 signatures over synthetic proof transcripts.

No fixture represents compiled Lean evidence, and no production key is used.
"""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import tempfile
import time
import unittest

from test_subject_binding_v2 import fixture, reseal
from permansson_app.bundle import create_detached_manifest
from permansson_app.errors import AppError
from permansson_app.federation.trust_policy_v2 import PURPOSE, verify_signed_execution
from permansson_app.federation.typed_exchange_v2 import hash_bytes as sha
from permansson_app.identity import canonical_bytes as canon
from permansson_app.proof.subject_binding_v2 import expected_scope


def openssl(*args):
    return subprocess.run(["/usr/bin/openssl",*map(str,args)],check=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=10).stdout


class OriginTests(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory();self.addCleanup(self.temp.cleanup)
        root=Path(self.temp.name);self.receiver=root/"receiver";self.receiver.mkdir();self.artifact=root/"bundle";self.artifact.mkdir()
        self.private=root/"ephemeral.pem";openssl("genpkey","-algorithm","Ed25519","-out",self.private)
        der=openssl("pkey","-in",self.private,"-pubout","-outform","DER");self.public=der[-32:].hex()
        self.p,self.a=fixture(origin="signed_detached",event="pull_request");self.scope=expected_scope(self.p)
        self.now=int(time.time());self.nonce="a"*64
        self.key=dict(public_key=self.public,provider=self.scope["provider"],repository=self.scope["repository"],capability=self.scope["capability"],purpose=PURPOSE,valid_from=self.now-60,valid_until=self.now+3600,revoked=False)
        self.policy=dict(format="Permansson.App.OriginPolicy.v1",audience="fixture-receiver",keys={"ephemeral":self.key},max_age_seconds=300,revoked_manifests=[])
        self.write_policy();(self.receiver/"request.json").write_bytes(canon(dict(scope=self.scope,nonce=self.nonce)))
        self.bundle(self.a)

    def write_policy(self): (self.receiver/"policy.json").write_bytes(canon(self.policy))

    def bundle(self,a):
        for old in self.artifact.iterdir():old.unlink()
        for name,raw in a.items():(self.artifact/name).write_bytes(raw)
        self.manifest=create_detached_manifest(self.artifact,scope=self.scope["capability"],source_commit=self.scope["source_commit"],source_tree=self.scope["source_tree"])

    def signed(self,**changes):
        s=dict(format="Permansson.App.DetachedAttestation.v1",algorithm="Ed25519",key_id="ephemeral",purpose=PURPOSE,audience=self.policy["audience"],nonce=self.nonce,issued_at=self.now-1,expires_at=self.now+60,scope=self.scope,manifest_sha256=sha(canon(self.manifest)),**{})
        s.update(changes);m=self.private.parent/"statement";m.write_bytes(canon(s));signature=openssl("pkeyutl","-sign","-inkey",self.private,"-rawin","-in",m).hex();return dict(statement=s,signature=signature)

    def verify(self,envelope=None,p=None):
        return verify_signed_execution(self.receiver,self.artifact,self.manifest,self.signed() if envelope is None else envelope,self.p if p is None else p)

    def test_real_signature_not_kernel_or_execution_authority(self):
        found=self.verify();self.assertEqual(found["status"],"SIGNED_TRANSCRIPT_MATCHED_REVIEW_REQUIRED");self.assertTrue(found["origin_authenticated"])
        for k in ("kernel_checked_proof","compiler_executable_verified_by_this_check","hosted_run_authenticated","permission_to_execute","independent_acceptance","application_release_authorized","release_authorized","scientific_claims_verified"):
            self.assertIs(found[k],False)

    def test_nonce_reuse_rejected_by_existing_store(self):
        env=self.signed();self.verify(env)
        with self.assertRaises(AppError) as caught:self.verify(env)
        self.assertEqual(caught.exception.code,"ATTESTATION_REPLAY")

    def test_expired_revoked_key_and_manifest(self):
        with self.assertRaises(AppError):self.verify(self.signed(issued_at=self.now-20,expires_at=self.now-1))
        self.key["revoked"]=True;self.write_policy()
        with self.assertRaises(AppError):self.verify()
        self.key["revoked"]=False;self.policy["revoked_manifests"]=[sha(canon(self.manifest))];self.write_policy()
        with self.assertRaises(AppError):self.verify()
        self.policy["revoked_manifests"]=[];self.write_policy();self.verify()

    def test_forged_signature_foreign_scope_purpose_and_audience(self):
        bad=self.signed();bad["signature"]="0"*128
        with self.assertRaises(AppError):self.verify(bad)
        for changes in (dict(purpose="detached_data"),dict(audience="foreign"),dict(scope=dict(self.scope,subject_sha256="0"*64)),dict(nonce="b"*64)):
            with self.assertRaises(AppError):self.verify(self.signed(**changes))

    def test_bad_signed_transcript_does_not_consume_nonce(self):
        bad=dict(self.a,**{"negative.log":b"lean: command not found\n"});self.bundle(reseal(self.p,bad))
        with self.assertRaises(AppError):self.verify()
        self.bundle(self.a);self.verify()

    def test_signed_provider_cannot_select_new_receiver_policy(self):
        p=deepcopy(self.p);p["context"]["run_attempt"]=2
        with self.assertRaises(AppError):self.verify(p=p)
        p=deepcopy(self.p);p["profile"]["origin"]="local_observed"
        with self.assertRaises(AppError):self.verify(p=p)

    def test_literal_artifact_tamper(self):
        env=self.signed();(self.artifact/"Request.json").write_bytes(b"{}")
        with self.assertRaises(AppError):self.verify(env)
