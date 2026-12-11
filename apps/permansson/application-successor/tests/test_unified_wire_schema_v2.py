"""Full Draft 2020-12 structural checks on the hash-locked application test lane."""
import json
from pathlib import Path
import sys
import unittest
from importlib.resources import files
from hashlib import sha256
from jsonschema import Draft202012Validator

APP = Path(__file__).resolve().parents[1] / "src"
sys.path.insert(0,str(APP))
from permansson_app.errors import AppError
from permansson_app.federation import typed_exchange_v2 as w
from permansson_app.federation import authority_v2 as a


class WireSchemaTests(unittest.TestCase):
    def test_schema_structure_and_runtime_separate(self):
        path = files("permansson_app").joinpath("data/schemas")
        h = "a" * 64
        source = dict(repository=a.RECEIVER,commit="b"*40,tree="c"*40,
                      toolchain="synthetic-test", closure_sha256=h,
                      executable_sha256=h, verifier_sha256=h,
                      rule_registry_sha256=h, resource_profile_sha256=h)
        pin = sha256(b"literal").hexdigest()
        policy = dict(format=a.POLICY, mode="native_conditional", capability="schema-control",
                      environment=source, subject_sha256=pin,goal_sha256=pin,result_sha256=pin,
                      antecedents={"p":pin})
        observed = a.Observation(mode="native_conditional", goal=b"literal", subject=b"literal",
                                 result=b"literal", evidence=b"witness", log=b"", succeeded=True,
                                 environment=source, used={"p":b"literal"}, lean=None)
        execution = a.observed_receipt(policy, observed)
        matrix = dict(format=w.OBJECT,kind="matrix",unit="dimensionless",time="step:0",shape=[0,2],rows=[],columns=["a","b"],values=[])
        for name,value in (("typed_exchange.v2.schema.json",matrix),("provider_execution.v2.schema.json",execution)):
            schema=json.loads((path/name).read_text());Draft202012Validator.check_schema(schema);Draft202012Validator(schema).validate(value)
        schema=json.loads((path/"typed_exchange.v2.schema.json").read_text())
        bad=dict(format=w.OBJECT,kind="probability",unit="mass",time="step:0",labels=["x"],values=["0"])
        self.assertTrue(Draft202012Validator(schema).is_valid(bad))
        with self.assertRaises(AppError):w.exact_object(bad)
        self.assertFalse(Draft202012Validator(schema).is_valid(dict(matrix,shape=[True,2])))
        schema=json.loads((path/"provider_execution.v2.schema.json").read_text())
        self.assertFalse(Draft202012Validator(schema).is_valid(dict(execution,mode="native_closed")))
