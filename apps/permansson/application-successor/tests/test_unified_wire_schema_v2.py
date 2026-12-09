"""Full Draft 2020-12 structural checks on the hash-locked application test lane."""
import json
from pathlib import Path
import sys
import unittest
from jsonschema import Draft202012Validator

APP = Path(__file__).resolve().parents[1] / "src"
sys.path.insert(0,str(APP))
from permansson_app.errors import AppError
from permansson_app.federation import typed_exchange_v2 as w


class WireSchemaTests(unittest.TestCase):
    def test_schema_structure_and_runtime_separate(self):
        path = APP / "permansson_app/data/schemas"
        h = "a" * 64
        source = dict(repository=w.RECEIVER,commit="b"*40,tree="c"*40)
        execution = dict(format=w.EXECUTION,mode="native_conditional",source=source,
                         subject_sha256=h,goal_sha256=h,result_sha256=h,
                         used_antecedents={"p":h},discharged_antecedents={},lean=None)
        matrix = dict(kind="matrix",unit="dimensionless",time="step:0",shape=[0,2],rows=[],columns=["a","b"],values=[])
        for name,value in (("typed_exchange.v2.schema.json",matrix),("provider_execution.v2.schema.json",execution)):
            schema=json.loads((path/name).read_text());Draft202012Validator.check_schema(schema);Draft202012Validator(schema).validate(value)
        schema=json.loads((path/"typed_exchange.v2.schema.json").read_text())
        bad=dict(kind="probability",unit="mass",time="step:0",labels=["x"],values=["0"])
        self.assertTrue(Draft202012Validator(schema).is_valid(bad))
        with self.assertRaises(AppError):w.validate_object(bad)
        self.assertFalse(Draft202012Validator(schema).is_valid(dict(matrix,shape=[True,2])))
        schema=json.loads((path/"provider_execution.v2.schema.json").read_text())
        self.assertFalse(Draft202012Validator(schema).is_valid(dict(execution,mode="native_closed")))
