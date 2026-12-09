"""I07 independent scalar enclosure checks; never native or kernel authority."""
from copy import deepcopy
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import sys
import unittest
import json

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/"apps/permansson/application-successor/src"))
from permansson_app.errors import AppError
from permansson_app.federation import exp_enclosure_v2 as exp
from permansson_app.federation.typed_exchange_v2 import native_bytes,PERMANSSON


def request(lo="0",hi=None,terms=4):
    return dict(format=exp.REQUEST,source=exp.selected_source(),interval={"lower":lo,"upper":lo if hi is None else hi},terms=terms)


def response(req):
    return exp.derive_exp_response(req)


def check(req):
    return exp.verify_exp_response(req,native_bytes(PERMANSSON,response(req)))


class ExpControls(unittest.TestCase):
    def test_exact_zero_all_u16_boundaries(self):
        for n in (0,1,16,65535):
            req=request(terms=n);result=check(req)
            self.assertEqual(result["interval"],dict(lower="1",upper="1"))
            self.assertEqual(result["status"],"MATCHED_NUMERIC_ENCLOSURE")

    def test_independent_positive_sum_and_geometric_tail(self):
        for x in (Q(1,2),Q(1),Q(3,2),Q(2)):
            for n in range(3,8):
                with self.subTest(x=x,n=n):
                    out=check(request(str(x),terms=n))["interval"]
                    # Independent factorial/power calculation, not recurrence reuse.
                    s=sum((x**k/factorial(k) for k in range(n+1)),Q(0))
                    tail=x**(n+1)/factorial(n+1)/(1-x/(n+2))
                    self.assertEqual((Q(out["lower"]),Q(out["upper"])),(s,s+tail))
                    # The next eight positive terms must lie inside the prior upper bound.
                    further=sum((x**k/factorial(k) for k in range(n+9)),Q(0))
                    self.assertLess(further,s+tail)

    def test_negative_reciprocal_order(self):
        for x in ("1/2","1","2"):
            p=check(request(x,terms=5))["interval"];n=check(request("-"+x,terms=5))["interval"]
            self.assertEqual((Q(n["lower"]),Q(n["upper"])),(1/Q(p["upper"]),1/Q(p["lower"])))

    def test_coarse_negative_cutoff_not_positive_lower_bound(self):
        for x in ("-127","-128",str(exp.I128_MIN)):
            req=request(x,terms=0);raw=native_bytes(PERMANSSON,response(req));result=exp.verify_exp_response(req,raw)
            self.assertEqual(result["interval"],dict(lower="0",upper=str(Q(1,1<<126))))
            self.assertEqual(exp.compare_threshold(req,raw,"0")["relation"],"UNRESOLVED")
        self.assertEqual(response(request("-126",terms=0))["status"],"INVALID_DOMAIN")

    def test_strict_tail_ratio_and_u16_rejection(self):
        self.assertEqual(response(request("2",terms=0))["status"],"INVALID_DOMAIN")
        self.assertEqual(response(request("-2",terms=0))["status"],"INVALID_DOMAIN")
        self.assertEqual(response(request("3/2",terms=0))["interval"],dict(lower="1",upper="7"))
        for n in (-1,65536,True,"4"):
            with self.assertRaises(AppError):response(request(terms=n))
        self.assertEqual(response(request("7",terms=5))["status"],"INVALID_DOMAIN")

    def test_nonpoint_requires_both_endpoint_computations(self):
        out=check(request("-1","2",4))["interval"]
        self.assertEqual(out["lower"],check(request("-1",terms=4))["interval"]["lower"])
        self.assertEqual(out["upper"],check(request("2",terms=4))["interval"]["upper"])
        self.assertEqual(response(request("0","2",0))["status"],"INVALID_DOMAIN")
        self.assertEqual(response(request("-2","0",0))["status"],"INVALID_DOMAIN")
        with self.assertRaises(AppError):response(request("1","0"))

    def test_strict_threshold_and_nonvalue(self):
        req=request("0","1",4);raw=native_bytes(PERMANSSON,response(req))
        for threshold,relation in (("0","STRICTLY_ABOVE"),("1","UNRESOLVED"),("2","UNRESOLVED"),("3","STRICTLY_BELOW")):
            self.assertEqual(exp.compare_threshold(req,raw,threshold)["relation"],relation)
        req=request("2",terms=0);self.assertEqual(exp.compare_threshold(req,native_bytes(PERMANSSON,response(req)),"1")["relation"],"UNRESOLVED_NONVALUE")

    def test_overflow_is_nonvalue_and_malformed_input_is_rejected(self):
        req=request("1",terms=65535)
        out=check(req)
        self.assertEqual(out["response_status"],"OVERFLOW");self.assertIsNone(out["interval"])
        self.assertEqual(out["status"],"MATCHED_NONVALUE_RESPONSE")
        for bad in (str(exp.I128_MAX+1),str(exp.I128_MIN-1),"1/"+str(exp.I128_MAX+1),"2/4"):
            with self.assertRaises(AppError):response(request(bad))
        # Unreduced scaled numerator addition can overflow despite a fitting result.
        with self.assertRaises(exp.CapacityError):exp._add_sub(Q(exp.I128_MAX,2),Q(-exp.I128_MAX,3))
        self.assertEqual(Q(exp.I128_MAX,2)+Q(-exp.I128_MAX,3),Q(exp.I128_MAX,6))

    def test_wrong_input_provider_and_response_bytes(self):
        req=request("1");out=response(req);raw=native_bytes(PERMANSSON,out)
        with self.assertRaises(AppError):exp.verify_exp_response(request("2"),raw)
        for field in ("commit","tree","repository"):
            bad=deepcopy(req);bad["source"][field]="different"
            with self.assertRaises(AppError):response(bad)
        bad=deepcopy(req);bad["source"]["blobs"].pop("src/wide.rs")
        with self.assertRaises(AppError):response(bad)
        for candidate in (dict(out,status="OVERFLOW"),dict(out,interval={"lower":"0","upper":"3"}),dict(out,provider_execution_observed=True)):
            with self.assertRaises(AppError):exp.verify_exp_response(req,native_bytes(PERMANSSON,candidate))
        with self.assertRaises(AppError):exp.verify_exp_response(req,raw+b"\n")

    def test_no_proof_or_native_admission_and_source_registry(self):
        result=check(request("1"))
        for field in ("provider_execution_observed","origin_authenticated","proof_verified","native_admitted","ctmc_or_regime_certificate"):
            self.assertIs(result[field],False)
        manifest=json.loads((ROOT/"research/post_v201/compatibility/exp_correspondence.v2.json").read_text())
        self.assertEqual(manifest["source"],exp.selected_source())
        for field in ("native_response_normalizer_qualified","native_execution_observed","lean_correspondence_qualified","ctmc_or_regime_certificate"):
            self.assertIs(manifest[field],False)

if __name__=="__main__":unittest.main()
