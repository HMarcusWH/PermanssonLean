"""M-05 independent finite exact-rational checks, not a Lean proof substitute."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
import subprocess
import unittest

from test_a04_actual_four_process import check_exact_additive_root, check_research_root

ROOT = Path(__file__).resolve().parents[2]
FIXTURE = Path(__file__).with_name("m02_reactive_marked_fixture.json")
BASE = "91325b2574f788f9c039596d4f7278acef4d1803"
BASE_TREE = "67a52bf1455a14d28c14dd9715ede647c03c4c6a"
BASE_ROOT_BLOB = "56821cc93d4b32394f5fec58939780a6c761f91f"
BITS = (0, 1)
MARKS = tuple(product(BITS, repeat=2))


def validate_subject(f):
    required = {
        "format": "Permansson.M05.ReactiveMarkedFixture.v1",
        "scope": "NEUTRAL_FINITE_FIXED_BOOLEAN_MECHANISM",
        "treated_actions": [0,1], "initial_keys": [0,1],
        "sampled_actions": [0,1], "sampled_action_mass": ["1/2","1/2"],
        "history_order": ["treated_action","sampled_action","next_key"],
        "update": "sampled_action_xor_treated_action", "physical": "unit",
        "initial_mark": "absent", "horizons": [0,1,2,3,4],
    }
    if any(f.get(k) != v for k,v in required.items()):
        raise ValueError("wrong frozen subject")


def enumerate_trace(a, old, n, *, use_old_key=False, ignore_treated=False):
    """Enumerate actual chronology with one sampled bit per transition."""
    marked, keys = defaultdict(Q), defaultdict(Q)
    for choices in product(BITS, repeat=n):
        start = old
        weight = Q(1)
        record = []
        states = [start]
        for b in choices:
            weight *= Q(1,2)
            k = b ^ (0 if ignore_treated else a)
            record.append((b,start if use_old_key else k))
            states.append(k)
            start = k
        marked[tuple(record)] += weight
        keys[tuple(states)] += weight
    return dict(marked), dict(keys)


def ref_atom(a, word):
    return Q(1,2)**len(word) if all(k == b ^ a for b,k in word) else Q(0)


def exact_tv(mu, nu):
    return sum(abs(mu.get(k,Q(0))-nu.get(k,Q(0))) for k in set(mu)|set(nu))/2


def report(f):
    validate_subject(f)
    count, positive, checks = [],[],0
    for n in f["horizons"]:
        all_words=list(product(MARKS, repeat=n))
        count.append(len(all_words))
        for a in BITS:
            for old in BITS:
                marked,keys=enumerate_trace(a,old,n)
                if sum(marked.values()) != 1 or sum(keys.values()) != 1:
                    raise ValueError("not a probability law")
                for w in all_words:
                    checks += 1
                    if marked.get(w,Q(0)) != ref_atom(a,w):
                        raise ValueError("actual/reference marked atom mismatch")
                expected_keys={(old,)+w:Q(1,2)**n for w in product(BITS, repeat=n)}
                if keys != expected_keys:
                    raise ValueError("wrong initial key or unmarked full prefix")
        positive.append(2**n)
    mu,_=enumerate_trace(0,0,1)
    nu,_=enumerate_trace(1,0,1)
    diagonal=[sum(v for w,v in law.items() if w[0][0]==w[0][1]) for law in (mu,nu)]
    _,km=enumerate_trace(0,0,4)
    _,kn=enumerate_trace(1,0,4)
    # Strictness fails at identical own old key and sampled own action.
    strict=all((b ^ 0) == (b ^ 1) for b in BITS)
    return {"prefix_atoms_per_protocol_start":count,"positive_atoms_per_protocol_start":positive,
            "total_prefix_atoms":checks,"diagonal":diagonal,"marked_tv":exact_tv(mu,nu),
            "unmarked_tv":exact_tv(km,kn),"strict":strict}


class ReactiveMarkedArithmetic(unittest.TestCase):
    def setUp(self):
        self.f=json.loads(FIXTURE.read_bytes())

    def test_all_1364_prefix_atoms(self):
        self.assertEqual(report(self.f),self.f["expected"])

    def test_empty_prefix_and_initial_key(self):
        for a,old in product(BITS,repeat=2):
            marked,keys=enumerate_trace(a,old,0)
            self.assertEqual(marked,{():Q(1)})
            self.assertEqual(keys,{(old,):Q(1)})

    def test_full_key_prefixes_equal_and_marked_separate(self):
        for old in BITS:
            for n in range(1,5):
                m,k=enumerate_trace(0,old,n)
                mt,kt=enumerate_trace(1,old,n)
                self.assertEqual(k,kt)
                self.assertEqual(exact_tv(m,mt),1)
                self.assertEqual(exact_tv(k,kt),0)

    def test_old_key_chronology_mutation(self):
        for a in BITS:
            m,_=enumerate_trace(a,0,1)
            bad,_=enumerate_trace(a,0,1,use_old_key=True)
            self.assertEqual(sum(v for w,v in m.items() if w[0][1]==1),Q(1,2))
            self.assertEqual(sum(v for w,v in bad.items() if w[0][1]==1),0)
            self.assertNotEqual(m,bad)

    def test_changed_mechanism_and_resampled_action(self):
        m,_=enumerate_trace(1,0,1)
        bad,_=enumerate_trace(1,0,1,ignore_treated=True)
        self.assertNotEqual(m,bad)
        resampled={((b,k),):Q(1,4) for b,k in MARKS}
        self.assertNotEqual(m,resampled)
        self.assertEqual(exact_tv(m,resampled),Q(1,2))

    def test_reject_subject_changes(self):
        for k,v in [("initial_mark","sampled"),("update","sampled_action"),
                    ("history_order",["treated_action","next_key","sampled_action"]),
                    ("sampled_action_mass",["1","0"]),("horizons",[1,2,3,4])]:
            f=dict(self.f); f[k]=v
            with self.assertRaises(ValueError):
                report(f)

    def test_expected_values_not_inputs(self):
        f=dict(self.f); f["expected"]={"marked_tv":0}
        self.assertEqual(report(f)["marked_tv"],1)
        self.assertNotEqual(report(f),f["expected"])

    def test_exact_additive_root(self):
        def git(*args):
            return subprocess.check_output(
                ["git","--no-replace-objects","-C",str(ROOT),*args],timeout=60)
        def paths(rev):
            raw=git("ls-tree","-r","-z","--name-only",rev,"--","PermanssonResearch/")
            return {p.decode("utf-8","strict") for p in raw.split(b"\0") if p.endswith(b".lean")}
        self.assertEqual(git("rev-parse",BASE+"^{tree}").strip(),BASE_TREE.encode("ascii"))
        git("merge-base","--is-ancestor",BASE,"HEAD")
        self.assertEqual(git("rev-parse",BASE+":PermanssonResearch.lean").strip(),BASE_ROOT_BLOB.encode("ascii"))
        predecessor=git("show",BASE+":PermanssonResearch.lean")
        source=(ROOT/"PermanssonResearch.lean").read_bytes()
        self.assertEqual(source,git("show","HEAD:PermanssonResearch.lean"))
        old,current=paths(BASE),paths("HEAD")
        self.assertTrue(old <= current)
        imports={("import "+p.removesuffix(".lean").replace("/",".")+"\n").encode()
                 for p in current-old}
        self.assertGreaterEqual(len(imports),3)
        self.assertEqual(check_exact_additive_root(source,predecessor,imports),len(imports))
        self.assertEqual(check_research_root(source.decode(),{p.removesuffix(".lean").replace("/",".") for p in current}),len(current))
        first=b"import PermanssonResearch.MultiAgent.ReactiveMarkedHistoryRows\n"
        self.assertIn(first,imports)
        with self.assertRaisesRegex(ValueError,"predecessor root differs"):
            check_exact_additive_root(source.replace(first,b"\n"+first,1),predecessor,imports)


if __name__ == "__main__":
    unittest.main()
