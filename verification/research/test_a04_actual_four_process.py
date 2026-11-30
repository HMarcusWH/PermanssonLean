"""Independent exact arithmetic; no substitute for the actual Lean path law."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
import re
import unittest

FIXTURE = Path(__file__).with_name("a04_four_process_fixture.json")
ROOT = Path(__file__).resolve().parents[2]
ROOT_DOC = "\n/-!\n# PermanssonResearch\n"
ROOT_DOC_END = "\n-/"


def check_research_root(source, expected):
    """Preflight for the repository's import-only root followed by module docs.

    This is a structural check of the actual root layout, not a Lean parser
    or a substitute for the compiler/import-coverage workflow.
    """
    parts = source.split(ROOT_DOC)
    if len(parts) != 2:
        raise ValueError("research root documentation boundary")
    header, doc = parts
    end = doc.split(ROOT_DOC_END)
    if len(end) != 2:
        raise ValueError("research root documentation terminator")
    tail = end[1]
    if any(re.match(r"^\s*import(?:\s|$)", line) for line in tail.splitlines()):
        raise ValueError("import after module documentation")
    if tail.strip():
        raise ValueError("unexpected command after module documentation")
    imports = []
    for line in header.splitlines():
        if not line.strip():
            continue
        match = re.fullmatch(r"import ([^\s]+)", line)
        if match is None:
            raise ValueError("non-import in research header")
        imports.append(match.group(1))
    if len(imports) != len(set(imports)):
        raise ValueError("duplicate imports")
    found = {name for name in imports if name.startswith("PermanssonResearch.")}
    if found != set(expected):
        raise ValueError("direct research import inventory mismatch")
    return len(found)


def reconstruct(f):
    # The two action choices are common across models; only U differs.
    if f["format"] != "Permansson.M04.FourProcessFixture.v1":
        raise ValueError("wrong fixture version")
    if f["phase"] != [0,2] or f["world"] != [0,1] or f["actions"] != ["reset0","trigger"]:
        raise ValueError("wrong state/action domain")
    if f["metric"] != "product_max" or f["comparison"] != [[0,0],[2,1]]:
        raise ValueError("wrong frozen metric/comparison")
    if f["order"] != ["M","J(M)","Mt","Jt(Mt)"] or f["fallback"] != 0:
        raise ValueError("wrong chronology or fallback")
    if f["primitives"] != {"baseline":"reset0","intervention":"trigger","world_reset":0,
            "world_trigger":"old_phase/2","original_update_reset":0,"original_update_trigger":2,
            "perturbed_update_reset":0,"perturbed_update_trigger":"old_phase"}:
        raise ValueError("wrong frozen primitive")
    states = list(product(f["phase"], f["world"]))
    maps = []
    for perturbed, trigger in [(False,False),(False,True),(True,False),(True,True)]:
        row = {}
        for s,x in states:
            xp = Q(s,2) if trigger else Q(0)
            sp = (s if perturbed else 2) if trigger else 0
            row[(s,x)] = (sp,xp)
            if row[(s,x)] not in states:
                raise ValueError("row outside state space")
        maps.append(row)
    return states,maps


def dist(y,z):
    return max(abs(y[0]-z[0]),abs(y[1]-z[1]))


def terminal(row,y):
    # Finite bound is exact for this fixture; check absorption independently.
    for _ in range(len(row)):
        if row[y] == y:
            return y
        y = row[y]
    raise ValueError("not eventually fixed")


def report(f):
    states,maps = reconstruct(f)
    rows = [[[int(v) for v in m[y]] for m in maps] for y in states]
    # Expand all rows as full atom tables, check nonnegativity and unit mass.
    atoms = [[[Q(m[y] == z) for z in states] for y in states] for m in maps]
    if any(sum(r) != 1 or any(v < 0 for v in r) for a in atoms for r in a):
        raise ValueError("invalid stochastic row")
    values = [[int(terminal(m,tuple(y))[1]) for m in maps] for y in f["comparison"]]
    margins = [min(abs(v[i]-v[i+1]) for v in values) for i in [0,2]]
    fixed = [sum(m[y] == y for y in states) for m in maps]
    factors = [max(Q(dist(m[y],m[z]),dist(y,z)) for y in states for z in states if y != z)
               for m in maps]
    defects = [max(dist(maps[i][y],maps[i+2][y]) for y in states) for i in [0,1]]
    bound = sum(Q(d)/(1-factors[i]) for d,i in zip(defects,[0,1]))
    return {"rows":rows,"values":values,"margins":margins,"fixed_counts":fixed,
            "contraction":[str(v) for v in factors],"defects":defects,"bound":int(bound)}


class A04Arithmetic(unittest.TestCase):
    def setUp(self):
        self.f = json.loads(FIXTURE.read_bytes())

    def test_all_rows_and_exact_values(self):
        self.assertEqual(report(self.f),self.f["expected"])

    def test_actual_surrogate_failure(self):
        states,maps = reconstruct(self.f)
        self.assertEqual(maps[3][(2,1)],(2,1))
        self.assertEqual(maps[3][(0,0)],(0,0))
        self.assertEqual(terminal(maps[3],(0,0))[1],0)
        self.assertEqual(terminal(maps[3],(2,1))[1],1)

    def test_all_original_starts(self):
        states,maps = reconstruct(self.f)
        for y in states:
            self.assertEqual(terminal(maps[0],y),(0,0))
            self.assertEqual(terminal(maps[1],y),(2,1))
            self.assertEqual(terminal(maps[2],y),(0,0))

    def test_no_strict_fourth_contraction(self):
        _,maps = reconstruct(self.f)
        self.assertEqual(dist(maps[3][(0,0)],maps[3][(2,1)]),dist((0,0),(2,1)))

    def test_bound_not_violated(self):
        r = report(self.f)
        self.assertEqual(abs(r["margins"][1]-r["margins"][0]),1)
        self.assertLessEqual(1,r["bound"])

    def test_original_plan_boolean_fixture(self):
        ys=list(product([0,1],repeat=2))
        def old(p,a,y):
            s,x=y
            if not a:
                return (0,0)
            return (0 if p else 1,1 if s else x)
        # Original proposed fixture: retention of x at s=0 blocks strict contraction.
        self.assertEqual(dist(old(False,True,(0,0)),old(False,True,(0,1))),1)
        self.assertEqual(terminal({y:old(True,True,y) for y in ys},(0,0)),(0,0))
        self.assertEqual(terminal({y:old(True,True,y) for y in ys},(0,1)),(0,1))

    def test_reject_incomplete_or_changed_subject(self):
        for key,value in [("comparison",[[0,0]]),("metric","unscaled"),("fallback",1),
                          ("order",["M","Mt","J(M)","Jt(Mt)"])]:
            f=dict(self.f); f[key]=value
            with self.assertRaises(ValueError):
                report(f)
        f=dict(self.f); f["primitives"]=dict(self.f["primitives"],world_trigger="old_world")
        with self.assertRaises(ValueError):
            report(f)

    def test_research_root_import_header(self):
        source = (ROOT / "PermanssonResearch.lean").read_text(encoding="utf-8")
        expected = {".".join(p.relative_to(ROOT).with_suffix("").parts)
                    for p in (ROOT / "PermanssonResearch").rglob("*.lean")}
        self.assertTrue(expected)
        self.assertEqual(check_research_root(source, expected), len(expected))
        first = "import PermanssonResearch.Perturbation.FourProcessFactorizationModel\n"
        self.assertEqual(source.count(first), 1)
        removed = source.replace(first, "", 1)
        mutations = [
            ("misplaced", removed + "\n" + first, "import after module documentation"),
            ("missing", removed, "direct research import inventory mismatch"),
            ("duplicate", source.replace(first, first + first, 1), "duplicate imports"),
            ("foreign", source.replace(first, "import PermanssonResearch.NonexistentM04\n", 1),
             "direct research import inventory mismatch"),
            ("non_import", source.replace(first, "def unexpected := 0\n" + first, 1),
             "non-import in research header"),
            ("unterminated_doc", source.replace(ROOT_DOC_END, "", 1),
             "research root documentation terminator"),
        ]
        for label, mutated, diagnostic in mutations:
            with self.subTest(label=label), self.assertRaisesRegex(ValueError, diagnostic):
                check_research_root(mutated, expected)

    def test_expected_values_are_not_inputs(self):
        f=dict(self.f); f["expected"]={"margins":[1,1]}
        self.assertEqual(report(f)["margins"],[1,0])
        self.assertNotEqual(report(f),f["expected"])


if __name__ == "__main__":
    unittest.main()
