"""Replay the literal positive/negative CT research and interval receiving probes."""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "apps/permansson/application-successor/src"))
from permansson_app.ct_contract import PROFILE
from permansson_app.engines.ct_interval import produce
from permansson_app.proof.ct_interval_emit import emit_endpoint

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DECLS = (
    "generator_isGenerator", "embedded_stochastic", "poissonized_stochastic",
    "poissonized_semigroup", "poisson_count_atom", "actual_eval_law",
    "actual_typed_endpoint", "typed_window_survival", "actual_typed_survival",
    "actual_finite_dimensional_law", "finite_dimensional_uniqueness", "visible_adapted", "recorded_action_row",
    "marked_clock_projection", "calendar_generator_derivative", "symmetric_endpoint_and_retention", "analytical_two_state", "actual_first_exit_destination",
    "exit_plus_survival", "expected_typed_killed_lifetime", "all_starts_invariance",
    "absorbing_expected_lifetime", "basin_closed_support", "never_exit_law", "finite_score_enclosure",
)
PROBE = """import PermanssonResearch.ContinuousTime.FiniteDimensional
import PermanssonResearch.ContinuousTime.ClockDiscriminators
import PermanssonResearch.ContinuousTime.ExitRouting
import PermanssonResearch.ContinuousTime.Persistence
import PermanssonResearch.ContinuousTime.ScoreEnclosure
open PermanssonResearch.ContinuousTime
open MeasureTheory
example (K : Matrix Bool Bool ℝ) (s t : ℝ) :
    transition K (s+t) = transition K s * transition K t := poissonized_semigroup K s t

example (c : ArrivalClock) :
    c.eval (fun n => n % 2) (c.arrival 1) = 0 ∧
    ¬ ∀ s ∈ Set.Icc 0 (c.arrival 1), c.eval (fun n => n % 2) s = 0 :=
  return_after_exit c

example (r : PositiveRate) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    uniformSequence {u | (clockOf r u).count t = n} = ENNReal.ofReal (weight (r.val*t) n) :=
  poisson_count_atom r n ht
"""
MUTANTS = {
    "WrongClockRate": """example (r : PositiveRate) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    uniformSequence {u | (clockOf r u).count t = n} = ENNReal.ofReal (weight (2*r.val*t) n) :=
  poisson_count_atom r n ht
""",
    "EndpointForRetention": """example (c : ArrivalClock) :
    ∀ s ∈ Set.Icc 0 (c.arrival 1), c.eval (fun n => n % 2) s = 0 :=
  (return_after_exit c).1
""",
    "RenormalizedKilledMass": """example {e x : ℝ} (he : 0 < e) (hx : 0 < x) :
    retained (leaking e) ({0} : Set (Fin 2)) x 0 = 1 :=
  positive_leak_is_not_closed he hx
""",
    "TimeDependentKernel": """example (r : PositiveRate)
    (M : ℝ → PermanssonLean.StrategicWorldModel Bool Bool Bool) :
    Measure ((ℕ → ℝ) × (ℕ → PermanssonLean.JointState Bool Bool)) :=
  clockSkeletonLaw M (Measure.dirac (true, false))
""",
    "Nonstochastic": """example : Stochastic (0 : Matrix Bool Bool ℝ) := Stochastic.one
""",
}


def run(launcher, directory, name, source, success, declarations=()):
    path = directory / (name + ".lean")
    path.write_text(source, encoding="utf-8")
    result = subprocess.run([*launcher, str(path)], cwd=ROOT, text=True, capture_output=True,
                            timeout=300, env=os.environ.copy())
    log = result.stdout + result.stderr
    if success:
        if result.returncode or "sorryAx" in log:
            raise RuntimeError(f"{name} failed\n{log}")
        for decl in declarations:
            match = re.search(r"'(?:[^']*\.)?" + re.escape(decl) + r"' depends on axioms: \[([^\]]*)\]", log)
            if not match or not {s.strip() for s in match[1].split(",")} <= AXIOMS:
                raise RuntimeError(f"{name}: missing or unexpected axiom report for {decl}\n{log}")
    else:
        expected_line = len(source.rstrip().splitlines())
        diagnostic = re.compile(re.escape(str(path)) + rf":{expected_line}:\d+: error: (?:Type mismatch|Application type mismatch)")
        all_errors = re.findall(r"^.*?:\d+:\d+: error:", log, re.MULTILINE)
        if result.returncode == 0 or len(all_errors) != 1 or not diagnostic.search(log):
            raise RuntimeError(f"{name}: expected one receiver type mismatch at line {expected_line}\n{log}")


def check_receivers(binary=None):
    launcher = [binary, "-j1"] if binary else ["lake", "env", "lean", "-j1"]
    ver = subprocess.check_output([*launcher[:-1], "--version"], cwd=ROOT, text=True)
    pin = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {pin}," not in ver:
        raise RuntimeError(f"expected Lean {pin}, got {ver}")
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        reports = "".join(f"#print axioms {n}\n" for n in DECLS)
        run(launcher, tmp, "ProviderProbe", PROBE + reports, True, DECLS)
        for name, mutant in MUTANTS.items():
            run(launcher, tmp, name, PROBE + mutant, False)
        for kind, scores in (("endpoint", ["1", "0"]), ("signed_endpoint", ["-2", "1"])):
            req = dict(profile=PROFILE, quantity=kind, clock_rate="1", time="1", order=2,
                       threshold="1/2", kernel=[["0", "1"], ["1", "0"]], initial=["1", "0"], score=scores)
            if kind == "signed_endpoint":
                req["score_bound"] = "2"
            receipt = produce(req)
            source = emit_endpoint(req, receipt)
            run(launcher, tmp, "Received" + kind, source, True, ("endpoint_bound",))
            # Reuse the compiled evidence at a false literal lower threshold.
            scope = re.search(r"^namespace (PermanssonCT_[0-9a-f]+)$", source, re.MULTILINE)[1]
            product = re.search(r"≤ (expectation p \(transition K [^\n]+? g) ∧", source)[1]
            mutant = source + f"\nopen {scope}\nexample : (3 : ℝ) ≤ {product} :=\n  {scope}.endpoint_bound.1\n"
            run(launcher, tmp, "WrongBound" + kind, mutant, False)
    print("CT receiving probes passed: three positives and seven rejected mutations")


class TestCTReceiving(unittest.TestCase):
    def test_ct_marginal_path_and_signed_interval_receivers(self):
        check_receivers(os.environ.get("PERMANSSON_PAPER_LEAN") or os.environ.get("PERMANSSON_X1_LEAN"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", help="pinned Lean in a preconfigured project environment; default uses Lake")
    check_receivers(parser.parse_args().lean)
