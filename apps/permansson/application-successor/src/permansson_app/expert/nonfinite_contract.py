"""Receiver-generated first-moment theorem instances on the real Borel space."""
from dataclasses import dataclass
from hashlib import sha256

from ..errors import AppError
from ..identity import canonical_bytes

FORMAT = "Permansson.App.RealDiracFirstMoment.v1"
CAPABILITY = "expert.real_dirac_first_moment.evidence.v1"
MODULE = "PermanssonResearch.Probability.FirstMomentDualAttainment"
DECLARATION = "PermanssonEvidence.instanceProof"
DUALITY = "firstMoment_couplingW1_eq_dual_supremum"
ATTAINMENT = "FirstMomentAttainment.firstMoment_exists_optimal_potential"


@dataclass(frozen=True)
class Instance:
    subject_sha256: str
    theorem_type: str
    source: str
    mutant: str
    theorem: str


def instance(request):
    keys = {"format", "theorem", "left_dirac_atom", "right_dirac_atom", "anchor"}
    if type(request) is not dict or set(request) != keys or request["format"] != FORMAT:
        raise AppError("EXPERT_REQUEST", "expected an exact real Dirac first-moment instance")
    if request["theorem"] not in (DUALITY, ATTAINMENT):
        raise AppError("EXPERT_THEOREM", "unsupported nonfinite theorem")
    values = [request[k] for k in ("left_dirac_atom", "right_dirac_atom", "anchor")]
    if any(type(v) is not int or abs(v) > 1000000 for v in values):
        raise AppError("EXPERT_MODEL", "atoms and anchor must be bounded integers")
    a, b, anchor = (f"({v} : ℝ)" for v in values)
    mu, nu = f"(Measure.dirac {a})", f"(Measure.dirac {b})"
    if request["theorem"] == DUALITY:
        goal = f"couplingW1 {mu} {nu} = sSup (krDualValues {mu} {nu})"
    else:
        goal = (f"∃ f : ℝ → ℝ, f ∈ normalizedPotentials {anchor} ∧ Integrable f {mu} ∧ "
                f"Integrable f {nu} ∧ signedDual {mu} {nu} f = couplingW1 {mu} {nu}")
    theorem = "PermanssonResearch.Probability." + request["theorem"]
    prelude = (f"import {MODULE}\nopen MeasureTheory PermanssonResearch.Probability "
               "PermanssonResearch.Probability.FirstMomentAttainment\n"
               "set_option autoImplicit false\nnamespace PermanssonEvidence\n")
    body = (f"  exact {theorem} {mu} {nu} {anchor}\n"
            "    (integrable_dirac (by simp)) (integrable_dirac (by simp))\n")
    source = prelude + f"theorem instanceProof : {goal} := by\n" + body
    # Substitute the conclusion only; all imports, premises and proof terms remain identical.
    mutant = prelude + "theorem instanceProof : False := by\n" + body + "end PermanssonEvidence\n"
    source += "end PermanssonEvidence\n"
    return Instance(sha256(canonical_bytes(request)).hexdigest(), goal, source, mutant, theorem)
