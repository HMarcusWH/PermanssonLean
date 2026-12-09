"""Closed opt-in candidate tuples, separate from the historical active registry."""
from dataclasses import dataclass
import platform
import sys

from .errors import AppError

FORMAT = "Permansson.App.SuccessorCandidateRegistry.v2"
PLATFORMS = ("linux-x86_64-cpython-3.12", "linux-x86_64-cpython-3.13")


@dataclass(frozen=True)
class Profile:
    modes: tuple[str, ...]
    scope: str
    provider: str = "permansson_native"
    enforcement: str = "single_worker_no_fork"


PROFILES = {
    "equilibrium_transport": Profile(("exact_numeric", "receiving_source"), "finite_prefix_survival"),
    "history_quotient": Profile(("exact_numeric", "receiving_source"), "finite_labeled_history"),
    "ct_uniformization": Profile(("interval_numeric", "receiving_source"), "selected_common_clock_quantity"),
    "identified_model_set": Profile(("exact_numeric", "conditional_numeric", "receiving_source"), "declared_finite_model_family"),
    "theorem_evidence": Profile(("evidence_only",), "versioned_theorem_source_lookup"),
    "typed_exchange": Profile(("data_correspondence",), "exact_receiver_owned_wire_subject"),
    "scalar_exp": Profile(("interval_numeric",), "independent_validated_real_scalar_enclosure"),
    "source_lineage": Profile(("evidence_only",), "read_only_declared_source_rows"),
    "affine_outer_set": Profile(("exact_numeric", "receiving_source"), "bounded_real_affine_polytope"),
    "finite_belief": Profile(("exact_numeric", "receiving_source"), "finite_observe_first_policy_tree"),
    "benchmark": Profile(("exact_numeric",), "fixed_x1_and_four_ae_operations"),
    "native_r1_r5": Profile(("exact_numeric",), "fixed_receiver_owned_finite_graph"),
    "r6_marked_path": Profile(("exact_numeric", "receiving_source"), "complete_finite_state_marked_prefix_score"),
    "r7_clock_margin": Profile(("interval_numeric", "receiving_source"), "complete_finite_common_clock_absolute_margin"),
    "finite_law": Profile(("data_correspondence",), "finite_exact_mass_and_probability_law"),
    "observation_history": Profile(("exact_numeric",), "complete_finite_joint_observation_history_and_hidden_monitor"),
    "identification_assurance": Profile(("exact_numeric",), "finite_structural_identification_with_explicit_sampling_conditions"),
    "nonfinite_evidence": Profile(("evidence_only",), "pinned_nonfinite_theorem_and_premise_catalog"),
    "nonfinite_dirac": Profile(("receiving_source",), "constructed_real_dirac_first_moment_instance"),
    "composition_graph": Profile(("interval_numeric", "receiving_source"), "registered_r6_r7_actual_law_graph"),
}


def select(profile, mode):
    if type(profile) is not str or type(mode) is not str or profile not in PROFILES:
        raise AppError("CANDIDATE_PROFILE", "unknown versioned candidate tuple")
    result = PROFILES[profile]
    if mode not in result.modes:
        raise AppError("CANDIDATE_MODE", "mode is outside the registered tuple")
    return result


def platform_identity():
    return (platform.system().lower() + "-" + platform.machine() + "-" +
            sys.implementation.name + "-" + str(sys.version_info.major) + "." +
            str(sys.version_info.minor))


def require_worker_platform():
    import os
    name = platform_identity()
    if name not in PLATFORMS or not hasattr(os, "pidfd_open"):
        raise AppError("PLATFORM_UNQUALIFIED", "candidate requires the selected Linux single-worker platform")
    return name


def registry():
    return {
        "format": FORMAT,
        "entry_point": "python -m permansson_app.successor_candidate_v2",
        "platforms": list(PLATFORMS),
        "profiles": {key: {"modes": list(value.modes), "scope": value.scope,
                           "provider": value.provider, "enforcement": value.enforcement}
                     for key, value in sorted(PROFILES.items())},
        "active_registry_change": False,
        "production_qualified": False,
        "external_process_provider_admission": False,
        "qualifications": "REQUIRES_EXACT_ARTIFACT_AND_PLATFORM_EVIDENCE",
    }
