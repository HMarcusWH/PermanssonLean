# Successor application documentation

Start with a published example and pick the guide that fits your question.

| Task | Reading route |
| --- | --- |
| Run 0.4.1 | [Install](RESEARCH_040.md#get-the-application) → [change a target](RESEARCH_040.md#change-one-assumption) → [choose from 44 operations](RESEARCH_040.md#choose-a-calculation) |
| Run V2 without a checkout | [Install the wheel](../README.md#install-the-published-release) → [choose one of 47 examples](UNIFIED_INTEGRATION_V2.md#list-or-replay-the-packaged-examples) → [verify a receipt](UNIFIED_INTEGRATION_V2.md#evaluate-a-particular-request) |
| Explore the limits of an empirical claim | [Two models fit the same observations](identified-model-set.md#try-the-installed-example) → [data provenance](DOMAIN_IMPORTS.md) |
| Connect a calculation to Lean | [V2 receiving modules](UNIFIED_INTEGRATION_V2.md#receiving-modules) → [compiler observations](RELEASE_ACCEPTANCE.md#detached-receiving-source-compilation) |
| Use a compatible numeric command | [26-profile reference](CAPABILITY_SCOPES.md) → [numeric examples and bounds](EXAMPLES_AND_LIMITS.md) |
| Review source and execution evidence | [Implementation overview](IMPLEMENTATION_OVERVIEW.md) → [reviewer guide](REVIEWER_GUIDE.md) → [scoped evidence](EVIDENCE_AND_RECEIPTS.md) |
| Qualify an external native provider | [Native pipeline](NATIVE_PIPELINE_CANDIDATE.md) → [static supervisor scope](STATIC_SUPERVISOR_CANDIDATE.md) → [current operator handoff](https://github.com/HMarcusWH/PermanssonLean/blob/main/docs/operations/UNIFIED_INTEGRATION_HANDOFF.md) |
| Inspect a private delivery with additional qualification files | [Offline kit build, viewer and launcher](https://github.com/HMarcusWH/PermanssonLean/blob/main/tools/offline_evaluation/README.md) |
| Reproduce the November 2026 release | [Install 0.2.0](../README.md#historical-numeric-release-020) → [release record](RELEASE_ACCEPTANCE_0_2_0.md#released-versions) |

The V2 catalogue has 20 profiles, 47 literal cases and 30 profile/mode pairs.
The earlier [generalized dynamics module](GENERALIZED_DYNAMICS_CANDIDATE.md)
takes its own request format. Native C10/C11 remain separate from both the
26 numeric profiles and the external native-provider qualification route.

[Recheck a saved result](../README.md#recheck-a-saved-result) · [Reproduce an earlier release](../README.md#reproduce-an-earlier-release)

## Research operations in 0.4.1

- [First experiment and coarse-model certificates](RESEARCH_040.md)
- [Generated regimes and strategic dependence](RESEARCH_regimes.md)
- [Survival, switching and clocks](RESEARCH_survival.md)
- [Partial observation, filtering and identification](RESEARCH_observation.md)
- [Projection, transport and error bounds](RESEARCH_transport.md)
- [Incentives and mechanisms](RESEARCH_games.md)
- [Player exchange and marked histories](RESEARCH_multiagent.md)
- [Controls, menus and monitors](RESEARCH_control.md)

## Orientation

- [`RELEASE_ACCEPTANCE.md`](RELEASE_ACCEPTANCE.md) — native 0.4.1 scope, four installed routes, detached compiler observations and publication
- [`RELEASE_ACCEPTANCE_0_2_0.md`](RELEASE_ACCEPTANCE_0_2_0.md) — preserved 0.2.0 numeric release record

- [`PAPER2_MAPPING.md`](PAPER2_MAPPING.md) — all 26 profile reading routes into the reviewed v2.0.1 paper, with pinned publication and current-documentation links
- [`IMPLEMENTATION_OVERVIEW.md`](IMPLEMENTATION_OVERVIEW.md) — pipeline, package layout, bridges
- [`REVIEWER_GUIDE.md`](REVIEWER_GUIDE.md) — reproducing the evidence and reviewing one profile end to end
- [`CAPABILITY_SCOPES.md`](CAPABILITY_SCOPES.md) — every profile, its command, checker and Lean family
- [`EVIDENCE_AND_RECEIPTS.md`](EVIDENCE_AND_RECEIPTS.md) — receipt fields and the separate levels of evidence
- [`NATIVE_PROOF_REPLAY.md`](NATIVE_PROOF_REPLAY.md) — replaying Lean candidates on the pinned toolchain
- [`UNIFIED_INTEGRATION_V2.md`](UNIFIED_INTEGRATION_V2.md) — native setup, direct requests, catalogue runner and qualification
- [`GENERALIZED_DYNAMICS_CANDIDATE.md`](GENERALIZED_DYNAMICS_CANDIDATE.md) — earlier generalized request format and receiving APIs
- [`EXAMPLES_AND_LIMITS.md`](EXAMPLES_AND_LIMITS.md) — separate numeric/V2 example routes and numeric-profile limits
- [`ROADMAP.md`](ROADMAP.md) — preserved planning record and later bounded implementations
- [`ACCEPTANCE_STATUS.md`](ACCEPTANCE_STATUS.md) — November 1 release gates and source-bound bridge evidence
- [`ARCHITECTURE.md`](ARCHITECTURE.md) — trust boundary and deliberately limited scopes
- [`ACCEPTANCE.md`](ACCEPTANCE.md) — original numeric acceptance criteria; native release policy is separately versioned
- [`SEMANTIC_DIGEST_PROFILE.md`](SEMANTIC_DIGEST_PROFILE.md) — request identity hashing
- [`DOMAIN_IMPORTS.md`](DOMAIN_IMPORTS.md), [`FEDERATION_CONTRACT.md`](FEDERATION_CONTRACT.md) — envelopes for external data
- [Finite model-set effects and simultaneous coverage](identified-model-set.md)

## Numeric profiles

- [`NUMERIC_FOUNDATIONS.md`](NUMERIC_FOUNDATIONS.md) — kernels, LP certificates, survival, occupation, exit, menus, Bellman, safety, perturbation
- [`NUMERIC_ADAPTIVE.md`](NUMERIC_ADAPTIVE.md) — adaptive admitted-block control
- [`NUMERIC_ALGEBRA.md`](NUMERIC_ALGEBRA.md) — rational real-algebra witnesses
- [`NUMERIC_BELIEF_CONTROL.md`](NUMERIC_BELIEF_CONTROL.md) — one-step observation-conditioned control
- [`NUMERIC_CQ1.md`](NUMERIC_CQ1.md) — CQ-1 finite certificates and their transport
- [`NUMERIC_GRAMMAR_QUOTIENT.md`](NUMERIC_GRAMMAR_QUOTIENT.md) — patch grammars and typed quotients
- [`NUMERIC_METRIC.md`](NUMERIC_METRIC.md) — W1 contraction and invariant-law perturbation
- [`NUMERIC_MULTIAGENT.md`](NUMERIC_MULTIAGENT.md) — two-player protocols
- [`NUMERIC_MULTISTAGE_BELIEF.md`](NUMERIC_MULTISTAGE_BELIEF.md) — observation-history trees
- [`NUMERIC_PRIVATE_STAGE.md`](NUMERIC_PRIVATE_STAGE.md) — one-stage private-control robust value
- [`NUMERIC_RESIDENCE_NONLINEAR.md`](NUMERIC_RESIDENCE_NONLINEAR.md) — residence monitors and nonlinear objectives
- [`NUMERIC_RISK_OCCUPANCY.md`](NUMERIC_RISK_OCCUPANCY.md) — one-step risk occupancy and cap infeasibility
- [`NUMERIC_ROBUST_NATURE.md`](NUMERIC_ROBUST_NATURE.md) — rectangular versus committed nature

## Lean bridges

- [`LEAN_APPLICATION_BRIDGE_CANDIDATE.md`](LEAN_APPLICATION_BRIDGE_CANDIDATE.md) — numeric-family `lean-emit` / `lean-recheck` CLI and later bridge modules
- [`FINITE_WORLD_LEAN_REIFICATION_V1.md`](FINITE_WORLD_LEAN_REIFICATION_V1.md) — finite α/P/U input
- [`LP_CERTIFICATE_LEAN_BRIDGE.md`](LP_CERTIFICATE_LEAN_BRIDGE.md) — LP certificates
- [`CONTROL_TABLE_LEAN_BRIDGE.md`](CONTROL_TABLE_LEAN_BRIDGE.md) — Bellman control tables
- [`SAFETY_CORE_LEAN_BRIDGE.md`](SAFETY_CORE_LEAN_BRIDGE.md) — almost-sure safety core
- [`RESIDENCE_LEAN_BRIDGE.md`](RESIDENCE_LEAN_BRIDGE.md) — residence monitors
- [`MENU_LEAN_BRIDGE.md`](MENU_LEAN_BRIDGE.md) — frozen menus and killed-kernel survival
- [`OCCUPATION_LEAN_BRIDGE.md`](OCCUPATION_LEAN_BRIDGE.md) — recurrent-class occupation
- [`EXIT_LEAN_BRIDGE.md`](EXIT_LEAN_BRIDGE.md) — first-exit routing
- [`NONLINEAR_LEAN_BRIDGE.md`](NONLINEAR_LEAN_BRIDGE.md) — nonlinear classwise objectives
- [`PERTURBATION_LEAN_BRIDGE.md`](PERTURBATION_LEAN_BRIDGE.md) — finite-horizon TV perturbation
- [`QUOTIENT_LEAN_BRIDGE.md`](QUOTIENT_LEAN_BRIDGE.md) — typed quotients
- [`GRAMMAR_LEAN_BRIDGE.md`](GRAMMAR_LEAN_BRIDGE.md) — patch grammars
- [`ADAPTIVE_LEAN_BRIDGE.md`](ADAPTIVE_LEAN_BRIDGE.md) — adaptive admitted-block control
- [`FLOW_LEAN_BRIDGE.md`](FLOW_LEAN_BRIDGE.md) — one-step risk flow optimum
- [`RISK_INFEASIBILITY_LEAN_BRIDGE.md`](RISK_INFEASIBILITY_LEAN_BRIDGE.md) — risk-cap infeasibility
- [`ROBUST_LEAN_BRIDGE.md`](ROBUST_LEAN_BRIDGE.md) — rectangular robust nature
- [`PRIVATE_STAGE_LEAN_BRIDGE.md`](PRIVATE_STAGE_LEAN_BRIDGE.md) — private-stage saddles
- [`BELIEF_LEAN_BRIDGE.md`](BELIEF_LEAN_BRIDGE.md) — observe-then-act belief
- [`CQ1_LEAN_BRIDGE.md`](CQ1_LEAN_BRIDGE.md) — CQ-1 finite certificates
- [`CQ1_TRANSPORT_LEAN_BRIDGE.md`](CQ1_TRANSPORT_LEAN_BRIDGE.md) — CQ-1 certificate transport
- [`METRIC_LEAN_BRIDGE.md`](METRIC_LEAN_BRIDGE.md) — finite metric contraction
- [`ALGEBRA_LEAN_BRIDGE.md`](ALGEBRA_LEAN_BRIDGE.md) — rational algebra witnesses
- [`MULTIAGENT_LEAN_BRIDGE.md`](MULTIAGENT_LEAN_BRIDGE.md) — two-player protocols

- [Static supervisor candidate](STATIC_SUPERVISOR_CANDIDATE.md): bounded static ELF receiver implementation and real-kernel qualification harness; production admission remains disabled.
- [Native pipeline candidate](NATIVE_PIPELINE_CANDIDATE.md): registered native stages, immutable dynamic runtime, whole-run accounting and remaining platform qualification.
