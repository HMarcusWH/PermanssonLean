# Reading the mathematical paper closures

[Current research index](../../docs/research/README.md) · [Verification scope guides](../../verification/research/README.md#mathematical-scope-guides) ·
[Current integration map](../../docs/UNIFIED_INTEGRATION.md) · [Replay runbook](../../docs/operations/UNIFIED_INTEGRATION_HANDOFF.md)

## Current navigation and historical boundaries

The [original implementation notes and build recipe](README.md) and the
[original acceptance evidence guide](ACCEPTANCE_EVIDENCE_GUIDE.md) describe
their own paper-closure checkpoints. The supplied `spec/` subtree and old evidence are
preserved. Their `NOT_LEAN_VERIFIED`, pending-review and pre-merge statements
must be read at the named checkpoint. A later source build does not rewrite
that history. For a new candidate, use the current replay runbook and retain
new source-bound reports separately.

| Reading task | Route |
| --- | --- |
| Original supplied requirements and authority | [Specification entry](spec/README.md), [source register](spec/SOURCE_REGISTER.md), [original input atlas](spec/sources/input_atlas.md), [assembled specification](spec/MATHEMATICAL_BUILD_SPEC.md) and [PDF](spec/MATHEMATICAL_BUILD_SPEC.pdf) |
| Inspect the thirteen source chapters | [Scope](spec/chapters/00_scope.md), [X1](spec/chapters/01_x1.md), [strategies](spec/chapters/02_strategies.md), [autonomy](spec/chapters/03_autonomy.md), [robustness](spec/chapters/04_robustness.md), [long run](spec/chapters/05_long_run.md), [solver](spec/chapters/06_solver.md), [stationary families](spec/chapters/07_stationary_families.md), [grammar and economic witness](spec/chapters/08_grammar_economic.md), [specialized theory](spec/chapters/09_specialized.md), [build acceptance](spec/chapters/10_build_acceptance.md), [coverage](spec/chapters/11_coverage.md), [exact appendix](spec/chapters/12_exact_appendix.md) |
| Read source review boundaries | [Selected mathematical scope](SELECTED_SCOPE_REVIEW.md), [A3/strategy/path scope](A3_STRATEGY_Q_SELECTED_SCOPE_REVIEW.md), [solver and stationary scope](SOLVER_SELECTED_SCOPE_REVIEW.md), [measurable natural clocks](MEASURABLE_NAT_CLOCK_SCOPE.md) |
| Interpret saved 45-case evidence | [Original acceptance guide](ACCEPTANCE_EVIDENCE_GUIDE.md), [ledger](acceptance_evidence.md), [machine-readable ledger](acceptance_evidence.json) and [detached replay instructions](#detached-acceptance-evidence) |
| Follow later dated closure stages | [Post-PR #102](post_merge_102/README.md), [post-PR #112](post_merge_112/README.md), [current research history](../../docs/research/README.md) |
| Revisit inherited publication boundaries | [Candidate corrections](../../docs/paper2/CANDIDATE_CORRECTIONS.md), [semantic review](../../docs/operations/PUBLICATION_SEMANTIC_REVIEW_V2.md), [novelty comparisons](../novelty/README.md) |

The broader atlas target, a selected theorem, its local compiler evidence and
independent acceptance are different objects. The current historical export
selects 45 original plus 11 later cases and 259 declarations; it does not turn
the original 42-target atlas into 42 completed general claims. See the
[historical review intake](../../docs/operations/HISTORICAL_CASE_REVIEW_V2.md)
for genuine merged-source context and reviewer decisions.

## Detached acceptance evidence

The [original build recipe](README.md) and [acceptance guide](ACCEPTANCE_EVIDENCE_GUIDE.md)
are preserved as published. Some historical commands write local diagnostic
logs or the tracked acceptance ledger. Do not replay that whole list after
freezing a candidate. For the current full replay, follow the
[operator runbook](../../docs/operations/UNIFIED_INTEGRATION_HANDOFF.md) and
[current verification guide](../../verification/research/README.md). The
historical command list does not call for a dependency update.

The [saved ledger](acceptance_evidence.md) is historical evidence. For a new local observation, first
prepare the pinned Lean research build and select the source, then write fresh
results outside the tracked evidence directory:

```bash
EVIDENCE=$(mktemp -d /tmp/permansson-paper-closures.XXXXXX)
python -B verification/research/paper_closure_acceptance_evidence.py \
  --refresh --output-dir "$EVIDENCE/report"
```

Record the source identity and command with this detached report. The default
output directory is the published ledger directory; using `--refresh` there
would change tracked evidence. Any deliberately reviewed tracked regeneration
belongs before the final source commit and freeze, not in a replay of H. The
current full historical export and independent case intake use the separate
[operator runbook](../../docs/operations/UNIFIED_INTEGRATION_HANDOFF.md#compatibility-review-and-publication).

The [generator](../../verification/research/paper_closure_acceptance_evidence.py)
can produce a valid partial ledger and exit successfully. Check each case:
`LOCAL_EVIDENCE_COMPLETE` records only its listed local evidence, while
`PARTIAL` identifies missing execution or binding. The [original acceptance
guide](ACCEPTANCE_EVIDENCE_GUIDE.md) explains the separate theorem, mutation,
exact calculation and interface evidence categories.

The preserved [local combined build](local_integration_build.json) records
4,456 successful jobs for the original core and 628-module research root at
its historical source snapshot. It does not establish a new candidate's
PR-head, synthetic-merge or merged-main checks.

## Dated closure records and reconciliations

These records preserve the claim, implementation and evidence available at their
named stage. Their pending, draft and pre-merge instructions are historical
records, not new authorization requirements. The supplied [agent build directive](spec/AGENT_BUILD_DIRECTIVE.md)
is part of the frozen original specification; use the current replay runbook
for a new execution rather than treating that directive as current status.

### Work following PR #79

| Record | Scope recorded |
| --- | --- |
| [A2-P02 next-build specification](post_merge_79/A2_P02_BUILD_SPEC.md) | Exact proposed build obligations |
| [NEXT-03 part 1](post_merge_79/NEXT03_PART1_ACCEPTANCE.md) | Selected concrete semantic adversaries |
| [F-01 asymmetric common component](post_merge_79/NEXT03_F01_ASYMMETRIC_COMMON.md) | Actual asymmetric player swap |
| [M-02 marked coupling](post_merge_79/NEXT03_M02_MARKED_COUPLING.md) | Marked versus unmarked law correspondence |
| [F-05 finite SCM](post_merge_79/NEXT03_PART2_F05.md) | Finite positive-support structural causal model |
| [Q-03 dependent history](post_merge_79/NEXT03_Q03_DEPENDENT_HISTORY_SCOPE.md) | Conditional three-stage history saturation |
| [X-04 tied domain](post_merge_79/NEXT03_X04_TIED_DOMAIN.md) | Tied X1 comparison starts |
| [Discounted output](post_merge_79/NEXT04_DISCOUNTED_OUTPUT_SCOPE.md) | Actual-law discounted projected outputs |
| [Finite adversaries](post_merge_79/NEXT04_FINITE_ADVERSARIES.md) | Time-varying projected-history arithmetic |
| [Nonstationary transport](post_merge_79/NEXT04_NONSTATIONARY_SCOPE.md) | Fine/coarse common-history transport |
| [Measurable two-player interface](post_merge_79/NEXT05_MEASURABLE_TWO_SCOPE.md) | Arbitrary measurable coordinates in the selected interface |
| [B-01 overlap](post_merge_79/NEXT06_B01_OVERLAP.md) | Boolean overlap proof fixture |
| [D-05 chronology](post_merge_79/NEXT06_D05_CHRONOLOGICAL_SCOPE.md) | Actual two-stage path-law separation |
| [D-06 reachable beliefs](post_merge_79/NEXT06_D06_REACHABLE_BELIEF_SCOPE.md) | Two reachable histories from one fixed initial law |
| [D-08 joint-only block](post_merge_79/NEXT06_D08_JOINT_ONLY_SCOPE.md) | Joint-only Boolean-block criterion |
| [D-09 nonlinear boundary](post_merge_79/NEXT06_D09_NONLINEAR_BOUNDARY.md) | Constructed nonlinear policy boundary |
| [Local order](post_merge_79/NEXT06_LOCAL_ORDER_SCOPE.md) | Non-global B-02 order fixture |

### Work following PR #102 and PR #112

Read these with the [post-#102 overview](post_merge_102/README.md) and
[post-#112 snapshot](post_merge_112/README.md); the scopes and versions remain
separate even where their topic names overlap.

| Record | Scope recorded |
| --- | --- |
| [Original margin, wave 1](post_merge_102/NEXT04_ORIGINAL_MARGIN_SCOPE.md) | First canonical source bridge |
| [Original margin, v2](post_merge_102/NEXT04_ORIGINAL_MARGIN_V2_SCOPE.md) | Discount property and original B1 margin |
| [Measurable full recovery](post_merge_102/NEXT05_FULL_RECOVERY_SCOPE.md) | Two-player update and full induced-kernel bridge |
| [Full recovery, v2](post_merge_102/NEXT05_FULL_RECOVERY_V2_SCOPE.md) | Subsequent selected candidate implementation |
| [Full margin, v2](post_merge_102/NEXT05_FULL_MARGIN_V2_SCOPE.md) | Full-path original-margin matched-protocol adapter |
| [Canonical occupation](post_merge_102/NEXT06_CANONICAL_OCCUPATION_SCOPE.md) | Native phase-model implementation |
| [Entire-path residual](post_merge_102/NEXT06_NATIVE_PATHLAW_RESIDUAL.md) | Original entire-path supplement and remaining scope |
| [Native policy, v2](post_merge_102/NEXT06_NATIVE_POLICY_V2_SCOPE.md) | Nonlinear native policy-class analysis |
| [21 October pre-merge packet](post_merge_112/PREMERGE_REVIEW_PACKET_2026-10-21.md) | PR #113 reviewer packet as issued before that merge |
| [Q-05 nonidentity witness](post_merge_112/Q05_NONIDENTITY_SOURCE_SCOPE.md) | Exact numerical candidate |
| [Acceptance obligation queue](post_merge_112/acceptance_obligations_report.md) | Original PR #113 acceptance work queue |

### Reconciliations after reviewed v2.0.1

| Record | Scope recorded |
| --- | --- |
| [Finite KR](post_v201/A01_FINITE_KR_RECONCILIATION.md) | M-07/original A-01 finite attainment and complementary equality |
| [Abstract KR](post_v201/A01_ABSTRACT_KR_RECONCILIATION.md) | M-08a/c first-moment dual attainment and conditional abstract equality |
| [Primal attainment](post_v201/A01_PRIMAL_ATTAINMENT_RECONCILIATION.md) | A-01/M-08b candidate |
| [Four-process comparison](post_v201/A04_RECONCILIATION.md) | M-04/original A-04 candidate |
| [Gram degeneracy](post_v201/E05_RECONCILIATION.md) | M-02/E-05 exact degeneracy |
| [Endogenous clocks](post_v201/F02_RECONCILIATION.md) | M-03/F-02 deterministic reconciliation and finite clocks |
| [Reactive marked history](post_v201/M02_RECONCILIATION.md) | M-05/historical M-02 fixed-reactive candidate |
| [Initial mismatch](post_v201/Q1_RECONCILIATION.md) | M-06/later Q1 actual canonical-law candidate |
| [X-01](post_v201/X01_RECONCILIATION.md) | Post-v2.0.1 R2-A01 candidate |
