# Research verification and replay

[Current verification](../../docs/CURRENT_QUICKSTART.md#verification) · [Original verification guide](../README.md) · [Research documentation](../../docs/research/README.md) ·
[Integration map](../../docs/UNIFIED_INTEGRATION.md) · [Operator handoff](../../docs/operations/UNIFIED_INTEGRATION_HANDOFF.md)

This directory contains several generations of checks. Select a source and
claim before choosing a command. A historical receipt, a current unit test,
a kernel observation, an installed artifact replay and an independent review
answer different questions.

## Current replay lanes

Use the [environment and source-freeze sequence](../../docs/operations/UNIFIED_INTEGRATION_HANDOFF.md#prepare-the-replay-environment)
for a new candidate. Provision both Lean roots, the actual pinned compiler and
Python environment before the freeze. Write catalogues, manifests and PDFs
before the final source commit; keep new execution evidence outside Git
checkouts after it.

| Lane | Executable | Required interpretation |
| --- | --- | --- |
| Full selected source | [unified_integration_qualification](unified_integration_qualification.py) | Freeze the clean head/tree, then run `--phase all`. Require `local_complete=true`, five `PASS` observations and exact method/log bindings. Exit zero alone is insufficient. |
| Live mathematical fixtures | [math_foundation_replay_v2](math_foundation_replay_v2.py) | Eight fixtures, each with a positive proof, exact-negation witness and semantic mutation. Require 24 observations, `PASSED` and eight accepted `SEMANTIC_REJECTION_OBSERVED` classifications. Bind the report to the source externally. |
| Installed distributions | [unified_installed_qualification](unified_installed_qualification.py) | Both Python minors and both artifact routes, exact historical anchors, full selected suites, literal examples and receiving subjects; successful selected execution still reports full release blocked. |
| Historical declarations | [historical_case_execution_v2](historical_case_execution_v2.py) | Fresh compile of 137 owning modules, double export of 259 declarations for 56 cases, exact types/universes/axioms and closure. Independent acceptance remains separate. |
| Provider compatibility | [XCOMP driver](xcomp/qualify_v2.py), [operator instructions](../../research/post_v201/compatibility/OPERATIONAL_DRIVER_V2.md) | Preparation is nonqualifying; a fresh accepting run needs every selected role and S0–S3 prerequisite. The full portfolio contains thirteen tuples. |
| Aggregate kernel observations | [static suite](static_supervisor_kernel_qualification_v2.py), [dynamic suite](runtime_pipeline_kernel_qualification_v2.py) | Actual provisioned host and kernel required. Default unit fixtures are not these observations; the [backend review](../../docs/operations/XCOMP_BACKEND_REVIEW_V2.md) is a separate decision. |
| Merged-source case review | [historical_case_review_intake_v2](historical_case_review_intake_v2.py), [intake runbook](../../docs/operations/HISTORICAL_CASE_REVIEW_V2.md) | Real merge, authentic PR/push context and separately signed role decisions. Packet preparation is not case acceptance. |
| Inactive workflow budget | [unified_replay_budget_v2](unified_replay_budget_v2.py), [measurement guide](../../docs/operations/UNIFIED_REPLAY_BUDGET_V2.md) | The CLI inspects limits and returns unknown observations. A cold rehearsal needs real measured operations in a separate driver. |

The [dated observation index](../../research/post_v201/unified_integration/observations/README.md)
preserves failed, partial and successful earlier measurements without promoting
them to a new source identity. The [publication review](../../docs/operations/PUBLICATION_SEMANTIC_REVIEW_V2.md)
and [novelty index](../../research/novelty/README.md) explain the scope of source
concordance and remaining scholarly comparisons.

## Targeted checks and full discovery

For the focused D0 certificate checks, use the [current quickstart](../../docs/CURRENT_QUICKSTART.md#verification).
It uses `test_d0_frozen_menu` and `test_d0_certificate`; it is not the whole
research suite. Full discovery from the repository root is:

```bash
python -B -m unittest discover -s verification/research -p 'test_*.py' -v
```

Prepare the complete environment first. Several tests require actual Lean
objects, exact Git history or separately supplied event context. Preserve
reported failures, errors, skips and missing evidence instead of treating a
collection of Python-only passes as full qualification. For an auditable
current attempt, the unified source runner records the selected method vector
and per-method outcomes alongside the freeze.

## Mathematical scope guides

These guides describe the selected theorem and fixture boundaries. Their saved
execution statements retain the source and time of the referenced evidence;
following a link does not replay a declaration.

| Area | Guides |
| --- | --- |
| Strategies and private control | [Full behavioral deviations](PAPER_CLOSURE_STRATEGY.md), [private-control stage](PAPER_CLOSURE_PRIVATE_STAGE.md), [hard-risk LP](PAPER_CLOSURE_RISK_LP.md), [finite belief optimization](PAPER_CLOSURE_BELIEF.md) |
| Autonomy and measurable products | [Standard-Borel primitive agreement](PAPER_CLOSURE_AUTONOMY_AE.md), [measurable component spaces](PAPER_CLOSURE_MEASURABLE_PRODUCTS.md) |
| Couplings and transport | [Finite transport](PAPER_CLOSURE_FINITE_TRANSPORT.md), [first-moment transport](PAPER_CLOSURE_FIRST_MOMENT_TRANSPORT.md), [completeness](PAPER_CLOSURE_COMPLETENESS.md), [metric stage couplings](PAPER_CLOSURE_METRIC_COUPLINGS.md), [whole-path product bound](PAPER_CLOSURE_FULL_PATH_PRODUCT.md) |
| Invariant and empirical laws | [Constructed invariants](PAPER_CLOSURE_INVARIANT.md), [compact Feller](PAPER_CLOSURE_COMPACT_FELLER.md), [pointwise ergodic theorem](PAPER_CLOSURE_BIRKHOFF.md), [stationary random limits](PAPER_CLOSURE_STATIONARY_RANDOM.md) |
| Regeneration and boundaries | [Regenerative occupation](PAPER_CLOSURE_REGENERATIVE.md), [regenerative first moments](PAPER_CLOSURE_REGENERATIVE_MOMENT.md), [nonfinite counterexamples](PAPER_CLOSURE_NONFINITE_COUNTEREXAMPLES.md), [specialized boundaries](PAPER_CLOSURE_SPECIALIZED_BOUNDARIES.md), [economic witness](PAPER_CLOSURE_ECONOMIC_WITNESS.md) |

For the original specification, source reviews and saved ledgers, use the
[paper-closure index](../../research/paper_closures/READING_GUIDE.md). Later dated
certification addenda are [19 November](certification_addenda_20261119/README.md),
including [tranche 8: F-01/D-09](certification_addenda_20261119/TRANCHE8_F01_D09_SCOPE.md)
and [tranche 9: original D-08/D-06](certification_addenda_20261119/TRANCHE9_D08_D06_SCOPE.md),
and [20 November: tranche 10](certification_addenda_20261120/TRANCHE10_REMAINING_SCOPE.md).
They preserve their own criteria; a later runner does not rewrite them.
