# W1 · Measuring the inactive workflow

[Operations index](README.md) · [Technical replay runbook](UNIFIED_INTEGRATION_HANDOFF.md) ·
[Staged workflow policy](unified_release_policy_candidate_v2.md)

## Inspect configured limits

From a checkout containing the PR #155 history, run:

```bash
python3.13 -B -S -m verification.research.unified_replay_budget_v2
```

This read-only CLI checks the staged policy, workflow digest, action pins,
ordered timeouts and 26 preserved workflows. It never dispatches or installs a
workflow. A successful inspection reports `status="UNKNOWN"`, empty
`observations` and `hosted_cold_feasibility="UNKNOWN"`. It has not measured a
cold run, even when the process exits zero.

| Configured scope | Ceiling |
| --- | ---: |
| Producer job | 360 minutes |
| Sum of producer steps, including failure-only diagnostics | 346 minutes |
| Replay step inside producer | 245 minutes |
| Sum of historical command ceilings inside replay | 520 minutes |
| Independent verifier job | 20 minutes |

The historical commands' individual ceilings do not add up to a feasible
replay schedule: their sum already exceeds the enclosing 245-minute step.
They may finish faster, but only measured runs can establish that. The timing
inspection does not reconcile or authorize an update to the staged workflow.

## Recording a rehearsal

**This is a receiver-owned instrumentation API, not an installed end-to-end
rehearsal driver.** A separate trusted sequential driver must invoke the actual
operations and wrap them with `Rehearsal` from
[`verification.research.unified_replay_budget_v2`](../../verification/research/unified_replay_budget_v2.py).
A call to the inspection CLI cannot produce the observations below.

An equivalent Linux runner needs a clean repository and fresh scratch, tool,
package and build caches. Create `watch = Rehearsal(scratch, repo)` before any
measured preparation. Wrap real operations in `with watch.stage(name)` and
propagate failures. The module checks the exact nesting and order:

1. Enter `producer`; wrap every `PRODUCER` step from source checkout through
   delivery. Include both interpreter setups, dependency downloads, Lean build
   and audit, historical checkout and the full offline replay.
2. Inside the `replay` step, wrap every `INNER` operation in order: both
   historical builds, both historical installed checks, PR #155, the candidate
   source suite, both candidate builds, both sdist rebuilds, all four
   distribution/interpreter routes and receiving proofs.
3. Enter `verifier`; wrap all four `VERIFIER` steps from fresh checkout through
   independent verification and receipt upload. Save `watch.report()` outside
   the checkout after scopes close, including on failure. Retain the actual
   driver source, commands, environment inventory, logs and evidence hashes.

A complete local timing observation requires `status="OBSERVED_WITHIN_LIMITS"`,
no missing, failed or exhausted stages, and positive remaining seconds for each
bounded scope. `FAILED_OR_EXHAUSTED` records a failed operation or exceeded
limit; `UNKNOWN` means required measurements are missing. Even a complete local
observation retains `hosted_cold_feasibility="UNKNOWN"`,
`activation_authorized=false` and `release_authorized=false`.

## Interpreting resources and coldness

The observer measures elapsed and CPU seconds, Linux lifetime peak RSS for the
driver and largest waited child, and free scratch bytes at boundaries and every
half second. Peaks are cumulative per process. Concurrent aggregate memory and
short disk spikes require runner telemetry. Job and replay scopes include their
children, so do not sum nested durations.

Review the slowest step and remaining seconds against cold-run variability.
The observer checks clean unchanged source and empty scratch at entry; it does
not authenticate the driver, prove that all caches were cold or certify runner
equivalence. A technical replay using already-built Lean objects is useful
source evidence but is a warm run. To claim a cold measurement, start the
instrumented attempt before provisioning and builds on a separately prepared
runner. A later source or policy change needs new measurements.

The inactive workflow contains no measurement hooks. Hosted feasibility remains
unknown until its own reviewed runner evidence exists. These limits and local
rehearsals supply no workflow activation or release decision.
