# W1 · Measuring the inactive workflow

Run `python3.13 -B -S -m verification.research.unified_replay_budget_v2` from a checkout with the PR155 history. This read-only command checks the staged policy, workflow digest, action pins, ordered timeouts and 26 preserved workflows. It never dispatches or installs a workflow. A successful inspection reports **UNKNOWN** with empty observations. It provides no evidence of a cold run.

The 360-minute producer allows 346 minutes across its steps, including six minutes of failure-only diagnostics. Replay has 245 minutes. The historical commands permit 520 minutes in aggregate. The separate verifier has 20 minutes. None of these limits measures execution time.

## Recording a rehearsal

An equivalent Linux runner needs a clean repository and fresh scratch, tool, package and build caches. In a trusted sequential driver create `watch = Rehearsal(scratch, repo)` from the module above. Wrap real operations in `with watch.stage(name)` and propagate failures. Record the following scopes in order.

1. Within `producer`, wrap each `PRODUCER` step from checkout through delivery. Include both interpreter setups, dependency downloads, Lean build and audit, historical checkout and the full offline replay.
2. Inside `replay`, wrap each `INNER` operation in order, including the two historical builds, both installed checks, PR155, the source suite, both candidate builds and sdist rebuilds, all four distribution/interpreter combinations and receiving proofs.
3. Within `verifier`, wrap the four `VERIFIER` steps from fresh checkout through independent verification and receipt upload. Save `watch.report()` outside the checkout after the scopes close, including on failure.

The observer measures elapsed and CPU seconds, Linux lifetime peak RSS for the driver and largest waited child, and free scratch bytes at boundaries and every half second. Peaks are cumulative per process. Concurrent aggregate memory and short disk spikes require runner telemetry. Job and replay scopes include their children, so do not sum nested durations.

Review the slowest step and remaining seconds against cold-run variability. Missing stages leave the result unknown. Failures and exhausted limits block a positive observation. The observer requires a clean unchanged source and empty scratch at entry. It cannot authenticate the driver, prove caches were cold or certify runner equivalence. Hosted feasibility stays unknown pending independently reviewed runner evidence. The inactive workflow has no measurement hooks and no activation or release authority.
