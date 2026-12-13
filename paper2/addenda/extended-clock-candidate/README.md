# State-dependent positive holding times

This candidate adds a deterministic-holding semi-Markov slice. An arbitrary law
on complete embedded state sequences is mapped to physical trajectories. Each
state has its own declared holding duration, bounded below by a strictly
positive constant and above by a finite constant. The lower bound proves
nonexplosion; it is not inferred from a finite simulation.
Probability statements use a measurable holding function, a probability law on
the embedded trajectories, and a measurable retained set. The general pathwise
claims do not require the supplied trajectory law to be Markov; a semi-Markov
interpretation requires an appropriate embedded Markov law separately.

Durations end at embedded renewal events. If the next embedded state repeats
the previous state, that event is not a visible state jump. A true-jump reading
therefore additionally requires a skeleton without self-transitions. Holding
durations depend on the current embedded state; no exogenous independent
Poisson clock is assumed.

`ExtendedClock/Scope.lean` constructs the increasing arrival sequence, its
locally finite physical clock and the actual right-continuous state path.
It identifies retention through every real time with the finite set of states
actually visited by that path, including a jump exactly at the horizon.
`ExtendedClock/HoldingLaw.lean` constructs the state-specific Dirac holding
law and the full physical path law, proves probability preservation, and
proves that earlier arrivals can only decrease retention for a shared embedded
path. It also bounds accumulated arrival-time error by the sum of holding-time
errors and identifies the first actual exit with its physical arrival boundary.
It does not replace changed clocks by a common Poisson clock.

The supplied trajectory law must have the intended chronological and causal
meaning. This module does not manufacture that interpretation from marginal
state frequencies. It does not cover random unbounded holding laws, Zeno
paths, controlled anticipation of future waits, diffusion, PDMP flow, or
general SDE/ODE dynamics. The Python controls are exact rational boundary
checks; execution of those controls is separate from Lean compilation.

## Integrated chapter and evidence routes

Read [candidate C34](../../next-edition-candidate/sections/C34.tex) and [guide G05](../../../docs/reference/next-edition-candidate/unified_volume.md#g05-common-clock-intervals-and-uniform-absolute-margins). The path and clock constructions are in [ExtendedClock/Scope.lean](../../../PermanssonResearch/ContinuousTime/ExtendedClock/Scope.lean), and the law, first-exit and clock-comparison results are in [HoldingLaw.lean](../../../PermanssonResearch/ContinuousTime/ExtendedClock/HoldingLaw.lean). [Exact clock scope controls](../../../verification/research/test_extended_clock_scope.py) cover the stated rational boundary examples separately from compiler execution.

The [candidate source crosswalk](../../next-edition-candidate/indices/source_crosswalk.json), [semantic review](../../../docs/operations/PUBLICATION_SEMANTIC_REVIEW_V2.md) and [current replay handoff](../../../docs/operations/UNIFIED_INTEGRATION_HANDOFF.md) identify source, interpretation and executed evidence separately. The [residual map](../../../docs/paper2/RESIDUAL_STATUS.md#later-bounded-extensions-and-current-evidence) retains the broader continuous-time programme.
