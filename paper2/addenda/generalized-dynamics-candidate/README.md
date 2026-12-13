# Generalized dynamics

Candidate addendum to *Permansson Regimes*. The mathematical objects below extend the reviewed second edition. Each section gives the scope of its claim and a route to the implementation. Source verification and independent editorial review have separate records.

## Two perturbed intervention legs

Fix a bounded path property with values in `[0,1]`, a horizon `T` and a common nonempty comparison domain. For each of the baseline and intervention legs, let the three primitive total variation bounds be `a, p, u`, respectively for action choice, physical evolution and strategic update. The per-step loss is `d = 1 − (1−a)(1−p)(1−u)`. The finite-prefix loss is `1 − (1−d)^T`. Subtracting both prefix losses from the reference margin gives a lower bound for the approximate margin. The finite receiver checks the actual primitives, full joint action law, feasible sets, property and comparison starts. The regret calculation uses the original payoff units.

In the packaged example, both action losses are 1/10, the other losses vanish and the horizon is three. Each prefix loss is 271/1000. Starting from a reference margin of one, the certified lower bound is 229/500. Direct evaluation gives 91/125 at both supplied starts.

## Intervention-sensitive histories

The signature of a supported restart records its current readout and the law of future marks for each registered intervention. A one-step intervention can separate histories with the same prior readout and baseline future. Stable aggregation requires all members of a class to have the same joint law of the emitted mark and the next class under every label. Refining the readout partition until those masses agree yields the coarsest stable partition. Transport of a property through the partition requires that it factor through the available readouts or marks. Horizon, admissible restart and observation scope belong to the statement.

Nontriviality adds separate hypotheses on descriptor variation. In particular, a mixture over two absorbing classes can have a nondegenerate population descriptor while each realized class has a constant descriptor. The forward and persistent richness results record when a specified observer can distinguish outcomes.

## Continuous time under a common clock

A homogeneous typed kernel `K` advances the strategic world at virtual ticks with constant rate `λ > 0`. The generator is `λ(K−I)`. The endpoint kernel is the Poisson mixture of powers of `K`. A self-loop consumes clock time and may carry an action mark. Through-time survival in a region uses the killed kernel and includes the initial state. For a symmetric switcher of rate `a`, endpoint retention is `(1+exp(−2at))/2`, while survival is `exp(−at)`. Observing only an endpoint can miss an exit followed by re-entry.

A comparable observation of the two processes has finite-time variation bound `1−(1−e₀)exp(−λtd)` when the initial discrepancy is `e₀` and the appropriate per-tick discrepancy is `d`. A score of the full marked record requires bounds on that record. Calendar occupation weights each segment by its elapsed time, including the unfinished segment at the observation horizon. With two alternating true-jump rates `a,b > 0`, the stationary time weights are `b/(a+b), a/(a+b)`. The true-jump chain visits each state equally often.

The finite interval implementation uses exact rationals. For `x=λt` and `N+2>x`, omitted positive exponential coefficients are bounded by the first omitted coefficient divided by `1−x/(N+2)`. Reciprocal bounds enclose the negative exponential. A signed observable requires an absolute bound on the omitted score. A strict lower-threshold assertion requires a lower endpoint strictly above the threshold.

## Controlled observations and beliefs

The controller selects an action from its observation history. The hidden transition draws the next state and the sensor draws an observation from that state. An initial observation has its own sensor. Disintegrating the joint next-observation and hidden-state law yields a posterior measurable jointly in the prior, control and observation on the stated standard Borel spaces. Versions agree almost everywhere for the observation marginal at the selected prior and control. Changing the control can change that marginal. A hidden event monitor enters the hidden state before filtering.

For a common finite nonempty action menu and bounded measurable terminal payoff, the Bellman maximizer is measurable. The physical chronological law of every randomized observable policy satisfies the bound, and the selected policy attains it. The finite adapters identify individual atoms and both observation timings. A hidden-state-dependent feasible menu needs the finite admissibility and blind-policy results. An empty continuation and an attainable zero reward have different meanings.

## Compatible models and confidence sets

In a finite enumerated structural family, intersect the models with the supplied observed laws or count constraints. Evaluate the signed effect for every surviving model and every comparison start. Report its lower and upper endpoints, minimum absolute effect and any actual zero witness. Two compatible models can have effects −1 and +1 on the same observational design. The minimum absolute effect can then be one while the sign remains unidentified. An empty intersection yields an incompatibility result.

For prospectively registered categorical rows, finite count inversion bounds the familywise probability of excluding the true enumerated model. The theorem requires the stated marginal count laws, model membership and structural correctness. The application records the sampling design, per-cell correction, and timing of the freeze. A retained model set can still contain models that give different intervention effects.

## Integrated edition and review

The [complete candidate edition](../../next-edition-candidate/README.md) now places finite laws and histories in C32, measured records and R6 margin transport in C33, clocks in C34, beliefs in C35, identified sets in C36 and application evidence in C37. [Volume G](../../../docs/reference/next-edition-candidate/unified_volume.md) supplies the worked R6, switcher, hidden-monitor and observationally indistinguishable-model examples. The [chapter map](../../../docs/UNIFIED_INTEGRATION.md#read-the-new-chapters), [candidate correction index](../../../docs/paper2/CANDIDATE_CORRECTIONS.md), [semantic review](../../../docs/operations/PUBLICATION_SEMANTIC_REVIEW_V2.md) and [replay handoff](../../../docs/operations/UNIFIED_INTEGRATION_HANDOFF.md) connect prose, source and executed evidence. The theorem and executable evidence routes are listed in the [research crosswalk](../../../docs/research/GENERALIZED_DYNAMICS_CROSSWALK.md). The [56 historical case dispositions](../../../docs/reference/CASE_SOURCE_CROSSWALK.md) retain their own review process.
