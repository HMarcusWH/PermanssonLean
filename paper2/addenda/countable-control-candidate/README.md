# Countable admissible control

This candidate extends the common finite-menu result to natural-number action
indices on an arbitrary measurable state space. Admissibility has measurable
sections and is nonempty at every declared state. The proof constructs a
measurable least feasible action and a measurable least epsilon-optimal
selector. It does not infer a measurable selector from an unspecified
pointwise choice.

The Bellman value is a supremum of bounded measurable scores. For an actual
measurable Markov transition and bounded terminal payoff, the selected policy
is pointwise feasible and its real finite-horizon return is within `n * ε`
of the Bellman supremum at horizon `n`. Other deterministic history policies are
dominated when their belief projection has the explicitly supplied controlled
transition law. No hidden-state feasibility premise is replaced by almost
everywhere support.

Exact attainment is deliberately absent: the countable scores `a/(a+1)` have
supremum one and no maximizing finite action. Weak continuity, weak-Feller
posterior dynamics, general compact-action selection, decentralized control,
and infinite-horizon optimality are outside this theorem. The exact Python
countermodels distinguish these boundaries and are not Lean execution.

## Integrated chapter and evidence routes

Read [candidate C35](../../next-edition-candidate/sections/C35.tex) and [guide G06](../../../docs/reference/next-edition-candidate/unified_volume.md#g06-complete-belief-policy-laws) for the full reading route. The selector is written in [AdvancedControl/Scope.lean](../../../PermanssonResearch/PartialObservation/AdvancedControl/Scope.lean); the actual kernel and finite-horizon return result is in [CountableBellman.lean](../../../PermanssonResearch/PartialObservation/AdvancedControl/CountableBellman.lean). [Exact scope controls](../../../verification/research/test_advanced_belief_scope.py) distinguish positive-error selection from exact attainment.

The [candidate source crosswalk](../../next-edition-candidate/indices/source_crosswalk.json) binds the source identities. Use the [semantic review](../../../docs/operations/PUBLICATION_SEMANTIC_REVIEW_V2.md) and [current replay handoff](../../../docs/operations/UNIFIED_INTEGRATION_HANDOFF.md) for source-to-prose and actual execution evidence. A link to a test is not a report that it ran.
