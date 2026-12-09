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
