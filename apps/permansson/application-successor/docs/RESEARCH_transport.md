# Transport and approximate projection

Start with two changing partitions and a rare branch. The first command writes a complete request, including the subject fields. The next two generate a receipt and check it against the same input.

```sh
permansson-native --research-example history_transport > history.request
permansson-native history.request history.receipt
permansson-native history.request history.checked --verify history.receipt
```

Replace `history_transport` in the first command with any operation below to get its input template. Run in a fresh directory. Indices start at zero. Use reduced rational strings such as `"0"`, `"-1/4"` or `"3/5"`, with numerator magnitude and denominator at most 10,000. Computed fractions may be larger. A law has nonnegative entries summing to one. Each kernel row is a law. Total variation (TV) is half the sum of absolute differences. Scores lie in [0, 1] except for the signed center values in the extension problem.

All seven operations reject missing or extra fields, dimension mismatches and invalid probability laws. A failed strict inequality is a valid result. Verification checks the whole receipt, including intermediate quantities.

## Sequential metric budget

`sequential_metric` implements [Proposition 12.3](https://github.com/HMarcusWH/PermanssonLean/blob/main/paper2/v2.1.0/sections/C12.tex) for a single current state and two conditional models. The action, world and update spaces have sizes A, X and S from 1 through 3. Supply their square metric tables and two positive weights `[a,b]` for update and world. In each model, `action` is a law, `world` has A rows of length X and `update` has AX rows of length S. Action i and world x select row iX+x.

For `plans: null`, the procedure matches the maximal diagonal and couples the residual masses. On up to three metric points this attains the minimum cost because at least one residual support has size at most one. The verifier derives the minimum independently from the three edge lengths of a tripod. Alternatively supply a `plans` object with lists of 1 action matrix, A² world matrices and (AX)² update matrices. Each list runs through every pair of input rows, left index first and right index changing fastest. Each matrix couples the left law on rows with the right law on columns. The checker requires both marginals and all conditional budgets, including unreachable pairs.

`errors` gives the largest matched-row transport costs for action, world and update. Write these as δA, δP and δU. The three entries of `sensitivity` are the right model's world slope in action, update slope in action and update slope in world. With those slopes denoted by cP, cA and cX, the world bound is P = δP + cP δA. The weighted bound is

```text
B = a (δU + cA δA + cX P) + b P.
```

The induced joint coupling uses atom index sX+x on each side. Its weighted cost bounds transport distance from above. The max-metric estimate is B/min(a,b). In the example the cost is 1/2 and B is 3/2. Optimality of the final joint coupling and contraction across different current states remain separate questions.

## Evolving history laws

`history_transport` combines [Theorems 13.1 and 13.2](https://github.com/HMarcusWH/PermanssonLean/blob/main/paper2/v2.1.0/sections/C13.tex) with [Theorem 16.3](https://github.com/HMarcusWH/PermanssonLean/blob/main/paper2/v2.1.0/sections/C16.tex). Give 1 to 7 dates, each with a fine-to-coarse label map and a coarse size. Each space has 1 to 4 states. A state may encode a whole history. For each of `baseline` and `treated`, supply one fine kernel, coarse kernel and Boolean mask of good fine input states per transition. The two legs start from the same pair of initial laws. The fine and coarse initial laws may differ after projection.

Given a fine row p and its target coarse row l, let u be p projected by the next date's map q. Within each fiber j, scale p by min(1, l[j]/u[j]) when u[j] is positive. Empty fibers contribute zero. This retained row has mass 1 − TV(u,l). Apply the same rule to the initial laws. The initial lost mass is ε. At each date the checker verifies domination by the evolving fine law and, after projection, by the evolving coarse law.

Each receipt separates three bounds.

- `local_bound` adds ε and each mean defect under that leg's current fine law.
- `visit_bound` replaces each mean by the maximum good defect times good mass, plus bad mass. An empty good set contributes the full unit budget.
- `product_bound` subtracts the product of the retained fractions from one, beginning at 1 − ε and using the worst row each date.

Additive bounds are capped at one. Each final budget takes the smaller of the local bound and the actual lost common mass. Compare absolute differences in expected terminal coarse score between the two legs, pulling the score back for the fine laws. Subtract the two budgets from the fine effect and floor at zero. The result must strictly exceed `threshold` to set `above_threshold`.

In the example, ε is 1/20. The second transition sees bad mass 1/100 on the baseline and 1/2 on treatment. The fine effect is 49/100, the coarse effect is 21/40 and the certified lower bound is 761/2000. Setting the threshold to 761/2000 returns false. General histories require the user to encode the relevant information in the state.

## Complete projected prefixes

`projected_prefix` implements [Theorem 16.2](https://github.com/HMarcusWH/PermanssonLean/blob/main/paper2/v2.1.0/sections/C16.tex) for a fixed surjection between spaces of up to four states. Declare a Boolean coarse region, distinct fine starts inside its preimage reaching at least two coarse starts, and both kernel pairs. A horizon T from 0 to 5 counts transitions. Prefixes include the start.

For each leg the procedure constructs the retained subkernel row by row as above. With η the worst defect it bounds the TV of the two observable word laws by 1 − (1 − η)ᵀ. The checker propagates hidden-state masses by observable word and checks the prefix TV directly. This handles projected processes with memory. Survival means membership in the region on every date.

The discounted version uses 0 ≤ β < 1 and solves the normalized survival equation d = 1_region × (1 − β + β Kd). Its geometric bound is βη/(1 − β + βη). The verifier checks the equations exactly. For each version the margin is the minimum absolute change in survival over the comparison starts or their exact coarse image. The certified lower bound subtracts both leg budgets from the fine margin and floors at zero.

The finite `transfer` flag requires a strictly positive lower bound and baseline survival of at least 1 − `persistence_error` from **every** fine state in the region preimage. Only when this persistence check succeeds does `coarse_error` provide the corresponding coarse guarantee. The example gives finite lower bound 31/50 and discounted lower bound 7/22. These are kernel calculations. Exact invariance, structural intervention validity, grounding and exact regime certificates require separate evidence.

## Infinite discounted projected scores

`discounted_projection` applies the [projected transport bounds in Chapter 16](https://github.com/HMarcusWH/PermanssonLean/blob/main/paper2/v2.1.0/sections/C16.tex) to a time-independent state score and stationary kernels. It covers finite instances of the [initial mismatch formula](https://github.com/HMarcusWH/PermanssonLean/blob/main/PermanssonResearch/Quotient/DiscountedCanonicalInitialMismatch.lean) and [comparison of families of laws](https://github.com/HMarcusWH/PermanssonLean/blob/main/PermanssonResearch/Quotient/DiscountedLawFamilyMargin.lean). A trajectory contributes its normalized sum of discounted scores from time zero onward. A state may contribute again after leaving and returning to a region. Use `projected_prefix` above for uninterrupted survival.

The map sends up to five fine states to up to five coarse states. Use between one and eight labelled pairs of initial laws, in the same order on both legs. Labels must be unique ASCII identifiers of at most 24 characters. Each pair has a fine law, a coarse law and an optional common fine submeasure. Set `common` to `null` to compute maximal retained mass as in the history calculation. The submeasure must lie below the fine law and its projection below the coarse law. The lost mass ε includes any slack in a supplied witness.

Choose `comparison` explicitly.

- `laws` allows mixtures and initial mismatch. The resulting margin belongs to that declared family.
- `points` requires a fine point mass, its exact projected point mass and full initial retention for every pair. A mixture concentrated in one fiber is still a mixture.

Each of `baseline` and `treated` has fine and coarse kernels, a `subkernel` and a `reported` field. A null subkernel generates maximal common rows. Otherwise every supplied fine subrow must lie below its fine row, and its pushforward below the corresponding coarse row. This applies to every state on each leg. Let η be the largest row loss of that leg. A null report uses the calculated coarse outputs. A supplied report lists one score in [0, 1] per pair, in input order.

For 0 ≤ β < 1 and score g, each value vector solves v = (1 − β)g + β Kv. Fine values use the pullback of g and the actual fine kernel. The checker verifies the equations and integrates the values under the declared initial laws. This computes the infinite sum exactly without truncation. For each pair the output error budget is

```text
1 − (1 − ε)(1 − β) / (1 − β(1 − η)).
```

At zero discount the budget equals ε. With no common mass it equals one. In the example the first baseline pair has ε = 1/5, η = 1/4 and β = 1/3, giving 13/45. The treated rows are exact, so their first budget stays at 1/5.

The fine, coarse and reported profiles list absolute effects, their minimum and every minimizing label. The overall model bound adds the largest pair budget for each leg. The reporting bound adds the two maximum absolute discrepancies between reported and exact coarse scores. In the example these bounds are 22/45 and 1/65. Subtract the model bound from the fine margin to obtain `coarse_lower`. Subtract both bounds from the reported margin to obtain `fine_lower`. Both lower bounds have a floor of zero. Only `fine_lower` strictly above `threshold` sets `above_threshold`.

This operation starts from supplied transition matrices. Structural validity of an intervention, correspondence to an external process and exact regime claims require separate checks.

## Finite extension and quantization

`lipschitz_extension` implements [Lemma H.2](https://github.com/HMarcusWH/PermanssonLean/blob/main/paper2/v2.1.0/appendices/H_metric_occupation.tex) on up to eight pseudometric points and eight centers. Each assignment is an index into the center list. Repeated centers and distinct points at distance zero must carry compatible values. The supplied assignment can choose a nonnearest center.

The raw envelope at y is the minimum of fᵢ + d(y,cᵢ). Clip it to [−R,R] with R the sum of |fᵢ|. The verifier checks a minimizing center, all Lipschitz inequalities, agreement on centers and the pointwise assignment error bound. In the example the extension is [−1/4, 1/2, 3/4]. Its expected assignment error is 1/8 against mean distance 1.

`partition_transport` implements the finite lift and [Proposition H.3](https://github.com/HMarcusWH/PermanssonLean/blob/main/paper2/v2.1.0/appendices/H_metric_occupation.tex) on the same size limits. Supply two laws p and q, an anchor point and a common quantizer. Let u and v denote their cell masses. Supply a cell plan g with these marginals or choose `null` to match common mass on the diagonal and couple the residuals proportionally. For points i and j assigned to cells A and B the lift has mass

```text
g[A,B] p[i] q[j] / (u[A] v[B]).
```

A zero denominator contributes zero. The verifier checks both sets of marginals and the conditional product identity. The two mean assignment distances plus the cell plan cost bound the lifted cost. Replacing the cell plan cost by the sum of d(center,anchor) × |u − v| gives a separate upper bound on the minimum transport cost. An inefficient supplied plan can cost more than this second estimate. The example includes an empty cell and has lifted cost 4/3 against two bounds of 2. Neither operation takes a limit over quantizers.

## Finite occupation transport

`occupation_transport` specializes [Theorem 14.2](https://github.com/HMarcusWH/PermanssonLean/blob/main/paper2/v2.1.0/sections/C14.tex) and [Lemma 15.1 and Theorem 15.2](https://github.com/HMarcusWH/PermanssonLean/blob/main/paper2/v2.1.0/sections/C15.tex) to a common discrete space of up to five states. Supply baseline and treated pairs of reference and approximate kernels. Every kernel must have maximum pairwise row TV ρ strictly below one. This sufficient condition excludes some chains with unique invariant laws.

The property uses the limiting empirical mean of the same state score from every start, with zero fallback if the mean fails to converge. Each invariant law is solved exactly. The checker tests invariance and independently enumerates closed sets to verify the unique recurrent class. The finite occupation theorem then gives the same mean for every start under that kernel. This use of the theorem assumes the Markov laws induced by the supplied matrices.

For each pair the invariant TV budget is the largest corresponding row defect divided by 1 − ρ of the reference kernel, capped at one. Multiplying the sum of both budgets by the score range bounds the change in absolute effect. In the example, reference and approximate effects are 1 and 2/3. The lower bound is 3/5. This covers a single bounded mean score. It does not infer a process from data, establish uninterrupted survival or verify an arbitrary path-law factorization.
