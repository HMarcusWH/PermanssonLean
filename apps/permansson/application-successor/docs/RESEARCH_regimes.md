# Finite generated and Permansson regimes

Run these requests in an empty directory with the application installed.

```sh
for op in regime_boolean regime_family regime_signature
do
  permansson-native --research-example "$op" > "$op.request"
  permansson-native "$op.request" "$op.receipt"
  permansson-native "$op.request" "$op.checked" --verify "$op.receipt"
done
```

In `regime_boolean`, the baseline alternates between low and high. Its long-run share of high is $1/2$ from both starts. Its probability of eventually staying high is zero. Changing the update sends both states to high forever, so both effects and the minimum equal one. The result lists `singleton` among the grounded witnesses.

Try changing just `subject.observation` to `["same","same"]` and calculate a new receipt. The original effect and confirmatory decision persist. The observation loses the distinction between low and high, so `grounding.conflicts` contains `[0,1]` and `grounded_witnesses` is empty.

## Inputs and protocol

The [regime](https://github.com/HMarcusWH/PermanssonLean/blob/main/paper2/v2.1.0/sections/C04.tex), [constitution](https://github.com/HMarcusWH/PermanssonLean/blob/main/paper2/v2.1.0/sections/C05.tex) and [finite characterization](https://github.com/HMarcusWH/PermanssonLean/blob/main/paper2/v2.1.0/sections/C08.tex) chapters specify these tests. They use finite discrete spaces, counting measure, almost-sure weak occupation convergence and the same Boolean descriptor throughout.

* Supply a `baseline` and each `treated` model as a `Permansson.App.FiniteStrategicWorld.v1` table. Use at most six joint states and six actions. Each model's primitive probabilities must have a common denominator of at most 128 bits. Rational inputs are strings such as `"1/2"` with reduced numerator and denominator of at most 256 bits each.
* Joint indices start at zero. Enumerate world states inside each strategic state in declared order. For `regime_boolean` and `regime_family`, give `region`, `basin` and `comparison` as arrays of distinct indices with at least two entries each. Comparison must be contained in basin and basin in region. Distinct states yield distinct complete path laws at time zero. Supply a Boolean `descriptor` and an `observation` label per joint state, and a probability `target_true_mass`. Labels start with an ASCII letter followed by up to 31 ASCII letters, digits, underscores or hyphens.
* `regime_boolean` takes one `intervention` object with `target` and `treated`. The admitted family is exactly this singleton. `regime_family` replaces that object with a `family` array of one to four such objects, each with a distinct `label`, and a `mixture` probability vector in comparison order.
* Target `alpha` replaces action probabilities, `U` replaces strategic updates, and `alpha+U` permits both. Each intervention preserves ordered carriers, feasible sets, the world kernel $P$ and all untargeted primitives. Feasible rows of $P,U$ are mandatory including zero-probability branches. Infeasible actions have zero mass and omitted rows can be completed identically by point masses at the first state of the corresponding output carrier. The treated process may leave the baseline region.
* The input freezes the family and its labels. Admissibility here means membership in that explicit family and satisfaction of these checks. The application cannot determine when the inputs were chosen, validate an external family's rules or infer equilibrium.

## Reading the decisions

The actual joint kernel is

$$
K((s,x),(s',x'))=\sum_a \alpha(a\mid s,x) P(x'\mid s,x,a) U(s'\mid s,x,a,x').
$$

**Original and confirmatory GR, Definitions 4.1–4.2 and Theorem 8.1.** Each chain carries an occupation certificate. For every closed communicating class $C_j$ it gives a stationary law $\pi_j$ and entry probabilities $q_j(i)$ from each state. `reachable_classes` indexes the certificate's bottom classes from zero. Each has a corresponding basin start in `witness_starts`. The sharp family lists the distinct values of $p_j=\pi_j(h=1)$ on those classes. Two different values rule out every common target, even when the expected law gives the requested mean.

The original `gates.exact_gr` requires both descriptor values on the region, no positive baseline edge leaving **any** regional state, and $p_j$ equal to the declared target for every basin-reachable class. `wrong_target_classes` gives the state groups themselves. The confirmatory refinement additionally needs two distinct descriptor laws from basin starts at nonnegative times. `descriptor_contrast` gives a witness `[start,time,true_mass]` against the first basin start at time zero, or null. A difference from this initial point mass requires a reachable opposite bit. A simple path of length at most $n-1$ suffices for $n$ states.

**Constitution, Definition 5.1 and Theorem 8.2.** For any of these chains the probability of permanent truth after some finite date is

$$
v(i)=\sum_{j:p_j=1}q_j(i),\qquad e_J(i)=|v_0(i)-v_J(i)|.
$$

The protocol's effects follow comparison order. Under exact GR, the baseline tail is one throughout the basin if the target is one, and zero otherwise. The effect equals the treated entry probability into the listed opposing classes. On this finite comparison set, pointwise and uniform constitution coincide. `uniform_relative_pr` requires exact GR and a strictly positive minimum. The family decision is positive exactly when `uniform_witnesses` is nonempty. One member must work at **every** comparison start. A best margin can be zero. In the example, `keep` has a mixture effect of $3/4$ and a zero effect at start 0. Only `reset` succeeds.

**Grounding, Definition 5.2.** Every fibre of the observation $g$ must agree on region membership and descriptor across the entire carrier. The decoder records the resulting region and truth functions on the labels. On observed paths take the probability that decoded truth eventually holds forever. This single property recovers the original probability under every baseline and treated law. The construction needs no Markov assumption on observations. A grounded witness requires this certificate, confirmatory GR and a positive uniform margin. A conflict rules out this particular decoder. Other observations or properties are outside the test.

## Further checks and limits

* Positive-time spreads and pairs are in basin order. For each start compare the true masses at times $1$ to $n+1$. The pair gives earliest minimum and maximum dates, or null for a constant sequence. By Cayley–Hamilton the consecutive differences satisfy a recurrence of order at most $n$, so $n$ initial zeros imply all later differences vanish. Forward richness needs one positive spread and uniform forward richness needs all positive. Neither is required for confirmatory GR.
* `persistent_mass` is the minimum of $\min(p_j,1-p_j)$ over basin-reachable classes, with the two Boolean singleton sets at distance one. `entry_paths` gives shortest positive paths into the recurrent set from every state. The minimum probability of being in that closed set at step $n$ supplies a positive common block entry bound.
* `regime_signature` tests the identity correspondence in Theorem 5.4 and the support condition of Proposition 8.3. Give one `descriptor` and `left` and `right` objects, each with `baseline` and `family`. Ordered carriers and label sets must coincide. It compares all baseline and label-matched kernel rows and positive supports, with tail values and effects from every state. `signature_match` requires equal kernels, and `intervention_compatible` additionally requires matching target types. Equal supports can coexist with different entry probabilities. The example has equal baselines and opposite reset destinations. There is no GR decision in this operation.
* Invalid dimensions, malformed probabilities and changed held-fixed data fail validation. A valid negative result retains its diagnostic witnesses. The independent consumer verifies occupation balance and absorption equations, uses forward laws and graph traversal for the gates, and checks opposing masses under GR. For signatures it tests the harmonic equations and recurrent boundary values directly. These checks cover the supplied finite models. They provide no Lean execution or empirical identification.
