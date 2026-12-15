# Games and mechanisms

The [equilibrium chapter](https://github.com/HMarcusWH/PermanssonLean/blob/main/paper2/v2.1.0/sections/C06.tex) separates incentives, preservation of a region and the consequence of changing policy. The [pricing case](https://github.com/HMarcusWH/PermanssonLean/blob/main/paper2/v2.1.0/sections/C28.tex) makes this separation concrete. Try the four requests from an installation in a fresh directory.

```sh
for op in mode_resistance threshold_engagement brown_mackay_grid action_record
do
  permansson-native --research-example "$op" > "$op.request"
  permansson-native "$op.request" "$op.receipt"
  permansson-native "$op.request" "$op.checked" --verify "$op.receipt"
done
```

Edit the `subject` of a generated request to change a case. Use exact rational strings such as `"3/4"`, with at most 24 bits per numerator and denominator after reduction. Indices start at zero and use JSON integers. Missing or extra fields, invalid dimensions, infeasible actions and negative or unnormalized probability rows fail validation. The separate checker recomputes quantities or verifies defining identities. These are model calculations without theorem-prover replay.

## Finite game tables

Both `mode_resistance` and `action_record` take a `states` array. At each state, `modes` has one list per player, assigning a label from 0 to 63 to each feasible action. Each player has one to four actions. The selected joint action is `selected`. For every feasible pair `[a,b]`, `outcomes[a][b]` is `[reward0,reward1,next]` with `next` a probability vector over all states.

### One-shot incentives and mode resistance · 6.1 and 6.3

`mode_resistance` takes one to four states, two `discount` factors strictly between zero and one and a `stationary` law for the selected kernel $P$. For each player it solves

$$
(I-\beta_i P)V_i=u_i,\qquad
Q_i(x,a)=u_i(x,a,\pi_{-i})+\beta_i P(x,a,\pi_{-i})V_i.
$$

A nonstationary law or a profitable unilateral deviation at any state fails the calculation, even at a state of zero stationary mass. The checker substitutes the returned values into the Bellman equations and tests every deviation loss. It checks the entire supplied pure profile. The operation does not search for an equilibrium.

`margin` subtracts the best **different-mode** value from the selected value. `range` spans all unilateral actions. `normalized` divides the margin by that range, with zero at a zero range. If no action changes mode, `mode_changes` is empty and both margin and normalized resistance are null. Only the diagnostic $f$ extends those missing values by zero. The result gives $Pf-f$ state by state, $\mu f$ and $\mu(Pf-f)$. Positive and negative conditional drifts can cancel.

The example uses the three worlds of the [economic witness](https://github.com/HMarcusWH/PermanssonLean/blob/main/PermanssonResearch/EconomicWitness/Model.lean). A deviation in either functioning world pays 2 immediately and leads to collapse. Staying with the profile pays 1 each period at discount $3/4$, giving continuation value 4 and resistance 2 for both players. The collapse state has zero range.

### Dated action records · finite prefix of 6.9

`action_record` accepts up to three states, a `start` law, a focal `player` and one to three rows of `schedule`. Each row gives that player's replacement action per state at one date, with `null` retaining the selected action. Other moves, rewards and state transitions remain fixed. This operation accepts a supplied policy without testing incentives.

Each positive-mass path has a `world` list and a `record` list. The initial record is `null`. Entry $t+1$ stores the joint action at $t$, following the [decoder](https://github.com/HMarcusWH/PermanssonLean/blob/main/PermanssonLean/EGR/ActionDecode.lean). Survival includes every state from date zero through the terminal date in `region`. The event `[date,action]` reads the focal player's action from the next record. In the example the second move changes, leaving world total variation at 0 and raising recorded total variation to 1.

`comparison` gives both property probabilities for each start in the nonempty region and their minimum absolute differences across those starts. It includes starts absent from the initial law. The producer uses backward recursion for these scores. The checker multiplies transition probabilities along all world sequences and computes total variation from common mass. A finite margin, especially for a singleton region, does not establish a regime or an infinite-path constitution claim.

## Threshold engagement · 6.4–6.6

`threshold_engagement` uses two-entry vectors. Player $i$ has `benefit` $b_i$, `cost` $c_i$, `half_saturation` $s_i$, `decay` $\delta_i$, `coupling` $\alpha_i$ and `discount` $\beta_i$. It requires $b_i>c_i>0$, $s_i,\alpha_i>0$ and $0<\delta_i,\beta_i<1$. The `point` is nonnegative. The response is $\sigma_i(z)=z/(s_i+z)$ and the own-state reward can be taken as zero. The equilibrium conclusion uses the monotone continuation argument of Theorem 6.4. No numerical continuation truncation enters it.

Player $i$'s incentive sets the **other** coordinate's threshold $\theta_j=s_ic_i/(b_i-c_i)$. Both players engage on the upper rectangle and withdraw elsewhere. `stage_advantage` compares the selected move with switching unilaterally before continuation. `closure_slack` is $\alpha_i\theta_j-\delta_i\theta_i$. A negative entry permits exit even though the threshold policy remains an equilibrium. Try `coupling` equal to `["2","1/4"]` in the example. The engagement matrix grows while the region leaks.

For `engagement_matrix`, write $m$ for `center` and $r$ for `radicand`. The dominant eigenvalue and a positive right eigenvector are

$$
\lambda_+=m+\sqrt r,\qquad v=(\alpha_1,m-(1-\delta_1)+\sqrt r).
$$

`ray_first` and `ray_second_offset` give the two rational parts of $v$. Normalize by the sum of its entries. `rational_composition` gives this directly for rational roots. Otherwise the radical representation remains exact, with rational `lambda_bounds` of width $10^{-9}$. The checker validates the bracket against the characteristic polynomial. The growth sign comes from exact comparison with 1, even if the bracket touches 1.

On a closed rectangle, the baseline exponent is $\log\lambda_+$ and the normalized composition converges to the stated ray. Permanent unilateral withdrawal gives $\log\max_i(1-\delta_i)$ there. `positive_growth_margin` is 1 with any strict closure inequality and 0 if both bind. When closure fails, the closed-region sign and margin are null. At the supplied point a **single** withdrawal changes the next coordinates by $\alpha_i x_j$ inside and by zero outside. This measures material effects, with no inference about resistance.

## Frozen pricing grid · 28.6

`brown_mackay_grid` fixes `model` to `BM-FG-TURN-0.005-v0.4`. The comparison `replacement` is a pair of integer trigger indices in $0,\ldots,600$. Each index represents its value divided by 200. The `threshold` for both root prices lies in $[0,3]$.

Profit is $i(800-3i+2j)/160000$. The producer compares every trigger with the best off-target response. Static ties favor the lower price. The responder favors the target if tied for best and otherwise picks the lowest maximizer. The checker finds static optima by direct search, solves the response inequality for a compliant interval at each target and counts high responses. Concavity on that interval makes the peak and its adjacent indices sufficient to check the top two returns. All noncompliant triggers at a given target have the same settlement.

The [archived example](https://github.com/HMarcusWH/PermanssonLean/blob/main/paper2/v2.1.0/computations/brown_mackay_exact_certificate.json) selects indices `[387,430]` uniquely among 361,201 triggers. The compliance gap is $63/160000$. The leading trigger beats the runner-up by $53/160000$. Two transitions at discount $19/20$ give the root one-shot gap $19133/64000000$. The remaining continuation is common because the same trigger is selected again at every root.

With `threshold` equal to `"3/2"` and `replacement` equal to `[200,200]`, 90,601 roots and 54,304 response states qualify as high. The replacement settles at $(21/20,229/200)$. The interval for loss of forever-survival is open at $21/20$ and closed at $387/200$. For other replacements `survival_loss_interval` is null if no threshold produces this direction of change. `survival_distance` is absolute and can also reflect an increase. These results concern this grid, timing and response rule. They do not predict continuous prices or identify empirical behavior.
