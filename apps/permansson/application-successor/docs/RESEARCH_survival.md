# Survival, restart, clocks and renewal

Start with any operation name below. To run the geometric exit example from a writable directory with new output names, use

```sh
permansson-native --research-example quasi_stationary > qsd.request
permansson-native qsd.request qsd.receipt
permansson-native qsd.request qsd.checked --verify qsd.receipt
```

The numbers below refer to [Paper 2](https://github.com/HMarcusWH/PermanssonLean/tree/main/paper2/v2.1.0/). Each calculation assumes the specified finite homogeneous Markov chain. The inputs describe transition probabilities directly. Establishing that they arise from a particular strategic model or data source remains a separate task.

Every subject has a square stochastic `kernel` $K$ on one to six states and, except for `scoped_switch`, an `initial` probability row $\mu$. State indices start at zero. Use reduced rational strings such as `"0"`, `"-1"` and `"3/5"`, with magnitude at most 10,000 and a common denominator of at most 32 bits for the whole request. Lists of state indices must be nonempty and strictly increasing. Every declared `region` must contain the initial support. Horizons and lags are integers from 0 to 16. Malformed tables, extra fields, invalid probabilities and violated premises fail input validation. A conditional law with zero conditioning mass is `null`. An infinite mean is `"infinity"`.

## First exits

### `quasi_stationary` · Definition 4.6, Theorem 4.7 and Corollary 10.2

Give a `region` $B$, `horizon` $H$, and probabilities `theta` and `eta`. The candidate is the initial law. Set $q_{ij}=K_{ij}1_{j\in B}$, $e=K-q$. The output gives the residual $\mu q-\theta\mu$. A zero residual with $\theta>0$ establishes a QSD. A failed candidate still gets a finite-path calculation. In particular $\theta=0$ fails even when every path leaves immediately.

The arrays `survival` and `conditional` cover dates $0$ through $H$. The first row of `step_exit` is exit at date one. Row $n$ gives $\mu q^n e$ and `finite_exit` sums those rows through date $H$. A valid QSD gives survival $\theta^n$, unchanged conditional law and a `geometric` result. For $\theta<1$ the mean lifetime is $1/(1-\theta)$ and the eventual destination law is $\mu e/(1-\theta)$. For $\theta=1$ the exit measure is zero and the destination is undefined.

`start_survival` follows the region's index order. The separate persistence test requires every start in $B$ to survive through $H$ with probability at least $1-\eta$. Only the conjunction gives `qsd_quasi_regime`. In the example $\theta=2/3$, survival at date three is $8/27$, and equality passes with $\eta=19/27$. Changing $\eta$ to $2/3$ makes persistence fail while the eigenlaw remains valid. The test makes no claim of QSD existence for other kernels, uniqueness or metastability.

### `exit_restart` · Theorems 10.1 and 10.3

Give `region`, a disjoint `target`, `horizon` and `lag`. The same finite arrays accompany eventual first-exit rows $R=e+qR$ indexed by region starts. Rows vanish wherever no path can leave. The resulting subprobability $\mu R$ keeps the `never_exit` deficit explicit. Mean steps solve $m=1+qm$ on states with certain exit and are infinite elsewhere.

Restrict $\mu R$ to the target, obtaining $a$. The unnormalized law `restarted` is $aK^{\mathrm{lag}}$ after arrival. A second exit calculation for the target gives the mass `retained_forever` of paths that arrive there and never leave it. The example has target mass $2/3$, permanent retention $1/3$ and nonexit mass $1/3$. A return after leaving the target can contribute to the restarted endpoint only. These observables cover finite-lag restart and permanent retention without determining a target occupation regime.

### `scoped_switch` · Theorems 10.4–10.5 and Example 10.6

Give baseline `kernel` and `intervened` matrices. This operation fixes the realization of Example 10.6. There is one strategic state, all actions are feasible, action $j$ selects next world state $j$ deterministically, and the update preserves the strategic state. Each matrix is the action distribution by current state. The declared intervention family consists of the supplied replacement of that distribution alone. This assumption permits any stochastic pair here. It cannot certify feasibility in a different strategic model.

Give disjoint `region` and `target`, each containing its respective `basin` or `target_basin`, plus `comparison` inside the source basin. Each basin and the comparison set need at least two states. Give a common Boolean `descriptor` and probabilities `source_true_mass`, `target_true_mass`, `eta`. The finite discrete model uses counting measure and almost-sure descriptor occupation. Distinct states give distinct laws at time zero. Each exact generated regime also requires descriptor variation on its region, invariance throughout it, and the declared stationary true mass in every closed class reachable from its basin. The source uses the baseline matrix and the target uses the intervened one.

For each comparison start $i$, `routed` counts first exits landing directly in the target basin, while `retained` also requires remaining in the target region forever. With target exactness these events agree almost surely and `routed_occupation` gives the same mass for successful arrival, retention and target occupation. The switch certificate requires both exact regimes and each routing mass at least $1-\eta$. It guarantees that lower bound for the minimum absolute change in permanent source survival. The separate `uniform_relative_pr` check requires source exactness and a strictly positive measured margin. At $\eta=1$ the guarantee alone is vacuous. Confirmatory and grounding refinements are outside this calculation.

The five-state example gives routing and margin one. Replacing the first two intervened rows by equal splits between states $2,4$ and $3,4$ respectively gives both quantities $1/2$. This passes at $\eta=1/2$. All per-start results follow the comparison order. Exit matrices follow the corresponding region order.

## Clocks

### `poisson_pair` · Section 34, Example 34.1 and FiniteDimensional

Give `region`, positive tick `rate` $\lambda$, times `observe` and `time` with $0\le s\le t$, probability `threshold`, and integer `order` $N$ from 0 to 10 with $\lambda t<N+2$. A homogeneous Poisson clock independent of the embedded chain gives

$$
P_u=e^{-\lambda u}\sum_{k\ge0}\frac{(\lambda u)^k}{k!}K^k,\qquad
\Pr(X_s=i,X_t=j)=(\mu P_s)_i P_{t-s}(i,j).
$$

The result encloses each joint cell. Equal times force off-diagonal cells to zero. A second calculation makes outside states absorbing to keep the first exit destination even after a later return. `survival_test` tests strict survival above the threshold and returns `above`, `at_or_below` or `open`. The example proves survival above $1/3$. With order zero and threshold $1/2$ it remains open.

For $x=\lambda u$ and partial scalar sum $S=\sum_{k=0}^N x^k/k!$, the omitted unnormalized mass is bounded by

$$
D=\frac{x^{N+1}}{(N+1)!}\frac{1}{1-x/(N+2)}.
$$

If the event contributes partial sum $A$, lower bounds on the event and its complement give $[A/(S+D),(A+D)/(S+D)]$. All interval endpoints are exact rationals. A check by backward event probabilities verifies the enclosures. They are separate bounds, so their endpoints need not sum to one.

### `holding_clock` · Proposition 34.3

Use at most four states. Give `region`, two positive state-dependent dwell vectors `dwell` and `other_dwell`, and times $0\le$ `observe` $\le$ `time` $=T$. For each vector $d$ require $\lfloor T/\min d\rfloor\le6$. Both clocks use the same embedded chain. Arrival $k$ occurs at the sum of the first $k$ holds, at least $k\min d$. This positive lower bound excludes infinitely many arrivals in finite time.

At an exact arrival the successor is visible. `joint[i][j]` is the probability of seeing $i$ at the earlier time and $j$ at $T$. `tick_law` starts with zero ticks. `duration` is expected elapsed time per state, including unfinished holds, and sums to $T$. `first_exit` records each positive exit time mass by destination. Return to the region preserves the earlier exit record. In the example the first clock has spent one unit in state zero and half a unit in state one. The second clock still occupies state zero.

The first clock is certified no slower when every first dwell is at most its counterpart. In that case its survival is at most the second clock's survival. The bound at index $k$ of `arrival_gap_bounds` is $k\max_i |d_i-d'_i|$ for the same embedded sequence. The independent check enumerates finite paths, including simultaneous observation times. This calculation assumes deterministic holding times.

### `discounted_clock` · Section 34, Example 34.1 and DiscountedOutput

Give `region`, a signed state `reward` $f$, a positive Poisson tick `rate` $\lambda$ and a positive `discount` $\beta$. Assume the clock is independent of the skeleton and the observation time is an independent exponential variable of rate $\beta$. The discounted durations $u$ solve

$$
u((\lambda+\beta)I-\lambda K)=\mu.
$$

The endpoint law is $\beta u$, the score integral is $uf$ and the normalized score is $\beta uf$. Replacing $K$ with $q$ gives pre-exit durations $v$, survival $\beta v\mathbf 1$ and first-exit mass $\lambda ve$ through observation. The expected physical lifetime is the expected number of ticks to exit divided by $\lambda$, including self-loops. In the example a return makes the probability of seeing state zero $3/5$, while survival is $1/3$.

### `marked_clock` · Section 34, Example 34.1 and MarkedClockPath

Supply the same independent positive rates and one to four `marks` matrices $M_a$. Each entry is the joint probability of mark $a$ and the next state given the current state. Summation over marks must recover $K$ entrywise. Give a `word` of zero to 16 mark indices. Initialization carries no mark.

For a word of length $n$, `joint` is $\mu M_{a_1}\cdots M_{a_n}$ and `erased` is $\mu K^n$. The independent exponential horizon sees exactly $n$ ticks with probability $(1-r)r^n$ for $r=\lambda/(\lambda+\beta)$. Multiplying the joint law by that factor gives `horizon_joint`. The single-state example sees the word $[1,0]$ at precisely two ticks with probability $8/243$, even though the state never changes. Treating a mark as a sampled action requires the corresponding joint law as input.

## Recurrence and regeneration

### `class_entry` · Theorem 7.1

Give `horizon` $H$. For the union $C$ of closed communicating classes, the calculation finds the first positive block length $m$ with $\epsilon=\min_i K^m(i,C)>0$. The exact outside mass at $H$ is bounded by $(1-\epsilon)^{\lfloor H/m\rfloor}$. In the example $m=2$, $\epsilon=1/2$ and the mass at date five is $1/16$, below the bound $1/4$. The checker reconstructs classes from reachability and multiplies the full transition matrix. The bound depends on the specified chain.

### `regenerative_chain` · Proposition 9.3

Supply `residual` $R$ stochastic, `seed` $\xi$ a probability law, `r` with $0\le r<1$, signed state `reward` $f$ and `horizon` $H$. Every row must satisfy $K_i=rR_i+(1-r)\xi$. The invariant law and Poisson potential are

$$
\pi=(1-r)\xi(I-rR)^{-1},\qquad h=(I-rR)^{-1}f.
$$

The checker tests stationarity and $h-Kh=f-\pi f$. The absolute renewal budget $\pi|f|/(1-r)$ is finite under the stated finite inputs. The result gives $\mu K^H$, its total variation distance from $\pi$ and the upper bound $r^H$ from the probability of no reset. The example has stationary law $(3/5,2/5)$ and budget $21/5$. These finite calculations do not test integrability on an infinite space or convergence along an individual infinite trajectory.
