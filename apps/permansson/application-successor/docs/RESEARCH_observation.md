# Finite information and identification

Use the installed examples to inspect each input table. For example, from a writable
directory with fresh output names, run

```sh
permansson-native --research-example finite_mediation > mediation.request
permansson-native mediation.request mediation.receipt
permansson-native mediation.request mediation.checked --verify mediation.receipt
```

Replace `finite_mediation` with any name below to obtain another complete request.
The examples use the numbered results of [Paper 2](https://github.com/HMarcusWH/PermanssonLean/tree/main/paper2/v2.1.0/).
The independent numerical checker shares input validation with the producer.
Neither establishes that the supplied assumptions hold in observed data.

## Common contract

The subject uses **zero-based integer indices** in a fixed order. Tables cover the
entire declared carrier, including unreachable rows. Probabilities and scores
are exact rational strings such as `"2/3"`. Stochastic rows must sum to one.
The absolute value of each rational is at most one million. The least common
multiple of all reduced input denominators is limited to 256 bits per subject.
Unknown fields, malformed dimensions, invalid indices, Boolean indices, floating
point inputs and negative probabilities are rejected. A valid request can still
yield an absent rule, an impossible word or an inconclusive classification.

## What can a decision depend on?

### `legal_fibres` · Proposition 24.5

Give `initial[state]`, `keys[state]`, and equally shaped `legal[state][action]`
(Boolean) and `rewards[state][action]` tables. Keys must run from zero without
gaps. At most eight states and eight actions are allowed.

The output `menus[k]` intersects the legal actions of **all** states carrying
key $k$. The rule chooses each least available index. Its payoff averages the
declared rewards under the initial law. This choice establishes feasibility
and need not maximize payoff. In the example a zero-mass state rules out the
only action allowed at the other state. Both rule and reward are then null.
A feasible rule can instead have reward `"0"`.

### `autonomous_keys` · Proposition 24.3

Give the same `initial` and `keys`, plus `transitions[state][action]`. Each
legal action specifies a complete next-state distribution. Use null for an
illegal action and supply at least one legal row per state. Both dimensions
are bounded by eight. The test compares

$$
\sum_{y:q(y)=j} T(x,a,y)
$$

for every state and legal control sharing source key $q(x)$. On disagreement,
`conflict` identifies the first state and action differing from the first row
of its key. Otherwise the result includes the key kernel and the closure of
initial key support along positive transitions. The example reaches both keys.
These are tests of supplied controlled rows. They do not reconstruct strict
anchor factorizations or compare arbitrary behavioral histories.

### `mediated_actions` · Section 24 and Counterexample 33.2

For up to four states and four actions per player, give `joint[s][a][b]`
summing to one per state and `transition[s][a][b][next]` stochastic in the
last index. A two-player device draws the pair $(a,b)$ and each player reads
one coordinate. Each result row gives the two marginal action laws, whether
their product recovers the joint law, the marked masses
$\gamma_s(a,b)T(s,a,b,y)$ and their next-state marginal. The example has a
fair diagonal draw, so both players have fair marginals and `product` is false.
Changing the draw to either deterministic diagonal pair leaves the sole
next state unchanged while changing the marks. This is a one-step calculation
with the supplied transition law. Exogeneity and access to signals require
separate assumptions.

### `word_filter` · Proposition 35.1

Set `chronology` to `action_transition_observation`. Give a `prior` and
zero to twelve `steps`. At each step declare the `policy` probability vector
given the observed prefix, chosen `action`, its `transition[old][new]`, its
`sensor[new][observation]` and the `observed` index. Each carrier has one to
eight elements and stays fixed along the word. The caller supplies only the
rows for the chosen action at each date. The result covers this word only.

For each prefix including the empty one, the forced-action masses evolve by

$$
F'(y)=O^a(y,o)\sum_x F(x)T^a(x,y).
$$

The result gives `endpoint` $F$, `likelihood` $\sum_y F(y)$, the normalized
`posterior` on positive likelihood, `policy_weight` (the product of the chosen
action probabilities) and `joint` (that product times $F$). The example gives
likelihood $1/2$ and actual word mass $1/3$. An impossible observation returns
a null posterior. A zero policy weight can leave a well-defined forced-action
posterior while every actual joint mass is zero. There is no initial sensor or
policy optimization. The checker uses sequential Bayes normalization and a
separate recursion for actual joint masses.

### `belief_alpha` · Proposition 18.1 and Theorem 18.2

To optimize before any observation, generate the `belief_alpha` example.
The subject has a `prior`, a signed `terminal` reward per hidden state,
`chronology` set to `action_transition_observation` and chronological `steps`.
Here each step supplies **all actions** through two stochastic tables,
`transition[action][old][new]` and `sensor[action][new][observation]`.
The observation can depend on the chosen action and the successor. Each
action is available at every state and history. A hidden monitor can be
included in the state if these assumptions still hold.

For each contingent plan, the alpha vector gives its expected terminal reward
from each point start. A plan chooses action $a$ and a separate continuation
$u_o$ for each observation. The backward update is

$$
\alpha(z)=\sum_{y,o} T_t^a(z,y) L_t^a(y,o)\alpha_{u_o}(y).
$$

Layer zero contains just the terminal reward vector. Layer $k$ lists every
plan with $k$ decisions remaining, in action order then lexicographic order
of child indices. Each child indexes layer $k-1$ by observation. The largest
prior-weighted score in the last layer gives `value`. All tying indices are
in `maximizers`, including distinct plans with identical vectors. The first
index wins the tie. At horizon zero the selected leaf returns the prior as
the terminal law.

The replay `trace` gives each observation prefix, the selected plan and action,
prefix mass, hidden posterior and conditional branch probabilities. A null
prefix keeps its declared continuation with mass zero and null probabilities.
Leaves have no action or branches. Summing the leaf endpoint masses gives
`terminal_law`. The checker reconstructs each plan’s terminal kernel and
independently propagates unnormalized mass along the selected tree.

In the two-step example action zero reveals the hidden bit. The plan flips
a zero and preserves a one, so plan 1 has vector $[1,1]$ and value one.
Making both first-step sensors blind lowers the optimum to one half.

Each carrier has one to four elements, fixed across zero to five steps.
This operation limits the common denominator to 96 bits to bound receipt size.
The complete envelope may have at most 512 plans across all layers and the
selected tree at most 256 nodes including leaves. With $A$ actions and $O$
observations the respective layer and tree counts start at one and evolve as
$P_{k+1}=A P_k^O$ and $N_{k+1}=1+O N_k$. Requests exceeding either bound
are rejected before enumeration. For observe-first problems with hidden-state
action restrictions use the separate complete belief profile.

## What does a declared causal model imply?

### `finite_mediation` · Theorem 25.1

The model gives `covariates[c]`, `assignment[c][t]`, `mediator_noise[c][u]`
and `outcome_noise[c][v]` as probability vectors over their last indices.
The structural tables are `mediator[c][t][u]` (a mediator index) and
`outcome[c][t][m][v]` (a signed rational). Each axis has one to four values.
The design assumes independent assignment and noises conditional on the
covariate, with the same noise laws under intervention.

Supply a nonempty list of distinct treatment `pairs` $[t,r]$. The producer
reports positive cells as `[c,t,m,mass,conditional_mean]` and computes the
following means in request order.

$$
N(t,r)=\sum_c p(c)\sum_m E[Y\mid c,t,m]P(M=m\mid c,r).
$$

For every positive covariate, assignment to $r$ must have positive mass.
Every mediator with positive weight under $r$ must have a positive outcome
cell under $t$. Missing required support rejects the request. Unused zero
cells are omitted. The checker instead sums the structural response
$g(t,m(r,c,u),c,v)$ over covariates and both noises.

For pairs 00, 01, 10 and 11 the example gives $7/3,5/3,10/3,8/3$. Whenever
00, 10 and 11 are requested the output also gives the signed direct change
from 00 to 10, mediated change from 10 to 11 and total change from 00 to 11.
Here these are $1,-2/3,1/3$. The model supplies population probabilities.
The operation does not fit the tables to samples or estimate uncertainty.

### `joint_response` · Proposition 25.2

Give `left` and `right` structural models as above on common observable
indices plus a fixed `treatment` and `mediator`. The two candidates may have
different noise spaces. The operation compares the complete observational
laws on $(C,T,M,Y)$ and reports both intervention distributions as sorted
`[outcome,mass]` pairs, left first. It fixes treatment and mediator in each
structural equation and averages over covariates and outcome noise. This
comparison permits an unobserved cell because each response comes from the
specified model. The example has identical observations and point responses
zero and one under $(1,0)$. Observations alone cannot choose between them.

## Partial observation and timing

### `completion_bounds` · Proposition 28.5

Supply `days` equal to 7, 28, 30 or 90 and one to sixteen `channels`, each a
complete window of daily `[coverage,score]` pairs. Both values lie in the unit
interval. At zero coverage the score must be null. Truncated windows are
rejected. For each channel $Q$ is mean coverage and $R$ is its
coverage-weighted observed mean, null if no observations exist. Let $q$ be
average channel coverage. The lower endpoint is the average of $QR$ with
zero contribution at $Q=0$. The upper endpoint adds $1-q$. Filling every
missing part with zero or one attains the respective endpoint.

Each channel is evaluable at coverage at least $4/5$. The vector has its own
gate $q\ge 2/3$. Below it the classification is `unevaluable`. Otherwise the
vector is active for lower endpoint at least $3/5$, inactive for upper endpoint
strictly below $3/5$, and unknown in the remaining cases. The example gives
$[5/14,4/7]$ and is inactive. The interval quantifies missing mass without
granting statistical confidence.

### `poisson_thinning` · Proposition N.2

Supply positive fixed `exposure` $d$, one to 32 `candidates` of the form
$[\lambda,q]$ with $\lambda\ge0$ and $0<q\le1$, and a `reference` index.
Assume a Poisson latent count with mean $d\lambda$ and conditional binomial
retention with probability $q$. The resulting Poisson law has mean
$dq\lambda$. The checker obtains that parameter independently as
$d\lambda-d\lambda(1-q)$. The example yields means 3, 3 and 6. The first
two candidates match the reference law exactly. Compatibility concerns this
finite list and equality of distributions. A single observed count does
not supply the reference law.

### `reserve_lag` · Propositions N.4 and N.5

Give `initial` as $[z,l,j]$, nonnegative `tau`, unit-interval `delta` and
`memory_weight` $w$, signed `world_coefficients` $[b,k,h,e]$, and one to
twelve baseline `actions`. Initial coordinates and actions lie in the unit
interval. With $C$ denoting clipping to that interval, the recursion is

$$
z'=C(b+kz+hl+ej),\quad l'=(1-w)l+wz',\quad
j'=C(j+\tau a(1-j)-\delta j).
$$

Both paths include the matched initial state. The zero-action comparison
satisfies $j_t=j_0(1-\delta)^t$. The world reads the old stock, so the first
projected difference in $(z,l)$ can only occur from step two onward. It occurs
at step two in the example. Null means no difference during the supplied
window. When $e=0$ the displayed recursion is closed on $(z,l)$. This
sufficient special case supplies no test of closure for unrelated systems.
