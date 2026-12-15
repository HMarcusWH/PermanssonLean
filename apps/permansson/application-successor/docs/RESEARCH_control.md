# Finite menus, controls and history policies

The eight operations below use exact rational arithmetic. Each result refers to the declared model, time order, objectives and action restrictions. A separate implementation checks the calculation. The mathematical references point to the 2.1.0 paper and the corresponding research definitions. Constructing a numerical instance leaves Lean execution, empirical identification and original regime hypotheses separate.

## A first run

Use new output filenames. Run the built-in infinite safety example and compare the replay.

```sh
permansson-native --research-example infinite_safety > safety.request
permansson-native safety.request safety.receipt
permansson-native safety.request safety.checked --verify safety.receipt
```

The example is the following complete request.

```json
{
  "format": "Permansson.App.ResearchRequest.v1",
  "operation": "infinite_safety",
  "subject": {
    "rows": [
      [["1/2", "1/4", "1/4"], ["0", "2/3", "1/3"]],
      [["0", "1", "0"], null],
      [["1", "0", "0"], null]
    ],
    "start": ["1", "0", "0"],
    "safe": [0, 1]
  }
}
```

The `result` has `values` equal to `["2/3","1","0"]` and `policy` equal to `[1,0,0]`. At state 0, repeating control 0 gives the equation $x=x/2+1/4$ and hence $x=1/2$. Switching to control 1 instead gives $2/3$. State 1 survives forever. Starting in state 2 fails immediately even though its next state is safe.

For any other example, replace `infinite_safety` in the first command with its operation name.

## Shared input rules

- Index states and controls from zero. Use strictly increasing lists for sets of indices. A row is a probability vector in state order. Use reduced rational strings such as `"0"`, `"-1/2"` and `"1"`. Each absolute numerator and the least common denominator across the request must fit in 32 bits. No floats, duplicate indices, extra fields or Boolean indices.
- A controlled model has `rows[y][a][z]` equal to $Q^a(y,z)$ and a probability vector `start`. Use `null` at `rows[y][a]` for an unavailable control. Supply one to eight states and one to four controls with a nonempty menu in **every** state. Rows and menus are time-homogeneous. A state may encode extra physical or strategic information.
- Numerical and structural limits apply together with the surrounding worker's byte and resource limits. A rejected request has no implied optimum. Probability zero is a valid result.

## Infinite safety and realization

**`infinite_safety`** takes the controlled model and `safe` (Theorem 19.4). The producer deletes states lacking a row supported in the current safe core. It fixes one on this invariant core and zero outside the safe set. On the remaining states it solves linear equations for a stationary selector, then switches strictly improving choices. A transient interior cannot contain another controlled closed set. The checker verifies the Bellman equations

$$
v(y)=1_{G}(y)\max_{a\in C(y)}\sum_z Q^a(y,z)v(z)
$$

and a common legal maximizing policy on safe states. It also checks that the remaining safe states can all be eliminated. This last test rejects smaller fixed points, including a half-valued solution at an absorbing safe state. The answer covers all starts simultaneously, plus the supplied mixture. The stationary policy count must be at most 1,024.

**`matrix_lift`** takes just `kernel`, a square matrix on at most six states. It returns a complete `FiniteStrategicWorld.v1` object usable as a `finite-kernel` input. As in the controlled-row realization in §17 and the typed comparison in Theorem 20.3, the strategic coordinate is a singleton, each action names the next physical state, the world copies it and the update retains the singleton. The checker composes all rows and requires the input matrix back. Other factorizations may exist.

## History policies and monitors

**`monitor_control`** takes the controlled model, a `horizon` of 0–8 transitions and an `objective` (Theorem 17.2, Theorem 19.1, Lemmas J.1–J.2). For `kind: "custom"`, give a memory initialization `initial[y]`, integer updates `updates[t][m][y][a][z]` and rational terminal scores `reward[y][m]`. All dimensions are complete, including updates at illegal controls. There are one to six memory states. An update consumes the current memory, current state, selected control and next state, in chronological order.

$$
V_H(y,m)=r(y,m),\qquad
V_t(y,m)=\max_{a\in C(y)}\sum_z Q^a(y,z)V_{t+1}(z,u_t(m,y,a,z)).
$$

The producer keeps two value layers and records every maximizing selection in `policy[t][y][m]`, breaking ties by the lowest control ID. A separate recursive check includes off-path cells. The `selected` fields give the mixture value, physical `states[t][y]`, state-control masses `controls[t][y][a]`, terminal joint state-memory probabilities and `ever_danger`. The latter measures visits through the whole horizon under this policy. For a custom monitor the separate danger set is empty. The optimum concerns the chosen reward only.

Built-in objectives provide exactly four fields, for example `{"kind":"first_entry","target":[0],"danger":[],"dwell":1}`. The initial state counts as an observation. Dwell $m$ requires $m+1$ consecutive target states, so the latest start is $H-m$. For an entry deadline $T$ in §17, set the terminal index `horizon` to $T+m$. Require $0\le m\le\min(6,H)$. Memory codes are 0 waiting, 1 through $m$ trailing target count, $m+1$ success and $m+2$ failure. An incomplete visit at the horizon earns zero.

| Kind | Convention |
| --- | --- |
| `retryable` | Allow later attempts after a broken visit. Leave danger empty. |
| `first_entry` | A broken first attempt fails permanently. Leave danger empty. |
| `avoid` | Retry until a success or a dangerous observation. Danger wins simultaneous ties. Later danger leaves an earlier success intact. |
| `hit` | Dwell zero and disjoint target and danger sets. The first terminal outcome persists while the physical process continues. |

**`history_control`** also takes a supplied `policy` (Definition 17.1 and Theorem 17.2). Use `{"kind":"schedule","rows":...}` with probability rows indexed by time and state, or `{"kind":"history","choices":...}` with entries such as `{"history":[0,1,1],"weights":["1","0"]}`. The complete alternating history here means state 0, control 1, state 1. Include exactly one legal probability row per positive-mass decision history, including after success or failure. An omitted zero-mass history can be filled by any legal default. The checker rejects unreachable extra entries, duplicate histories or support on illegal controls. Limits are 1,024 decision histories in total and 4,096 positive histories per layer.

The `supplied` flow includes prefix mass and conditional return in `continuations`. The checker reconstructs paths, tests the literal event and checks physical flow conservation. The built-in example ends in state 0 with certainty under both policies. Their first-entry residence probabilities are 1 and 1/3. The difference is `regret`. The controller sees the complete history. Hidden-state observation policies require a separate calculation.

## Frozen and restricted policy classes

**`eligible_menu`** uses a `baseline` matrix, one to eight `members` matrices, Boolean `descriptor`, probability `target_true`, nonempty `comparison` list, `start` mixture and `horizon` from 0 to 16 (Theorems 20.1 and 20.3). The horizon affects only the stopping diagnostics. For the event of eventually always reading true,

$$
e_Q(y)=\sum_{C:\,h|_C=1} \Pr_y(\text{eventual class}=C),\qquad
\gamma_j=\min_{y\in B}|e_Q(y)-e_{Q^j}(y)|.
$$

The checker reconstructs closed communicating classes by reachability. It verifies `class_weights[class][state]` by harmonic equations and class boundary values. The finite `stopped_class_mass[time][class]` uses the start mixture. `stopping_bounds` adds all unresolved mass to the lower event estimate for an upper bound. The mixture value and the pointwise minimum answer distinct questions.

The support calculation uses the declared `target_true` even when the baseline fails to generate a regime. If the target is concentrated at true, an opposing class contains a false state. For every other target it consists entirely of true states. A member must reach an opposing class with positive probability from **every** comparison start. Inspect `opposing_mass`, `failed_starts`, `eligible`, `maximizers` and `eligible_maximizers`. Empty eligibility leaves the last list empty. Interpreting this support test as a regime assertion requires the exact baseline regime, convergence mode and identification of the original comparison domain and interventions.

**`phase_blind`** adds a Boolean `descriptor` and one integer key per state in `keys` to the controlled model (Theorem 20.2 and §21). It enumerates up to 128 deterministic stationary policies. Equal keys require equal controls on all states for the restricted comparison. For each closed class compute $1-|p-2/3|$ using the class stationary true mass $p$, then average these scores over the class reached. The checker tests invariant laws, harmonic scores, full policy coverage and ties. The period-three example scores 1 with phase and 5/6 without. Incompatible menus for a shared key return `blind: null` and `gap: null`. A randomized controller belongs to a different comparison class.

## Countable actions

**`countable_control`** extends the finite Bellman comparison in §§17–18 using `PartialObservation/AdvancedControl/CountableBellman.lean`. Supply the controlled model, `terminal` reward vector, `threshold`, `horizon` of 0–16 and one of the following tail descriptions. `policy` is the maximizing finite-list policy in chronological order. `by_remaining` starts with one step remaining. The decision concerns the strict inequality between the supremum and the threshold.

- `{"kind":"tv_cover","radius":["1/4","0"]}` assumes that at each state every omitted admissible row lies within the stated total variation radius of some listed legal row. This external premise is **conditional**. For continuation upper vector $U$, add the state radius times $\max U-\min U$ to the best listed expectation of $U$, capped at $\max U$. Iteration gives an upper bound and the listed policy gives a lower bound. The decision remains unresolved when these straddle the threshold. No attainment assertion is made.
- `{"kind":"approach","limit":[["0","1"],["0","1"]]}` defines the actual additional row with index $j\ge0$ at state $y$ as $L_y+(B_y-L_y)/(j+2)$, where $B_y$ is the first legal listed row. Only these finite terms are added. Including $L$ when maximizing computes the exact supremum by continuity. Any attaining finite tail choice puts positive weight on a listed row which must also attain. Thus the supremum is attained exactly when the two values agree.

If the analytic supremum strictly beats the threshold but the listed policy does not, `above_witness` replaces each selected limit row by a finite tail term. Control ID equal to the number of input columns denotes that term. Its index is the decimal string `tail_index`. The loss is at most $H(\max r-\min r)/(j+2)$. The checker propagates the actual law under the chosen term. The example has listed value 1/2 and unattained supremum 1. Index 3 achieves 9/10, strictly above 3/4.

## Patch regrouping

**`patch_regroup`** compares fine and coarse subsets of one fixed bank of disjoint row patches (§11). The example includes a baseline matrix, patches containing `state` and replacement `row` entries, and a contiguous group ID per patch. Both `fine` and `coarse` list admitted blocks, beginning with the empty block. Supply at most 32 distinct blocks in each, one to four terminal score vectors in `scores`, a nonempty `comparison` and a `horizon` of 0–12. A coarse block expands to every patch in its groups. A forbidden expansion fails before scoring.

Each block is evaluated by applying its kernel to the terminal scores. The checker propagates point masses forward independently. Margins use the minimum over starts of the maximum absolute coordinate difference. `minimal`, `least` and `lifts` use block-list indices. `missing_lower` lists finer strict competitors missing from the image. Coarse minimality can therefore differ from fine minimality. Pairwise contrasts require all four admitted corners. For pair $(a,b)$ the conditional minima compare the joint result first with $a$ alone and then with $b$ alone. The signed vector is $v_{ab}-v_a-v_b+v_0$. Higher differences use inclusion-exclusion only on complete admitted cubes. A missing corner is never assigned zero. These are row-level patches, with a possible copying-world realization. External action and update mechanisms need their own correspondence.
