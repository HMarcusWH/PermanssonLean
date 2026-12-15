# Two-player transport and marked histories

[Chapter 24](https://github.com/HMarcusWH/PermanssonLean/blob/main/paper2/v2.1.0/sections/C24.tex) and [Appendix L](https://github.com/HMarcusWH/PermanssonLean/blob/main/paper2/v2.1.0/appendices/L_games_multiagent.tex) distinguish the full sampled action and successor from the resulting state alone. Try both operations in an empty directory.

```sh
for op in player_swap marked_history
do
  permansson-native --research-example "$op" > "$op.request"
  permansson-native "$op.request" "$op.receipt"
  permansson-native "$op.request" "$op.checked" --verify "$op.receipt"
done
```

In `marked_history`, both the baseline and the closed loop assign probability $1/4$ to the same two successive opponent keys. Retaining the opponent actions changes the comparison to $1/4$ versus zero. The first protocol copies the sampled opponent action into the next private state. After the treated player changes actions, the same reactive opponent flips that bit. The first-step probability that action equals next private state drops from one to zero.

## Table order and assumptions

These research requests use compact scalar tables. The existing `finite-multiagent` command has its own schema. Each model here supplies the following fields.

| Field | Meaning |
| --- | --- |
| `sizes` | Four sizes in common, private 0, private 1, physical world order |
| `actions` | Action counts for players 0 and 1 |
| `initial` | Full probability vector over states, allowing correlated coordinates |
| `world` | World successor probability by current state and joint action |
| `common` | Common update probability by current state, joint action and next world |
| `players` | Two mechanisms, each with `action` by state and `update` in the same order as `common` |
| `treated`, `replacement` | Player index 0 or 1 and that player's replacement mechanism |
| `anchors` | One or two alternative mechanisms for the **other** player |

Each size and action count is 1 or 2. Flatten tables in lexicographic order, last index varying fastest, starting at zero. Joint actions have player 0 first. A scalar row specifies the probability of output 1, hence must be `"0"` for a singleton carrier. The initial vector instead lists all state masses and must sum to one. Use exact rational strings. Their common denominator within one model may have up to 32 bits. All actions in the declared carriers are legal.

At state $y$ the sampled joint action $a$ and next state $z=(c',p'_0,p'_1,x')$ have probability

$$
H_y(a,z)=\alpha_0(y,a_0)\alpha_1(y,a_1)P(y,a,x')
U_c(y,a,x',c')\prod_{i=0}^1 U_i(y,a,x',p'_i).
$$

The closed loop changes only the treated player's mechanism. An open loop also installs one opponent anchor. Both preserve the physical and common rules.

## Player swap and adaptation

`player_swap` takes `original` and `swapped` models plus a `horizon` of 1–8 transitions. Each model has one anchor, a nonempty `goal` set and at least two distinct `comparison` states, supplied as index lists. The event is membership in the goal **at the horizon**. The second model must swap private states, actions, player mechanisms and treated index, transport the initial law, goal and comparison set, and pull back all input coordinates. This includes the inputs of the physical and common rules. A mismatch fails validation even on an unused branch.

The calculation checks every sampled row under the swap. `matched_scores` gives terminal-event probabilities in original comparison order, with rows for baseline, closed loop and open loop. `mixed_scores` uses that same protocol order for the initial distribution. For each comparison start, write $b,c,o$ for the three probabilities. The effects $d_c=|c-b|$, $d_o=|o-b|$ have adaptation gap $A=|c-o|$ satisfying

$$
|d_c-d_o|\le A\le d_c+d_o,\qquad
|\min d_c-\min d_o|\le\max A.
$$

In the example, the common update reads the treated player's action. The closed margin is one and the open margin is zero. Copying the original common table verbatim into the swapped model fails the input check. This finite comparison in the setting of 24.1–24.2 supplies no generated-regime decision or causal decomposition.

## Marked history and obstruction

`marked_history` takes a `model` with two anchors and a `word` of 0–8 triples. Each triple records the opponent's **sampled action, next common state and next opponent private state**, in that order. The current key consists of the common and opponent private coordinates. The initial key is excluded from the word.

* `protocols` is ordered baseline, closed loop, open with anchor 0, open with anchor 1. Each gives the full mark rows and their key marginals in lexicographic order, the first diagonal probability, and prefix masses with and without action marks. The first prefix is empty and has mass one. An impossible prefix has probability zero. The sums retain the full hidden state between dates.
* `key_fibre_conflict` compares projected rows under a fixed profile. The stronger `control_conflicts` test of 24.3 forces every legal treated action, including those absent from the evaluated protocols. It reports the first unequal row pair on a common key, flattening state then treated action. Its three entries cover the baseline opponent and both anchors. Null denotes agreement.
* `baseline_reachable` closes the initial support under all positive baseline transitions, without a time cutoff. `supported_updates` lists the positive baseline inputs in update-table order. For 24.4, the common rule must depend only on the current common state. Each anchor's action must depend only on the current key, and its update only on that key and its own action. Conflicts report the first two disagreeing row indices. Each anchor must also agree with the baseline opponent at reachable states and supported update inputs. Disagreements identify the first failing index.
* `strict_obstruction` combines these premises. When true, the two open mechanisms give identical sampled rows on the entire `key_cylinder` of states carrying a reachable baseline key. Both stay inside it. The checker verifies this via `open_cylinder_conflicts` and `open_leak_starts`. Independently, `open_history_conflicts` compares full sampled rows on the union of both open reachable sets. A failed premise alone does not establish a difference. The example's two anchors are strict, but the second disagrees at supported update input 0.

The independent checker reconstructs action and successor atoms from coordinate tables, propagates terminal laws forward and checks words backward. These are exact finite calculations. They do not execute Lean or infer agreement of arbitrary projected paths from one word.
