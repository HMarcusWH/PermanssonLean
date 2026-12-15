# Finite identified-model-set candidate

**Can the observations tell us whether switching helps?** In this synthetic
experiment, two models predict the same readings. They assign opposite
rewards to the hidden states. Both can fit the readings and still recommend
opposite actions.

## Try the installed example

[Install application 0.3.0](../README.md#install-the-published-release).
In the activated Bash session, run the following from any directory outside
a checkout. The wheel includes all inputs. The example uses a sample of
20 observations, ten in each category, with a declared design fixed before
sampling. The runner calculates and checks the receipt in separate operations.

```bash
set -e
example=$(mktemp -d "$HOME/permansson-models.XXXXXXXX")
python -B -m permansson_app.successor_examples_v2 \
  --case identified_conditional --output "$example/sample"
base="$example/sample/identified_conditional"
cmp "$base.receipt" "$base.checked"
python - "$base.receipt" <<'PY'
import json, sys
from pathlib import Path
receipt = json.loads(Path(sys.argv[1]).read_bytes())
r = receipt["result"]
print("accepted", r["accepted_models"], "comparisons", r["comparison_count"])
print("evidence", r["evidence"], "alpha", r["familywise_alpha"])
print("bounds", r["bounds"])
print("empirical identification", receipt["authority"]["empirical_identification"])
PY
```

Expect a silent `cmp`, both models in `accepted_models`, four comparisons,
`prospective_conditional_coverage` and `alpha 1/10`. If a run fails, check
the [worker requirements](../README.md#install-the-published-release)
and start with a fresh `example` directory. The printed bounds summarize
these four effects, each computed as expected reward under `switch` minus
expected reward under `rest` at the same start.

| Model | Initial start | Later start |
| --- | ---: | ---: |
| `first` | +1 | −1 |
| `second` | −1 | +1 |

The signed bounds run from −1 to 1. Every computed effect has magnitude 1,
so `min_absolute` is `"1"` and `zero_witness` is `null`. The two models
disagree at **each** start. Both entries of `identified_by_start` are false
and the receipt reports `empirical identification False`.

You can inspect the complete design and counts in `"$base.request"`.
The data describe observations under `rest` from the initial state.
The sensor reports either category with probability 1/2 in either hidden
state. It cannot distinguish the two reward assignments. Even the packaged
`identified_exact` case, which supplies the exact observation probabilities,
leaves the sign unresolved.

## What the coverage statement requires

The subject specifies a finite family of models, comparison starts, actions,
a reference action, an intervention and terminal rewards. Each model
supplies a prior at every start, a transition row for every action and state,
and an observation row for every action and successor. For an observation,
draw a state from the prior, apply the transition and then draw the reading
from the successor. If no model survives the comparison, `bounds` is `null`.

An `exact_law` subject intersects candidates with the complete supplied observation rows. A `categorical_counts` subject supplies all category counts for each independently sampled, registered row. Its fixed sample size must match the design, with 1 to 1024 draws per row in this executable profile. If the true model belongs to the enumerated class, the labeled samples are IID within each registered row, and model, row, sample size, label semantics, comparisons and tolerance were fixed before collection, the probability of excluding that true model is at most `alpha`. On this coverage event the reported extrema bound the true model's effect at every registered start.

For a proposed category probability $p$, sample size $n$, and count $k$, the checker computes $q(k)=\binom{n}{k}p^k(1-p)^{n-k}$ exactly. With $m$ registered row/category pairs, this cell excludes the model if $q(k)\leq \alpha/[m(n+1)]$. Summing those atom masses over the $n+1$ possible counts gives a per-cell failure probability at most $\alpha/m$. Summing over the $m$ cells gives the familywise bound. The discrete test can be conservative, and category counts within one row may be dependent.

A SHA-256 digest binds the declared freeze to the complete design. An independently evidenced freeze time, sampling process and model correctness are premises for statistical interpretation. An equal or later declared freeze time yields descriptive output. A mismatched digest, unsupported sampling design, unknown label or incomplete row rejects the request. The finite-model universe and the conditional sampling assurance remain visible in the output.

`permansson_app.identification.replay.verify(subject, receipt)` independently enumerates hidden edges, evaluates binomial masses by recurrence, and checks every field, including extrema witnesses, identification at each start, evidence status and exclusions.

For real data, check the [input provenance guide](DOMAIN_IMPORTS.md) for what
a file inventory can establish. In particular, verify independently that the
sampling law used in the coverage argument describes the observations that
were actually collected. A declaration in a request cannot establish this.

## Optional direct checker from a checkout

With the 0.3.0 environment active, run this separate synthetic fixture from
the repository root. It takes the underlying subject directly. Expect both
models, signed bounds of −1 and 1, and a minimum absolute effect of 1.

```bash
python -m permansson_app.identification.checker \
  apps/permansson/application-successor/src/permansson_app/data/examples/identified_set_candidate.json
```

For the complete V2 envelope, select `identified_model_set` in the
[candidate registry](../src/permansson_app/data/successor_candidate_registry.v2.json)
and use the [catalogue runner](UNIFIED_INTEGRATION_V2.md#list-or-replay-the-packaged-examples).
Its receiving route uses `IdentifiedSetReceiptV2` for the whole declared family
and comparison domain; see [receiving modules](UNIFIED_INTEGRATION_V2.md#receiving-modules).
That source route retains the actual observation-sampling assumptions above.
The direct checker command takes the subject alone, without the V2 envelope.

[Guide index](README.md) · [Evidence meanings](EVIDENCE_AND_RECEIPTS.md)
