# Finite identified-model-set candidate

The subject declares a finite set of structural candidates, comparison starts, control labels, a reference, a named intervention and terminal rewards. Each candidate supplies its own hidden states, a prior at every transported start, a transition row at every control and state, and an observation row at every control and successor. For an observation experiment at a particular start and control, the checker draws the prior state, applies the transition and draws the observation from the successor. Each comparison uses the intervention's expected terminal reward minus the reference's expected terminal reward at the same transported start.

Run the included neutral synthetic example **from the repository root**, with
the selected source package or matching development wheel installed using the
[V2 setup instructions](UNIFIED_INTEGRATION_V2.md#set-up-the-selected-source-or-installed-candidate).
The November published wheel predates this candidate checker.

```sh
python -m permansson_app.identification.checker apps/permansson/application-successor/src/permansson_app/data/examples/identified_set_candidate.json
```

The example registers two machines with identical observation laws. Both machines pass the row check. Across the four model/start pairs, the range is [−1, 1] and the minimum absolute effect is 1. The receipt gives the model and start attaining each signed endpoint and, when present, a zero witness. For each start it also reports whether all compatible candidates have the same effect. An empty fiber produces a null bounds field.

An `exact_law` subject intersects candidates with the complete supplied observation rows. A `categorical_counts` subject supplies all category counts for each independently sampled, registered row. Its fixed sample size must match the design, with 1 to 1024 draws per row in this executable profile. If the true model belongs to the enumerated class, the labeled samples are IID within each registered row, and model, row, sample size, label semantics, comparisons and tolerance were fixed before collection, the probability of excluding that true model is at most `alpha`. On this coverage event the reported extrema bound the true model's effect at every registered start.

For a proposed category probability $p$, sample size $n$, and count $k$, the checker computes $q(k)=\binom{n}{k}p^k(1-p)^{n-k}$ exactly. With $m$ registered row/category pairs, this cell excludes the model if $q(k)\leq \alpha/[m(n+1)]$. Summing those atom masses over the $n+1$ possible counts gives a per-cell failure probability at most $\alpha/m$. Summing over the $m$ cells gives the familywise bound. The discrete test can be conservative, and category counts within one row may be dependent.

A SHA-256 digest binds the declared freeze to the complete design. An independently evidenced freeze time, sampling process and model correctness are premises for statistical interpretation. An equal or later declared freeze time yields descriptive output. A mismatched digest, unsupported sampling design, unknown label or incomplete row rejects the request. The finite-model universe and the conditional sampling assurance remain visible in the output.

`permansson_app.identification.replay.verify(subject, receipt)` independently enumerates hidden edges, evaluates binomial masses by recurrence, and checks every field, including extrema witnesses, identification at each start, evidence status and exclusions.

For the complete V2 envelope, select `identified_model_set` in the
[candidate registry](../src/permansson_app/data/successor_candidate_registry.v2.json)
and use the [catalogue runner](UNIFIED_INTEGRATION_V2.md#list-or-replay-the-packaged-examples).
Its receiving route uses `IdentifiedSetReceiptV2` for the whole declared family
and comparison domain; see [receiving modules](UNIFIED_INTEGRATION_V2.md#receiving-modules).
That source route retains the actual observation-sampling assumptions above.
The direct checker command takes its own subject format, not a V2 request envelope.

[Guide index](README.md) · [Evidence meanings](EVIDENCE_AND_RECEIPTS.md)
