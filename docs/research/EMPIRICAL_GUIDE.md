# What do the observations identify?

[Home](../../README.md) · [Chapter 36](../../paper2/v2.1.0/sections/C36.tex) · [Guide G07](../reference/v2.1.0/unified_volume.md#g07-identified-sets-count-coverage-and-real-outer-domains) · [Proof guide](../PROOF_GUIDE.md)

Two models predict the same sensor readings. One rewards the left state and
the other rewards the right. From the left, switching to the right costs one
unit in the first of those reward schemes and gains one in the other. More
readings from this sensor cannot tell you which reward scheme applies.

## Run the two checks

Use Bash in the activated [application 0.3.0 environment](../../apps/permansson/application-successor/README.md#install-the-published-release)
outside the checkout. Both examples are synthetic and come with the package.
Each writes a request, a receipt and its checked replay. No external data or
Lean installation is required.

```bash
out=$(mktemp -d)
for name in identified_conditional source_lineage
do
  python -I -B -m permansson_app.successor_examples_v2 \
    --case "$name" --output "$out/$name"
  python -I -m json.tool "$out/$name/$name.checked"
done
```

Look for `Replayed 1 examples across 1 profiles.` twice. If a module is
missing, check that `python` points to the activated environment. If the
output directory exists, start again at `mktemp`.

## Read the effect before interpreting the interval

Open `identified_conditional.request` in the first output directory.
Both models give either sensor reading probability ½ in each state.
The registered sample has ten of each reading. Under `rest` the state stays
fixed. Under `switch` it changes sides. The reward tables reverse the signs.

| Model in the request | From `initial` (left) | From `later` (right) |
| --- | ---: | ---: |
| `first` rewards the right state | +1 | −1 |
| `second` rewards the left state | −1 | +1 |

In `identified_conditional.checked` look at `result.accepted_models` and
`result.bounds`. Both models survive. Across four comparisons the attainable
effects are **−1 and +1**. The smallest absolute effect is **1**. Zero lies
inside the interval [−1, 1] but neither model attains it. The sign remains
unresolved at either start. An empty set of compatible models would instead
signal a conflict between the observations and the assumptions.

The [model-set walkthrough](../../apps/permansson/application-successor/docs/identified-model-set.md#try-the-installed-example)
explains the input fields. To trace the mathematics, read `signed_bounds`
and `zero_gap_iff` in [CompatibleModelSet](../../PermanssonResearch/Identification/CompatibleModelSet.lean)
and the [finite receipt definitions](../../PermanssonResearch/ApplicationBridge/IdentifiedSetReceiptV2.lean).
A [bound over a larger real domain](../../PermanssonResearch/Identification/OuterSet/CertifiedBounds.lean)
requires a separate inclusion argument and a compatible member. The exact
two-point calculation here uses enumeration.

## Check the sampling assumptions

The request declares a design frozen before collection and fixed-size categorical
sampling. The result gives `familywise_alpha` of `1/10`. If the family contains
the true model and the registered tests have valid false-exclusion bounds,
the probability that any test excludes it is at most the sum of those bounds.
It is a statement about repeated samples. It assigns no probabilities to the
two retained models.

[Chapter 36](../../paper2/v2.1.0/sections/C36.tex) explains the union bound.
The exclusion events may be dependent. The individual count distributions
still have to match the sampling process, as required by `count_exclusion_bound`
in [FiniteCoverage](../../PermanssonResearch/Identification/FiniteCoverage.lean).
An empirical review needs the design as it existed before observation,
the sampling protocol and a reason to include the true model in the family.

## Trace the data separately

In `source_lineage.checked` the selected measurement occurred at 09:00 UTC
on 2 January and became known at 09:05. Both times precede the cutoff.
The record is available for this **retrospective** selection.
`prospective_chronology_consistent` is false because no prospective design
was supplied. The selected row alone cannot establish what an analyst knew
at 09:00 or authenticate the source.

For external data, compare the extraction, transformations, revisions and
availability times with the declared design. The [six ZIP inventory formats](../../apps/permansson/application-successor/docs/DOMAIN_IMPORTS.md)
describe source packages. The [56 historical case decisions](../reference/CASE_SOURCE_CROSSWALK.md)
answer a different question about evidence for specific claims. Fifteen are
pending, 30 cover a partial scope and 11 have source available pending review.

Finally, compare the specification, argument and machine-readable report.
In the [preserved fixture](../paper2/HISTORICAL_DOCUMENTATION_ERRATA.md#unresolved-identification-fixture)
the specification names one model without sampling uncertainty. The argument
allows multiple completions including zero effects. The JSON marks coverage
unresolved. The structural validator accepts the report format while the
authors of an empirical claim would still have to reconcile these accounts.
