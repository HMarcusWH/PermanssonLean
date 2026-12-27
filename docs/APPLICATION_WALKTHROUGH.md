# Run and replay the unified application

[0.4.1 regime calculation](../apps/permansson/application-successor/docs/RESEARCH_040.md) · [Install 0.4.1](../apps/permansson/application-successor/README.md#install-the-published-release) · [First replay](#first-replay) · [Choose an example](#run-the-example-collection) · [Source walkthrough](#1-select-one-request) · [Troubleshooting](#troubleshooting)

**Can an observation tell two starting states apart?** Imagine a light that
flashes either 0 or 1. It starts in state **a** or **b**. Under the baseline
rule the light always shows 0. A treatment makes it show 1 in state **b**.
Now one flash reveals the starting state. What happens if the treatment
works only half the time?

The 0.3.0 examples below also run on 0.4.1. [Recheck earlier receipts](../apps/permansson/application-successor/README.md#recheck-a-saved-result) before using them.
The [research guide](../apps/permansson/application-successor/docs/RESEARCH_040.md) covers the additional operations and examples.

## Use an installed package

[Install the published wheel](../apps/permansson/application-successor/README.md#install-the-published-release)
and keep the same Bash session open. The examples below use the activated
environment on Linux x86_64 with CPython 3.12 or 3.13. You can run them in
any directory outside a checkout. All inputs come with the wheel. The
[source example](#1-select-one-request) and Lean are optional.

## First replay

### Observe the original rule

Run this block once. It creates a new working directory and prints its path.
The example runner saves the request, computes a receipt and recomputes it
in a second worker. The receipt contains the result and identifies the
input bytes used to obtain it.

```bash
set -e
work=$(mktemp -d "$HOME/permansson-history.XXXXXXXX")
echo "$work"
python -B -m permansson_app.successor_examples_v2 \
  --case history_exact_numeric --output "$work/original"
case_base="$work/original/history_exact_numeric"
cmp "$case_base.receipt" "$case_base.checked"
python - "$case_base.receipt" <<'PY'
import json, sys
from pathlib import Path
result = json.loads(Path(sys.argv[1]).read_bytes())["result"]
print("baseline", result["laws"]["baseline"])
print("treatment", result["laws"]["treat"])
print("max_tv", result["max_tv"])
PY
```

Expect a replay of one case under one profile and a silent `cmp`.
Each pair below gives the probabilities of observing 0 and 1, in that order.

| Rule | Start in a | Start in b | Total variation distance |
| --- | --- | --- | --- |
| Baseline | (1, 0) | (1, 0) | 0 |
| Treatment | (1, 0) | (0, 1) | 1 |

The receipt reports `max_tv 1`. Within each rule, total variation is the
largest difference in probability the two starting states assign to the
same event. Under treatment, the probability of seeing 1 differs by a full
unit. The maximum over both rules is therefore 1.

### Verify a saved result

Use the actual request and receipt from the preceding block. The second
argument is a **new output file**. The report goes to standard output,
so the command saves it separately.

```bash
permansson-native "$case_base.request" "$work/replayed.json" \
  --verify "$case_base.receipt" > "$work/replay-report.json"
cmp "$case_base.receipt" "$work/replayed.json"
python - "$work/replay-report.json" <<'PY'
import json, sys
from pathlib import Path
print("verified_prior", json.loads(Path(sys.argv[1]).read_bytes())["verified_prior"])
PY
```

Expect `verified_prior True` and another silent `cmp`. Compare receipts,
since the reports include timings that can vary between runs.

### Change one probability row

Keep the original files. In a copy, let treatment in state **b** produce
either observation with probability 1/2 while the state remains **b**.
Each row entry gives the observation, next state and probability.
Use exact rational strings such as `"1/2"`.

```bash
python - "$case_base.request" "$work/changed.json" <<'PY'
import json, sys
from pathlib import Path
request = json.loads(Path(sys.argv[1]).read_bytes())
rows = request["subject"]["rows"]["treat"]
assert rows["b"] == [["1", "b", "1"]]
rows["b"] = [["0", "b", "1/2"], ["1", "b", "1/2"]]
with Path(sys.argv[2]).open("x", encoding="utf-8") as out:
    print(json.dumps(request, sort_keys=True, separators=(",", ":")), file=out)
PY
```

Try to verify the old receipt against this new input. **Rejection is the
expected result.** The block checks for exit code 1, the mismatch message
and the absence of a new receipt.

```bash
if permansson-native "$work/changed.json" "$work/rejected.json" \
    --verify "$case_base.receipt" 2> "$work/rejected.log"; then
  echo "Unexpected acceptance of the old receipt" >&2
  false
else
  test "$?" -eq 1
  grep -F 'prior receipt has a different subject' "$work/rejected.log"
  test ! -e "$work/rejected.json"
fi
```

Now calculate and verify a new receipt for the changed model.

```bash
permansson-native "$work/changed.json" "$work/changed.receipt" > "$work/run.json"
permansson-native "$work/changed.json" "$work/changed.checked" \
  --verify "$work/changed.receipt" > "$work/checked-report.json"
cmp "$work/changed.receipt" "$work/changed.checked"
python - "$work" <<'PY'
import json, sys
from pathlib import Path
folder = Path(sys.argv[1])
result = json.loads((folder / "changed.receipt").read_bytes())["result"]
report = json.loads((folder / "checked-report.json").read_bytes())
print("max_tv", result["max_tv"], "verified_prior", report["verified_prior"])
PY
```

Expect **`max_tv 1/2 verified_prior True`**. Seeing 1 still tells you the
start was **b**. Seeing 0 is now consistent with either starting state.
Under treatment the probability of seeing 1 is 0 from **a** and 1/2 from
**b**. The baseline still gives distance 0. This result describes the
synthetic model you supplied. The [identified-model-set example](../apps/permansson/application-successor/docs/identified-model-set.md#try-the-installed-example)
shows why matching observations can leave a real intervention effect uncertain.

## Run the example collection

In the same installed environment, list the case keys, profiles and modes.
Choose a key from the **first** column. The example below runs two cases with
the same two-state process and a threshold of 1/2.

```bash
python -B -m permansson_app.successor_examples_v2 --list
examples_work=$(mktemp -d "$HOME/permansson-cases.XXXXXXXX")
for key in ct_endpoint_interval_numeric ct_killed_interval_numeric; do
  python -B -m permansson_app.successor_examples_v2 \
    --case "$key" --output "$examples_work/$key"
  python - "$examples_work/$key/$key.receipt" <<'PY'
import json, sys
from pathlib import Path
print(json.loads(Path(sys.argv[1]).read_bytes())["result"]["strict_threshold_decision"])
PY
done
```

| Question | Case | Decision |
| --- | --- | --- |
| Is the probability of being inside at time one greater than 1/2? | `ct_endpoint_interval_numeric` | `PROVED_GREATER` |
| Is the probability of staying inside the entire time greater than 1/2? | `ct_killed_interval_numeric` | `PROVED_AT_MOST` |

A path can leave and return. It contributes to the first probability only.
[Chapter 34](../paper2/v2.1.0/sections/C34.tex) explains the distinction.
See the [profile map](UNIFIED_INTEGRATION.md#select-a-candidate-profile) for
other questions, including exact arithmetic and conditional bounds.

To replay all 47 cases across 20 profiles, run this optional block.

```bash
all_work=$(mktemp -d "$HOME/permansson-all.XXXXXXXX")
python -B -m permansson_app.successor_examples_v2 --all --output "$all_work/results"
echo "$all_work/results/summary.json"
```

A successful run writes `summary.json` with `complete_catalogue=true`.
Each case has a `.request`, `.receipt` and `.checked` file. Receiving-source
cases also produce `.lean` files. A failed run can leave diagnostic files.
Choose a new directory before retrying.

The [runner](../apps/permansson/application-successor/docs/UNIFIED_INTEGRATION_V2.md#list-or-replay-the-packaged-examples)
records `lean_execution=NOT_EXECUTED`, `installed_qualification=false` and
`release_authorized=false`. These fields describe this calculation, even
when you used the published wheel. The matching [release manifest](https://github.com/HMarcusWH/PermanssonLean/releases)
records which software and platforms passed the installed checks.

## Optional source example

Does an intervention still change the outcome when the model is perturbed?
The next five steps compare two properties of the same four models. The
discrete calculation scores paths that stay inside a region. The clock
calculation scores presence in that region at time one. Each has its own bound.

### 1. Select one request

Start a fresh Bash session at the root of a Git checkout. Run these blocks in order.
The first block enables `set -e` to stop on errors. Use Linux x86-64 with CPython 3.12 or 3.13, working `pidfd_open`, `/usr/bin/prlimit`
and `libseccomp.so.2`. The example runs from source without installing the package
or building Lean. Use a temporary directory outside the checkout on a filesystem
that supports hard links.

```bash
set -e
py=python3.12  # or python3.13
app="$PWD/apps/permansson/application-successor"
work=$(mktemp -d)
echo "$work"
git rev-parse HEAD > "$work/commit.txt"
candidate=(env "PYTHONPATH=$app/src" "$py" -B -m permansson_app.successor_candidate_v2)
"$py" - "$app/src/permansson_app/data/successor_candidate_examples.v2.json" "$work" <<'PY'
import json, sys
from pathlib import Path

cases = json.loads(Path(sys.argv[1]).read_bytes())["cases"]
for mode in ("interval_numeric", "receiving_source"):
    request = cases["composed_" + mode]
    target = Path(sys.argv[2], mode + ".json")
    target.write_bytes(json.dumps(request, separators=(",", ":")).encode("utf-8"))
    print(target.name, request["profile"], request["mode"])
PY
```

Each file contains one `composition_graph` request. The [example catalogue](../apps/permansson/application-successor/src/permansson_app/data/successor_candidate_examples.v2.json)
contains 47 cases across 20 profiles. Only combinations listed in the
[registry](../apps/permansson/application-successor/src/permansson_app/candidate_registry_v2.py)
are accepted. The common [request schema](../apps/permansson/application-successor/src/permansson_app/data/schemas/successor_candidate_request.v2.schema.json)
covers `format`, `profile`, `mode` and `subject`. The chosen profile checks the subject.

### 2. Calculate and verify

The second positional argument names a **new receipt file**. Its parent
directory must exist. Standard output contains a separate run report with
the platform, resource usage and receipt digest. Keep both files.

```bash
"${candidate[@]}" "$work/interval_numeric.json" "$work/receipt.json" > "$work/run.json"
"${candidate[@]}" "$work/interval_numeric.json" "$work/replay.json" \
  --verify "$work/receipt.json" > "$work/replay-run.json"
cmp "$work/receipt.json" "$work/replay.json"
"$py" - "$work" <<'PY'
import hashlib, json, sys
from pathlib import Path

folder = Path(sys.argv[1])
raw = (folder / "receipt.json").read_bytes()
for name in ("run.json", "replay-run.json"):
    report = json.loads((folder / name).read_bytes())
    assert report["receipt_sha256"] == hashlib.sha256(raw).hexdigest()
    print(name, "verified_prior", report["verified_prior"])
receipt = json.loads(raw)
nodes = {n["id"]: n["receipt"] for n in receipt["result"]["nodes"]}
print("discrete", nodes["discrete"]["lower"])
print("clock", nodes["clock"]["approximate_margin_interval"],
      nodes["clock"]["strict_threshold_decision"])
print(receipt["status"]["interval"], receipt["status"]["lean_execution"])
PY
```

Expect silent `cmp` success and `verified_prior` changing from `False` to
`True`. The replay recomputes the receipt and checks the supplied JSON.
Timings can change between runs, so compare receipt files separately from reports.

### 3. Read the two conclusions

| Result | Interpretation for this example |
|---|---|
| `discrete` returns `31/50` | The path scores one only if all three marks are inside. Subtracting the two prefix error bounds of `19/100` each from the reference margin of `1` gives this lower bound. The computed approximate effect at both starts is `4/5`. |
| `clock` returns `[17411/55125, 2911/4900]` and `PROVED_GREATER` | This interval encloses the minimum absolute endpoint effect in the approximate model across two starting states and one mixture. Its lower endpoint exceeds the requested `1/4`. An interval straddling that threshold would leave the decision unresolved. |

The [graph](../apps/permansson/application-successor/src/permansson_app/composition_v2/graph.py)
checks that each calculation uses the same reference, intervention,
approximate and approximate-intervention models. It reports
`cross_property_transport=NOT_ASSERTED` because the two properties are evaluated
separately. The combined receipt keeps `ENCLOSURE_ONLY` and `NOT_EXECUTED`
for the interval and Lean execution fields. All [authority flags](../apps/permansson/application-successor/src/permansson_app/candidate_reports_v2.py)
stay false. A calculation receipt records the calculation. Source authentication,
installed qualification and release identity come from their separate records;
empirical identification and independent scientific acceptance remain separate
questions.

### 4. Check the request binding

Keep the original request bytes. Even a trailing newline changes
`request_bytes_sha256` while preserving `request_semantic_sha256`.
The interface should exit with status 1 when you replay the changed request.
The command below checks for the expected mismatch and verifies that the
failed run leaves no new receipt.

```bash
cp "$work/interval_numeric.json" "$work/changed.json"
printf '\n' >> "$work/changed.json"
if "${candidate[@]}" "$work/changed.json" "$work/rejected.json" \
  --verify "$work/receipt.json" 2> "$work/rejected.log"; then
  echo "Unexpected replay success" >&2
  false
else
  test "$?" -eq 1
  test ! -e "$work/rejected.json"
  grep -F 'prior receipt has a different subject' "$work/rejected.log"
fi
```

### 5. Inspect the optional Lean source

```bash
"${candidate[@]}" "$work/receiving_source.json" "$work/source.json" > "$work/source-run.json"
"$py" - "$work" <<'PY'
import hashlib, json, sys
from pathlib import Path

folder = Path(sys.argv[1])
receipt = json.loads((folder / "source.json").read_bytes())
source = receipt["generated_source"].encode("utf-8")
assert hashlib.sha256(source).hexdigest() == receipt["generated_source_sha256"]
(folder / "Composition.lean").write_bytes(source)
print(receipt["status"]["receiving_source"], receipt["status"]["lean_execution"])
PY
```

Expect `GENERATED_ONLY NOT_EXECUTED`. Inspect `checked_graph` in
`Composition.lean` for the conjunction of the two guarantees.
See the [research build guide](RESEARCH_BUILD.md) for the pinned Lean environment
and [native release qualification](VERIFYING_A_CHECKOUT.md#qualify-the-native-application-release)
for the separate execution and installed-artifact checks. Full portfolio
qualification retains its own [advanced handoff](operations/UNIFIED_INTEGRATION_HANDOFF.md).

## Troubleshooting

- **Platform refusal.** Check the [worker prerequisites](../apps/permansson/application-successor/src/permansson_app/single_worker.py)
  and whether your host permits the process restrictions. The native interface uses one bounded worker and disables external executable providers.
- **Existing output.** Start the [installed example](#first-replay) or the [source example](#1-select-one-request) again to get a new working directory. The module refuses to overwrite a receipt.
- **Input rejection.** Use a regular file, UTF-8 without a BOM, unique keys and exact rational strings where required. The [reader](../apps/permansson/application-successor/src/permansson_app/strict_json.py) rejects JSON floats. The request limit is 128 KiB.
- **Output limit.** The [entry point](../apps/permansson/application-successor/src/permansson_app/successor_candidate_v2.py)
  limits the receipt and report together to 1 MiB by default. Check for stricter local limits and reduce the problem size.
