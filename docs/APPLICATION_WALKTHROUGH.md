# Run and replay the unified application

[Documentation index](README.md) · [Application boundary](APPLICATION_BOUNDARY.md) · [Unified profiles](UNIFIED_INTEGRATION.md#select-a-candidate-profile) · [Proof guide](PROOF_GUIDE.md#trace-a-calculation-to-the-theorem)

Does an intervention still change the outcome when the model is perturbed?
This example answers two versions of that question using the same four models.
The discrete calculation scores paths that stay inside a region. The clock
calculation scores presence in that region at time one. Each has its own bound.

The 0.3.0 package exposes this V2 request interface as **`permansson-native`**.
The worked example below also runs directly from a source checkout. Follow the
[installation guide](../apps/permansson/application-successor/README.md) to select
and verify a published package; a prepared 0.3.0 source is not itself a published
asset. The established `permansson-app` commands retain their 26-profile interface.
For a report against the draft Application Standard, use the [report validator](../application/README.md).

## Use an installed package

In the environment containing a verified 0.3.0 installation, list or run the
packaged examples without setting `PYTHONPATH`:

```bash
python -B -m permansson_app.successor_examples_v2 --list
examples_work=$(mktemp -d)
python -B -m permansson_app.successor_examples_v2 --all --output "$examples_work/all"
```

For a saved request, choose new output paths whose parent directory already exists:

```bash
permansson-native request.json receipt.json
permansson-native request.json checked.json --verify receipt.json
```

The second command recomputes and compares the receipt. It does not install a
compiler or claim a theorem run. The module name `successor_candidate_v2` and
the V2 wire identifiers remain valid compatibility names for the same interface.

## Run the example collection

After selecting the Linux/Python environment described in step 1, the repository
runner can list or reproduce the packaged cases without extracting JSON by hand.
Run from the repository root; the temporary parent exists and each output is new.

```bash
app="$PWD/apps/permansson/application-successor"
examples_work=$(mktemp -d)
PYTHONPATH="$app/src" python3.13 -B -m permansson_app.successor_examples_v2 --list
PYTHONPATH="$app/src" python3.13 -B -m permansson_app.successor_examples_v2 \
  --case scalar_exp --output "$examples_work/scalar"
PYTHONPATH="$app/src" python3.13 -B -m permansson_app.successor_examples_v2 \
  --all --output "$examples_work/all"
```

Select exactly one of `--list`, `--case` or `--all`. Listing forbids `--output`;
case/all requires it. Requests, receipts and independent checked receipts are
retained, with `.lean` files for receiving-source cases. `summary.json` appears
only after all selected cases agree; failed attempts can retain diagnostics.
The summary keeps `lean_execution=NOT_EXECUTED`, `installed_qualification=false`
and `release_authorized=false`. These are conservative fields in a request-level
report, including when a qualified package produced it. The separate
[native release manifest and installed qualification](VERIFYING_A_CHECKOUT.md#qualify-the-native-application-release)
identify the artifact and software checks. A claimed receiving execution needs
its own compiler receipt; running the examples does not authorize their own
release or change `NOT_EXECUTED` into a theorem result.
The [application guide](../apps/permansson/application-successor/docs/UNIFIED_INTEGRATION_V2.md)
defines the outputs and the [offline guide](../tools/offline_evaluation/README.md)
describes delivery from qualified artifacts.

## 1. Select one request

Run the blocks in order in the same Bash session from the repository root.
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

## 2. Calculate and verify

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

## 3. Read the two conclusions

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

## 4. Check the request binding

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

## 5. Inspect the optional Lean source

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
- **Existing output.** Repeat step 1 with a fresh temporary directory. The module refuses to overwrite a receipt.
- **Input rejection.** Use a regular file, UTF-8 without a BOM, unique keys and exact rational strings where required. The [reader](../apps/permansson/application-successor/src/permansson_app/strict_json.py) rejects JSON floats. The request limit is 128 KiB.
- **Output limit.** The [entry point](../apps/permansson/application-successor/src/permansson_app/successor_candidate_v2.py)
  limits the receipt and report together to 1 MiB by default. Check for stricter local limits and reduce the problem size.
