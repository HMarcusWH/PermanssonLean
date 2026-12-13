# Permansson offline evaluation

This private kit runs the opt-in v2 application on Linux x86-64. The viewer shows recorded results without executing code from the wheel. The launcher can replay the 47 reference requests or evaluate a different local model using the same installed interface.

The application remains a development candidate. Keep generated kits outside the checkout and private. The application wheel has no license declaration. Dependency wheels retain their supplied notices, and `third-party/records.json` indexes copies checked against the wheel records. Distribution permissions and completeness of component notices require separate review.

Use the [application guide](../../apps/permansson/application-successor/docs/UNIFIED_INTEGRATION_V2.md)
for source or installed-module execution. The [operator handoff](../../docs/operations/UNIFIED_INTEGRATION_HANDOFF.md)
defines source and installed qualification; the [operations index](../../docs/operations/README.md)
routes the dated replay records. A new kit must use the final qualified source
and artifacts of that replay, including after the merged #162 baseline.

## Build from a verified delivery

From the repository root, use CPython 3.12 or 3.13 and the standard library. Point `DELIVERY` at the trusted, extracted local v2 delivery directory containing `artifact_inventory.v2.json` and `qualification.json`. Set `WHEELHOUSE` to a directory with the eight runtime wheels named in `build.py`, including both Linux x86-64 versions of rpds-py. The checkout supplies the pinned application runtime lock. No command here downloads dependencies.

For the retained PR 159 snapshot at `378899f886b2a4091561897c47f4689362b76e3c`, run

```bash
python3.13 -I -B tools/offline_evaluation/build.py --reference \
  --delivery "$DELIVERY" --wheelhouse "$WHEELHOUSE" --output ../offline-kit
```

For another previously verified delivery of the same native scope, use all four expected hashes from independently checked records. Never take the expected hashes from an unverified download. A merge creates a different source identity even when it preserves the tree. Rebuild and qualify the application at that commit first.

For a new replay, record the four expected identities together:

| Builder input | Record to verify independently |
| --- | --- |
| `--head` | Final selected source commit from the installed qualification's source record |
| `--tree` | That commit's Git tree, matching the same qualification and artifact inventory |
| `--inventory-sha256` | SHA-256 of the retained `artifact_inventory.v2.json` |
| `--wheel-sha256` | SHA-256 of the named development wheel, matching both builds and normalized-sdist rebuilds |

The retained `--reference` constants above identify PR159 only. Do not replace
them with a later source while keeping the old inventory or wheel hashes.

```bash
python3.13 -I -B tools/offline_evaluation/build.py \
  --head "$EXPECTED_COMMIT" --tree "$EXPECTED_TREE" \
  --inventory-sha256 "$EXPECTED_INVENTORY_SHA256" --wheel-sha256 "$EXPECTED_WHEEL_SHA256" \
  --delivery "$DELIVERY" --wheelhouse "$WHEELHOUSE" --output ../offline-kit
```

The builder checks local inventory membership, byte lengths and hashes, the source identity, both repeat builds and both normalized wheels. All four installation routes and interpreter combinations must agree with the frozen request and receipt hashes. A changed example, registry scope, runtime lock or dependency needs a separate review. This tool cannot authenticate a build host, replace the original qualification or approve a release. Retain the printed digest of `SHA256SUMS` separately.

The accepted input is the selected-native installed report with status
`SELECTED_NATIVE_INSTALLED_EXECUTED_FULL_RELEASE_BLOCKED`, explicit remaining
full-qualification blockers, and all authority fields false. A general source
test report is not that contract. Retain the installed `qualification.json`,
artifact inventory, wheel/sdist hashes, exact 47-case receipts, generated kit
manifest and kit replay summary as separate evidence objects.

## Three ways to inspect or execute

| Interface | What it does |
| --- | --- |
| Generated `Permansson-47-Examples.html` | Read-only display of the retained requests, results and receiving source |
| Generated kit's `evaluate.py` | Install the local hash-locked wheel in a temporary environment and run the bounded application |
| Installed `permansson_app.successor_examples_v2` module | List, replay one, or replay all examples already present in the selected installed package |

The repository's `viewer.html` is a builder template with replacement markers;
open the generated HTML for an actual delivery. The kit launcher and installed
module runner have different arguments and summaries. Follow the
[module-runner instructions](../../apps/permansson/application-successor/docs/UNIFIED_INTEGRATION_V2.md#list-or-replay-the-packaged-examples)
for `--list`, `--case` and `--all`. Neither route compiles generated Lean source.

## Inspect or replay the examples

From the generated kit, compare `sha256sum SHA256SUMS` with the separately retained digest and run `sha256sum -c SHA256SUMS`. Open `Permansson-47-Examples.html` in a browser to inspect requests, results and receipts. The 17 receiving examples display generated Lean source. Neither the viewer nor the launcher compiles that text.

To execute the application, use an unprivileged Linux x86-64 account with CPython 3.12 or 3.13, venv, ensurepip, `/usr/bin/prlimit`, `libseccomp.so.2`, pidfds and support for the native worker filters. Choose fresh sibling output directories on a filesystem that supports hard links and execution of a Python virtual environment.

```bash
python3.13 -I -B evaluate.py --list
python3.13 -I -B evaluate.py --case history_exact_numeric --output ../history
python3.13 -I -B evaluate.py --output ../replay
python3.13 -I -B evaluate.py --model history-half.json --output ../changed
```

In the original history model, treatment in state **b** always emits mark 1. In `history-half.json`, marks 0 and 1 are equally likely. The baseline emits 0. Compare `../history/history_exact_numeric.receipt` with `../changed/result.json`. The maximum total variation distance falls from **1 to 1/2** and the two states remain distinguishable. This conclusion is specific to the stated finite model.

For your own trusted model, edit a copy of the JSON request outside the kit. Keep rational probabilities as strings and make each row sum to one. The launcher installs only local hash-locked wheels into a temporary environment. It uses the bounded native worker twice and verifies the first receipt on the second run. Only unmodified reference cases count toward the 47 byte matches. Successful runs write `summary.json` with both worker reports. Discard any partial directory from a failed run.

The scope is 20 native profiles and 30 profile and mode pairs under `single_worker_no_fork`. External process providers remain disabled. Local replay does not test the 31 privileged aggregate containment controls, confer independent certification, establish empirical identification or change any workflow, tag or registry.

## Test from the repository root

Use the verified reference delivery for the Python integration tests. Omit `--execute` to skip installing and running the application. The optional Node.js test reads the generated kit, compares every displayed record with its source files and exercises the viewer controls with a simulated DOM. Browser layout requires separate inspection.

```bash
python3.13 -I -B tools/offline_evaluation/test_offline.py \
  --delivery "$DELIVERY" --wheelhouse "$WHEELHOUSE" --execute
node tools/offline_evaluation/test_viewer.cjs ../offline-kit
```

## Viewer source

The [HTML template](viewer.html) is the source used by the kit builder. A built
kit binds its actual artifacts and receipts; opening the template alone does
not produce or qualify an evaluation.
