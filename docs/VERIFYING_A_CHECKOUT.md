# Verify a PermanssonLean checkout

[Documentation](README.md) · [Candidate map](UNIFIED_INTEGRATION.md) · [Proof guide](PROOF_GUIDE.md) · [Operator handoff](operations/UNIFIED_INTEGRATION_HANDOFF.md)

Choose the check that matches the claim. The commands below use Bash on Linux
from the root of a full Git clone. For the published manuscript ZIP, follow
[the v2.0.1 reproduction guide](paper2/VERIFICATION.md) instead. For the
published wheel, start with [the release checksums](../apps/permansson/application-successor/README.md#install-the-published-release).

## Bind the source

Use a clean checkout with full history for the source and preservation checks.
If `git rev-parse --is-shallow-repository` prints `true`, fetch the missing
history with `git fetch --unshallow origin`. A source archive lacks the Git
objects required to identify the baseline. Keep the output directory outside
every Git ancestor and keep this shell open for the following sections. A directory
outside this checkout can still be inside a parent repository; detached evidence
writers reject that location. A normal `/tmp` directory is suitable when it has
no Git ancestor and enough space for the selected run.

```bash
git status --short
head_sha=$(git rev-parse HEAD)
tree_sha=$(git rev-parse 'HEAD^{tree}')
work=$(mktemp -d)
printf 'Commit %s\nTree %s\nReports %s\n' "$head_sha" "$tree_sha" "$work"
python3.13 -B -m verification.research.unified_source_census \
  --head "$head_sha" --tree "$tree_sha" --output "$work/census.json"
python3.13 -B -m verification.integrity.preservation \
  --repo . --candidate "$head_sha" --report "$work/preservation.json"
```

Check the exit codes and read both reports. At the [#162 merge](https://github.com/HMarcusWH/PermanssonLean/commit/77e990cdd780df9a717ce207e7ad2ea90fe3c610)
the census should show `protected_source` as `PRESERVED`, 862 research modules
and 31 work packages. The preservation check compares Git objects against
the accepted inventory. Neither command compiles Lean. If a historical object
is missing, check the clone history and the recorded baseline before changing
any file. For a dirty worktree, use a separate clean checkout and retain your edits.

**Historical diagnostics.** The [localized-prefix verifier](../verification/research/localized_prefix_support.py)
compares files against its own PR #79 baseline. On the #156 merge its
`inspect_repo` check reports twelve changed workflow and verification paths.
To investigate `original provider objects changed`, compare the reported
paths with the base of your pull request and reproduce the check at its
historical revision. Preserve the original verifier and its evidence. The
current census and preservation commands above test different inventories.

## Check the candidate documents

These commands read the tracked inputs. Run them before considering any catalog
refresh. Regeneration with `--write` would change the evidence being checked.

```bash
python3.13 -B -m verification.research.novelty_catalog_v2
python3.13 -B -m verification.research.next_edition_concordance
python3.13 -B paper2/next-edition-candidate/update_manifest.py
python3.13 -B paper2/next-edition-candidate/computations/unified_exact.py
```

At the December candidate, expect 165 numbered items, 37 manuscript chapters,
54 guide chapters and 56 case keys. The [manifest check](../paper2/next-edition-candidate/update_manifest.py)
verifies existing PDF and source bindings. It does not typeset either document.
For two clean builds and rendered-page inspection, use the [publication instructions](../paper2/next-edition-candidate/README.md#reproduction).
The exact example reports `joint_TV` of `1` even though the two distributions
have equal marginals. Read [chapter 32](../paper2/next-edition-candidate/sections/C32.tex)
for why a joint observation matters.

## Test the application and examples

Use CPython 3.13 with venv and pip. The first two requirements files pin the
successor's build and test environments. The test lock includes the runtime
lock. The other requirements install the historical application and numerical
suite dependencies. For a local offline run, use a prepopulated wheel directory
with `PIP_NO_INDEX=1` and `PIP_FIND_LINKS` pointing to it. If your Python
installation lacks `ensurepip`, use `uv venv --seed --python 3.13 "$work/venv"`
in place of the first command below, or install your distribution's venv support.

```bash
python3.13 -m venv "$work/venv"
py="$work/venv/bin/python"
app=apps/permansson/application-successor
"$py" -m pip install --require-hashes -r "$app/requirements-build.lock" -r "$app/requirements-test.lock"
"$py" -m pip install -r application/requirements.txt -r verification/destructive/suite/requirements.txt
```

Run the block for your task. Each command should exit zero. Keep the results
for the revision you tested.

**Report validation and numerical regression** use the historical fixtures.
The suite writes ignored logs and result files. The fixture check compares
examples without overwriting them.

```bash
"$py" -B -m unittest discover -s application/tests
"$py" -B application/examples/build_examples.py
"$py" -B verification/application_gate.py
"$py" -B verification/destructive/suite/run_all.py
"$py" -B verification/repository_gate.py
```

**Successor source and candidate** checks require the Linux environment in the
[walkthrough](APPLICATION_WALKTHROUGH.md). The inventory checks the tracked
paths. The scope catalog discovers the selected methods. Only the test commands
execute the specified suites.

```bash
"$py" -B "$app/scripts/inventory.py" --check
"$py" -B -m verification.research.unified_scope_catalog_v2
"$py" -B -m unittest discover -s "$app/tests" -p 'test_*.py'
"$py" -B -m unittest verification.research.test_equilibrium_path_v2 verification.research.test_clock_margin_v2
```

**One stable-interface example from source.** This private-stage game has
value one. The checker verifies both sides of the saddle condition. Keep the
profile receipt and its independent check together.

```bash
PYTHONPATH="$PWD/$app/src" "$py" -B -m permansson_app resources --full \
  --output "$work/resources" > "$work/resources.json"
PYTHONPATH="$PWD/$app/src" "$py" -B -m permansson_app finite-private-stage \
  "$work/resources/examples/private_stage.v1.json" --output "$work/game"
cat "$work/game/independent_check.json"
```

Expect `PASS`, `BOTH_SIDES_CHECKED` and `lean_status=NOT_EXECUTED`. For the
**separate V2 candidate**, [run the two-part example](APPLICATION_WALKTHROUGH.md)
and try the deliberate input mismatch, or reproduce its packaged collection:

```bash
PYTHONPATH="$PWD/$app/src" "$py" -B -m permansson_app.successor_examples_v2 --list
PYTHONPATH="$PWD/$app/src" "$py" -B -m permansson_app.successor_examples_v2 \
  --all --output "$work/v2-examples"
```

The 47-case summary records computation/receipt agreement and leaves Lean
execution and installed qualification false. A source test leaves wheel and
source-distribution qualification to the [installed runner](operations/UNIFIED_INTEGRATION_HANDOFF.md#installed-artifacts-and-predecessor-anchors).

## Check proofs and CI

Build the [two Lake targets](RESEARCH_BUILD.md) with the pinned toolchain.
Once both are available, use the same environment above to run the full
research suite. Allow time for compiler-backed tests and start from a clean
full clone. Check [dependency preparation](operations/UNIFIED_INTEGRATION_HANDOFF.md#legacy-hosted-research-regression-dependency-preparation)
if test discovery fails. Inspect failures and skipped tests before reporting
coverage.

```bash
lake exe cache get
lake build
lake build PermanssonResearch
"$py" -B -m unittest discover -s verification/research -p 'test_*.py' -v
```

On [GitHub Actions](https://github.com/HMarcusWH/PermanssonLean/actions),
match the event, commit, job, attempt and conclusion. A pull request checks
a synthetic merge with base and head identities. Read the push runs on the
actual merge commit separately. The [source context](../verification/integrity/ci_context.py)
records those distinctions. Six workflows cover ordinary pull requests into
`main` and pushes to `main` at the #162 checkpoint.

| Workflow | Inspect |
|---|---|
| [Lean](../.github/workflows/lean.yml) | Default target, transitive axioms and forbidden placeholders |
| [Research Lean](../.github/workflows/research-lean.yml) | Research build, axioms, regressions, D0 reports, core rebuild, direct imports and placeholder checks. C10 release evidence is specific to pull requests. |
| [Application contract](../.github/workflows/application.yml) | Historical validator, example regeneration and application gate on Ubuntu and Windows |
| [Executable verification](../.github/workflows/verification.yml) | Runs 17–30, repository gate and historical script syntax |
| [Research integrity](../.github/workflows/research-integrity.yml) | Protected objects, TeX export and historical archive replay |
| [Integrity portability](../.github/workflows/research-integrity-portability.yml) | Windows Git, preservation and isolated import tests |

## Qualify the final selected source

For a new documentation/replay PR, finish all source, catalogue, PDF and manifest
edits before selecting its commit. Use the [canonical replay order](operations/UNIFIED_INTEGRATION_HANDOFF.md#source-identities-and-replay-order)
and [environment preparation](operations/UNIFIED_INTEGRATION_HANDOFF.md#prepare-the-replay-environment)
for source, foundation, installed and historical-case execution. Both Lean roots
must be built before freeze. All writing generators run before the final commit.

For the source qualifier, require the exact selected commit/tree, `phase=all`,
`local_complete=true`, and exactly five PASS observations: `PermanssonLean`,
`PermanssonResearch`, `kernel_types`, `research`, `application`. Inspect selected
method identities and the retained hashes. Its process can exit zero after
recording a failed or blocked observation; the top-level status alone is not
the success predicate. The [verification index](../verification/research/README.md)
states the distinct contracts for the other lanes.

Keep the final evidence detached from the selected commit. Committing a new
receipt changes the head, so a later tracked edit requires a newly selected
source and matching replay. Record PR source and eventual merged-source CI
separately. Actual host/provider limitations and independent review decisions
remain explicit in their own records.

For a handoff, record the commit and tree, platform, interpreter and compiler
versions, exact commands, exit codes and links to completed runs. Distinguish
local failures, queued jobs, skipped steps and successful executions. The
[operations index](operations/README.md) explains the separate workflow,
review and activation decisions. For a provider or publication decision,
follow the [candidate's outstanding checks](UNIFIED_INTEGRATION.md#what-remains-to-verify).
