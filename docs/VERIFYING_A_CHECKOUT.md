# Verify a PermanssonLean checkout

[Documentation](README.md) · [Capability map](UNIFIED_INTEGRATION.md) · [Proof guide](PROOF_GUIDE.md) · [Release guide](../release/unified-v2.1.0/README.md)

Choose the check that matches the claim. The commands below use Bash on Linux
from the root of a full Git clone. For the current manuscript source companion,
follow [v2.1.0 reproduction](../paper2/v2.1.0/README.md). The
[v2.0.1 guide](paper2/VERIFICATION.md) retains the older edition's commands.
For a published wheel, start with [the release checksums](../apps/permansson/application-successor/README.md#install-the-published-release).

## Choose the check

| Task | Checks to run | Completion condition |
|---|---|---|
| Make or review an ordinary source change | Focused existing tests for the changed behavior, then the applicable normal CI jobs | The changed behavior and required CI pass on the final revision; investigate failures and unexpected skips. |
| Release the native application | Source CI, reproducible wheel/source builds, installed tests on both supported Python minors, registered examples and generated-source byte bindings | The versioned native gate accepts the actual artifacts and executions; published downloads match the tag and manifest. The software manifest keeps Lean execution `NOT_EXECUTED`. |
| Revise the paper or reference | Statement/source index, exact computations, two clean typesetting builds, PDF/link/layout inspection | The publication manifest binds the checked sources and actual document bytes. |
| Claim the full integration/portfolio certificate | The separately selected source/composite, historical, host-kernel, provider and reviewer lanes below | Every requirement of that certificate is met with its own evidence; an incomplete campaign stays incomplete. |

Ordinary CI, a native software release and an author preprint do not require
completion of every optional provider or research programme. Existing full
certificate gates retain their meaning. Add a test when a change introduces a
behavior or fixes a concrete defect; repeating an unchanged broad campaign does
not expand a release's supported scope.

## Bind the source

Use a clean checkout with full history for the source and preservation checks
below and for final artifact qualification. Targeted development tests can run
while editing; they are observations of that working copy.
If `git rev-parse --is-shallow-repository` prints `true`, fetch the missing
history with `git fetch --unshallow origin`. A source archive lacks the Git
objects required to identify the baseline. Keep the output directory outside
every Git ancestor and keep this shell open for the following sections. A directory
outside this checkout can still be inside a parent repository; detached evidence
writers reject that location. A normal `/tmp` directory is suitable when it has
no Git ancestor and enough space for the selected run.

### Current checkout

Run the preservation check against the commit you are reviewing. If
`git status --short` lists changes, keep your edits and use a clean checkout
for this check.

```bash
git status --short
head_sha=$(git rev-parse HEAD)
tree_sha=$(git rev-parse 'HEAD^{tree}')
work=$(mktemp -d)
printf 'Commit %s\nTree %s\nReports %s\n' "$head_sha" "$tree_sha" "$work"
python3.13 -B -m verification.integrity.preservation \
  --repo . --candidate "$head_sha" --report "$work/preservation.json"
```

Expect exit code zero and `status=PASS` in `$work/preservation.json`. This check
compares Git objects against the accepted inventory. It does not compile Lean.

### Reproduce the release source

For current installations use the [0.4.1 instructions](../apps/permansson/application-successor/README.md#install-the-published-release).
Check out the tag named in the release manifest and compare `git rev-parse HEAD 'HEAD^{tree}'`
with its recorded commit and tree before [qualifying the build](#qualify-the-native-application-release).

The historical example below reproduces [0.3.0](../apps/permansson/application-successor/README.md#install-030).
For a build from source, keep the same Bash session as above. This block
makes a separate clone and checks both the tag and the exact source tree.
It needs GitHub access. Use a fresh directory for each attempt.

```bash
(
  set -e
  git clone --no-checkout https://github.com/HMarcusWH/PermanssonLean.git "$work/app-030"
  cd "$work/app-030"
  git checkout --detach permansson-app-v0.3.0
  test "$(git rev-parse HEAD)" = 399623db9407083eb9edebc9df31f9c349efe479
  test "$(git rev-parse 'HEAD^{tree}')" = 92080efc4b0613ff40da19eba8585bc2c3840c07
  git show c5a36cd6:PermanssonResearch.lean > "$work/november.lean"
  git diff --stat c5a36cd6 HEAD -- PermanssonResearch.lean
)
```

On success the diff shows the change in research imports since the
[November guide](archive/GUIDE_HISTORY.md). Compare `$work/november.lean`
with `$work/app-030/PermanssonResearch.lean` or [today’s import list](../PermanssonResearch.lean).
If either identity differs, check the tag against the [published release](https://github.com/HMarcusWH/PermanssonLean/releases/tag/permansson-app-v0.3.0)
before drawing conclusions. For the two builds, follow the
[0.3.0 release procedure](https://github.com/HMarcusWH/PermanssonLean/blob/permansson-app-v0.3.0/apps/permansson/application-successor/docs/RELEASE_ACCEPTANCE.md)
**from `$work/app-030`** and compare both outputs with the published
checksums. Return to your original checkout for the remaining checks.
A later documentation change can affect package contents.

### Optional historical V2 census

To reproduce the [PR #164 merge](https://github.com/HMarcusWH/PermanssonLean/commit/80a093c892fbaca2f6f4e3fbd479c52ea95af561),
run the following block in the same shell. It creates a separate local clone
and leaves your current checkout in place. The V2 census protects the earlier
publisher, application metadata and release directory. It rejects the native
0.3.0 source by design.

```bash
(
  set -e
  historical_head=80a093c892fbaca2f6f4e3fbd479c52ea95af561
  historical_tree=94f67e78cbb804ea4c49f3e10a30087898c18feb
  git clone --no-checkout . "$work/pr164"
  cd "$work/pr164"
  git checkout --detach "$historical_head"
  test "$(git rev-parse 'HEAD^{tree}')" = "$historical_tree"
  python3.13 -B -m verification.research.unified_source_census \
    --head "$historical_head" --tree "$historical_tree" --output "$work/census-pr164.json"
)
```

Expect exit code zero and `protected_source=PRESERVED`, 862 research modules
and 31 work packages in `$work/census-pr164.json`. If a historical object is
missing, check the clone history and the recorded baseline.

**Historical diagnostics.** The [localized-prefix verifier](../verification/research/localized_prefix_support.py)
compares files against its own PR #79 baseline. On the #156 merge its
`inspect_repo` check reports twelve changed workflow and verification paths.
To investigate `original provider objects changed`, compare the reported
paths with the base of your pull request and reproduce the check at its
historical revision. Preserve the original verifier and its evidence.

## Check the current documents

Use the [archive inventory](archive/INVENTORY.md) for a document comparison
and the [source register](archive/SOURCES.md) for historical files.
The current edition has its own source index and reproduction route. Run the
read-only check and exact example from the repository root:

```bash
python3.13 -B paper2/v2.1.0/build_index.py
python3.13 -B paper2/v2.1.0/computations/unified_exact.py
```

Follow the [v2.1.0 publication instructions](../paper2/v2.1.0/README.md) for two
clean PDF builds, source companion construction and actual rendered-page review.
Regenerate indexes only after an intentional source change and inspect the diff.
Do not treat successful typesetting as a Lean or independent-review result.

### Preserved December candidate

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

**Native application source** checks require the Linux environment in the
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
**unified V2 interface**, [run the two-part example](APPLICATION_WALKTHROUGH.md)
and try the deliberate input mismatch, or reproduce its packaged collection:

```bash
PYTHONPATH="$PWD/$app/src" "$py" -B -m permansson_app.successor_examples_v2 --list
PYTHONPATH="$PWD/$app/src" "$py" -B -m permansson_app.successor_examples_v2 \
  --all --output "$work/v2-examples"
```

The 47-case summary records computation/receipt agreement and leaves Lean
execution and installed qualification false. Those request-level fields remain
conservative even in a qualified package. A source test leaves wheel and
source-distribution qualification to the [native installed runner](#qualify-the-native-application-release).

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
`main` and pushes to `main` at the #164 baseline. The manual application release
workflow is a separate artifact-publishing route.

| Workflow | Inspect |
|---|---|
| [Lean](../.github/workflows/lean.yml) | Default target, transitive axioms and forbidden placeholders |
| [Research Lean](../.github/workflows/research-lean.yml) | Research build, axioms, regressions, D0 reports, core rebuild, direct imports and placeholder checks. C10 release evidence is specific to pull requests. |
| [Application contract](../.github/workflows/application.yml) | Historical validator, example regeneration and application gate on Ubuntu and Windows |
| [Executable verification](../.github/workflows/verification.yml) | Runs 17–30, repository gate and historical script syntax |
| [Research integrity](../.github/workflows/research-integrity.yml) | Protected objects, TeX export and historical archive replay |
| [Integrity portability](../.github/workflows/research-integrity-portability.yml) | Windows Git, preservation and isolated import tests |

## Qualify the native application release

Use the application [release acceptance guide](../apps/permansson/application-successor/docs/RELEASE_ACCEPTANCE.md)
and the versioned [native release policy](../verification/application_successor/native_release_policy.v2.json).
The [installed qualifier](../verification/application_successor/native_installed_qualification.py)
and [native release gate](../verification/application_successor/native_release_gate.py)
receive actual builds and execution records. They are separate from the
preserved full-portfolio V2 qualifier.

The release matrix covers Linux x86-64 on CPython 3.12 and 3.13. It checks a
direct wheel and a wheel rebuilt from the source distribution on each minor:
four installation routes. Each route must use the installed package, retain
the established numeric behavior and reproduce all 47 native examples and 44
research operations. The four routes yield 188 native and 176 research executions.
Each request and receipt must agree with the corresponding evidence. Generated receiving subjects are compared as exact source
bytes. A separate claimed Lean execution requires actual compiler evidence for
the subject, source and hypotheses; the native software release gate does not
make that claim and retains `NOT_EXECUTED`.

The manual [application-release workflow](../.github/workflows/application-release.yml)
builds, qualifies and gates the exact selected main revision before its publishing
job. Its four application assets are the wheel, source distribution,
`SHA256SUMS` and `release-manifest.json`. Paper and reference artifacts belong to
their own publication release. Verify downloaded bytes and the tag's source
commit after publishing. A successful example runner or build alone is not the
native release gate.

<a id="qualify-the-final-selected-source"></a>

## Advanced full-portfolio qualification

Use this route when the intended claim is the full selected-source/portfolio
certificate. It is not the default completion rule for a documentation edit or
the narrower native release. Finish all source, catalogue, PDF and manifest
edits before selecting the certificate's commit. Use the [canonical replay order](operations/UNIFIED_INTEGRATION_HANDOFF.md#source-identities-and-replay-order)
and [environment preparation](operations/UNIFIED_INTEGRATION_HANDOFF.md#prepare-the-replay-environment)
for source, foundation, installed and historical-case execution. Both Lean roots
must be built before freeze. All writing generators run before the final commit.

For the original V2 source qualifier, require the exact selected commit/tree, `phase=all`,
`local_complete=true`, and exactly five PASS observations: `PermanssonLean`,
`PermanssonResearch`, `kernel_types`, `research`, `application`. Inspect selected
method identities and the retained hashes. Its process can exit zero after
recording a failed or blocked observation; the top-level status alone is not
the success predicate. The [verification index](../verification/research/README.md)
states the distinct contracts for the other lanes.

The [V3 composite receiver](operations/UNIFIED_COMPOSITE_RECEIVER_V3.md), merged
in #164, can reconcile qualifying local compiler/method records and separately
authenticated hosted observations from explicit origins. It preserves literal
local skips and the original V2 verdict. A partial or rejected supervisor
observation does not become a pass when received by the new format.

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
follow the [remaining checks](UNIFIED_INTEGRATION.md#what-remains-to-verify).
