# Unified integration handoff

**Scope of this runbook.** This is the preserved full-portfolio candidate
qualification route, including the original V2 source/artifact contracts and
their historical anchors. Application 0.4.1 follows the separate
[native release guide](../../apps/permansson/application-successor/docs/RELEASE_ACCEPTANCE.md) and
[native installed qualification](../VERIFYING_A_CHECKOUT.md#qualify-the-native-application-release).
The paper and reference follow [v2.1.0 publication](../../paper2/v2.1.0/README.md).
Ordinary source changes use [checks by purpose](../VERIFYING_A_CHECKOUT.md#choose-the-check).
For the original V2 source freeze and staged workflow inspection, use the
pre-release merge of PR #164, `80a093c892fbaca2f6f4e3fbd479c52ea95af561`,
with its full history. The V2 census rejects the native release because the
application publisher, package metadata and release directory have changed.
Do not apply a frozen 0.2.0 candidate overlay to the current native source or interpret
a native release as completion of this broader certificate.

[Operations index](README.md) · [Current integration map](../UNIFIED_INTEGRATION.md) ·
[Research index](../research/README.md) · [Verification lanes](../../verification/research/README.md)

## Source identities and replay order

PR [#162](https://github.com/HMarcusWH/PermanssonLean/pull/162) is merged at
`77e990cdd780df9a717ce207e7ad2ea90fe3c610` (tree
`282c13b4d31642a91fdb8d84c4a943af2896a02f`). Its ordered parents are base
`b7627384f840f6a922423b8e8c1a69a7062c9566` and PR head
`ac3bd899b018a4acb260a764d53213828c83c1ed`. A replay of this merge establishes
observations about that merge only. A subsequent documentation PR must select
its own final committed head **H** and tree. Its eventual real merge **M** is a
third identity; it is unavailable before the merge.

Use the following order for a new candidate:

1. Prepare interpreters, the pinned Lean distribution, dependencies, historical
   checkouts and detached output storage. Decide whether this is a warm local
   technical replay or a separately instrumented cold workflow rehearsal.
2. Finish all tracked documentation, source, catalogue and rendered-document
   edits. Run writing generators and review their diffs before committing H.
3. Build both Lean roots, check the source inventories, commit H and verify the
   clean checkout. Freeze H only after the actual dependency objects exist.
4. Execute the full source qualification, live foundation fixtures, installed
   distribution matrix and historical declaration export against H. Keep their
   different result predicates and scope limits; inspect the reports below.
5. Retain reports, logs, digests and CI/PR evidence outside Git checkouts.
   Linking detached evidence in PR discussion does not change H. Any further
   tracked correction creates H2 and requires a new freeze and affected replay;
   a receipt for H must never be relabelled as evidence for H2.
6. After a later real merge, collect its genuine event identities and replay M
   before a merged-source claim or case-review intake. Independent decisions
   require actual reviewers; running these commands cannot create them.

The original PR #154/#155 anchors, dated recovery notes and saved observations
remain historical inputs. Their older draft or merge instructions are not
current approval requirements. See the [recovery chronology](../../research/post_v201/unified_integration/README.md#recovery-chronology)
and [observation index](../../research/post_v201/unified_integration/observations/README.md).

## Rehearsing the candidate

In an isolated environment with the candidate wheel installed, run the
following commands from outside the source tree. Use a fresh output path
for each invocation.

```sh
python -I -B -m permansson_app.successor_examples_v2 --list
python -I -B -m permansson_app.successor_examples_v2 --case scalar_exp --output one-example
python -I -B -m permansson_app.successor_examples_v2 --all --output all-examples
```

The last command computes and verifies the packaged requests and writes a
summary only after the entire selection agrees. The receipt records that
Lean has yet to run. Use the installed qualifier for compiler checks and
comparison of both wheel routes on both Python minors. Public dispatch,
the current release and the set of enabled backends remain unchanged.

After the research and application methods both pass, the unified runner
writes `control_execution.v2.json` alongside `qualification.json`. Match
the recorded digests to the method files and the frozen selection. Review
each row's assertion and scope before drawing conclusions. The five real
kernel controls need separate observations. A method shared by several
rows supplies evidence only for the assertions it actually exercises.

* [Historical case intake](HISTORICAL_CASE_REVIEW_V2.md) binds each
  review to the actual merge and prior PR context. A draft rehearsal cannot
  issue a post-merge decision.
* [Provider review](XCOMP_BACKEND_REVIEW_V2.md) describes the evidence
  needed to use a reviewed backend for candidate qualification.
* [Replay timing](UNIFIED_REPLAY_BUDGET_V2.md) separates the configured
  limits from a measured cold run. The proposed workflow remains inactive.
* [Publication review](PUBLICATION_SEMANTIC_REVIEW_V2.md) records the scope
  of the mathematical statements and remaining primary-source comparisons.

### Reading the shared assertions

The 225 direct links in the [control map](../../research/post_v201/unified_integration/control_crosswalk.v2.json)
name 212 distinct methods. Each pair below shares exactly one method.
Use the separate assertions below when assessing that method's reach.
Other methods on the same rows remain required. The 178 ordinary rows
record the scope exercised, three rows need additional review and five
depend on a real kernel. The counts describe the selection before execution.

| First control | Assertion exercised | Second control | Assertion exercised |
| --- | --- | --- | --- |
| I02.D01 | Duplicate object keys fail decoding. A second test handles rational reduction. | I02.D02 | A lone surrogate and invalid UTF-8 fail. Ordering has its own test. |
| I03.D03 | Reusing a consumed nonce fails. | I03.D06 | A valid signature leaves execution and independent review unauthorized. |
| I05.D07 | Failed execution yields no result or accepted certificate. | I06.D05 | Overflow and timeout leave infeasibility undecided. |
| I11.D03 | A shortened transported prior fails. | I11.D04 | An injected self-edge, rule list or executable fails. This tests the fixed graph interface. |
| I13.D03 | A changed clock rate invalidates replay. | I13.D06 | Changing the original transition weights breaks the process correspondence. |
| I15.D03 | An unknown selected action fails. | I15.D04 | Attaching an action map indexed by the hidden state fails. |
| I17.D01 | Changing a matrix cell or dropping the last comparison value fails. | I17.D02 | Cutting a full matrix down to two states fails. |
| I17.D03 | Substituting the global learner fails. | I17.D06 | A 17th component or an out-of-range payoff fails. |
| I21.D03 | Substituting wheel payload bytes fails. | I21.D04 | Omitting a packaged resource fails. Two additional checks cover locks. |
| I21.D05 | The same receipt fails after a one-byte request change. | I27.D05 | Changing generated source or the receiving goal digest breaks replay. |
| I24.D02 | Replacing the later D8 key with the original D-08 key fails. | I26.D04 | The two criterion digests differ. Printed labels need separate inspection. |
| I26.D01 | A fabricated C32 theorem name fails lookup. The actual hypotheses require comparison. | I26.D04 | The incorrect C32 source label fails inventory construction. |
| I26.D02 | Inserting active application support into the crosswalk fails. | I26.D06 | Adding fabricated review or publication approval also fails. |

## Candidate scope

This integration recovers the original local checkpoint, preserves the exact
December 9 plan and workorders, and joins the versioned application, mathematical
receivers, provider contracts, qualification tooling and full next-edition
documents. `research/post_v201/unified_integration/recovered_workspace.v2.json`
records the recovery provenance. The source selection is regenerated by
`verification.research.unified_scope_catalog_v2`; the resulting tracked files
describe the selected work, not execution at the commit that contains them.

The opt-in application has 20 registered profiles and 47 literal examples.
It includes finite-law and observation-history correspondence, identification
assurance, the fixed R1–R5 graph, complete finite state-marked R6 properties,
complete common-clock R7 enclosures, R6/R7 graph conjunction, generic finite
history and belief receipts, exact/count identified sets, affine outer sets,
full benchmark fixtures, nonfinite evidence and constructed Dirac instances.

R6 checks all declared state-mark words and comparison starts. Its marks are
fixed functions of the joint state; realized action marks require a different
path correspondence. R7 separately computes endpoint, bounded signed endpoint
and killed-path quantities on all supplied point and rational-mixture starts.
The composed graph retains `interval_numeric` status because its R7 child
produces enclosures. Its receiving theorem joins the actual child guarantees;
it does not infer a clocked path law from a discrete-time property.

All 186 planned discriminator IDs remain in `control_crosswalk.v2.json`.
Each implemented control identifies a real test area, module, class and method.
Five real kernel-enforcement checks remain unexecuted where no qualified
privilege-separated containment environment is available. The standalone
`verification/research/runtime_pipeline_kernel_qualification_v2.py` harness
executes the controls through the pinned runtime supervisor inside the whole-run
enclosing cgroup on a properly provisioned host. Its default-suite contract
tests are supporting checks; they do not discharge the standalone real-kernel
matrix. Source presence and
accounting tests do not establish kernel enforcement or admit the backend.
The eight I28/I29 discriminator mappings now select actual tests for the
explicit deterministic-holding and countable-action subclasses. Their numerical
examples do not replace native theorem compilation or independent review.

## Run a literal candidate

Install the exact candidate wheel in a fresh supported Python environment.
Select a request from the packaged
`data/successor_candidate_examples.v2.json` resource, retaining its exact UTF-8
bytes, and run:

```bash
python -m permansson_app.successor_candidate_v2 request.json receipt.json
python -m permansson_app.successor_candidate_v2 request.json replay.json --verify receipt.json
```

Each output path must be new. A successful replay binds the complete literal
request, independently recomputed result, selected profile and generated source
where requested. `receiving_source` emits a theorem instance for subsequent
Lean execution. Its numerical result does not itself claim that Lean ran.
The public application uses one worker with child-process creation disabled.
Production external-provider admission remains closed. The separate
`federation.registered_pipeline_v2.observe_registered_pipeline` qualification
entry can execute the fixed registered pipeline only with a provisioned
privileged host, authentic cgroup delegation, immutable runtime closure and
pinned provider installation. The public gate is not bypassed by selecting a
profile or supplying a receipt.

Final receiver decoding, including the JSON envelope and base64 materialization,
remains within the retained resource ledger. Failed decoding retains consumed
resources; cancellation and budget exhaustion prevent result publication. The
final accounting snapshot is shared with the returned pipeline record, and
all process cleanup precedes the externally visible commit operation.

## Prepare the replay environment

Run commands from the repository root unless a section explicitly uses an
installed package outside it. Provision the exact toolchain in `lean-toolchain`
and `lake-manifest.json`; select the real Lean 4.34 executable, rather than a
mutable launcher. Use the same reviewed Python launcher and Lean distribution
for the freeze and source replay. A virtual-environment launcher retains its
own prefixes and configuration and must not silently become its base Python.

Build both roots before freezing. With a selective Mathlib cache, ensure the
pinned `Cli` package has actual built objects as well:

```bash
lake build Cli
lake build PermanssonLean PermanssonResearch
```

Follow [setup](../GETTING_STARTED.md#setup) for dependency provisioning. The
installed lane additionally needs real CPython 3.12 and 3.13 installations,
offline `ensurepip`, the selected hash-locked wheelhouse, the build/test
requirements and an exact PR #155 checkout. Its historical runner also needs
the unchanged PR #154 source objects. Source test discovery is not dependency
installation. The [legacy hosted preparation](#legacy-hosted-research-regression-dependency-preparation)
describes its narrower environment helper.

Choose a new evidence root outside **every Git checkout**, with sufficient disk
space for both historical and candidate builds. Set `PY`, `PY312`, `PY313`,
`COMPILER`, `COMPILER_SHA256`, `WHEELHOUSE` and `HIST155` to the verified absolute
paths and compiler digest required by the commands below. Execute the compiler
lanes sequentially when sharing a constrained host.

A cold workflow budget must include provisioning, downloads and builds from
the start of its measurement. A replay using prepared objects is a warm local
observation. Neither this runbook nor a green budget-inspection command claims
cold hosted feasibility; see [replay measurement](UNIFIED_REPLAY_BUDGET_V2.md).

## Refresh and freeze the source

Finish implementation and document edits before selecting the scope. Stage all
new source files so that the tracked-file inventory includes them. Reconcile
new application rows in `IMPLEMENTATION_MANIFEST.json`, then regenerate the
catalogues and review their changes before refreshing the source digests.

```bash
python -B -m verification.research.novelty_catalog_v2 --write
python -B -m verification.research.next_edition_concordance --write
python -B -m verification.research.unified_scope_catalog_v2 --write
python -B -m verification.research.unified_scope_catalog_v2
```

If rendered inputs changed, rebuild and inspect the [manuscript](../../paper2/next-edition-candidate/README.md)
and [guide](../reference/next-edition-candidate/README.md) using their documented
build commands now. Finish any semantic-review input-digest refresh after the
concordance has its final bytes. Then refresh the publication and application
inventories:

```bash
python -B paper2/next-edition-candidate/update_manifest.py --write
python -B paper2/next-edition-candidate/update_manifest.py
python -B apps/permansson/application-successor/scripts/inventory.py --write-current
python -B apps/permansson/application-successor/scripts/inventory.py --write-digests
python -B apps/permansson/application-successor/scripts/inventory.py --check
```

The inventory binds each tracked candidate and the declared direct dependency
links. Planned paths retain their dispositions. Upstream fixtures and locks
require separate review if their pins change. The manifest's own digest belongs
in the detached post-commit receipt because a file cannot include its own hash.

Code-only changes still require a refreshed publication source inventory;
the manifest updater checks that the previously inspected rendered inputs and
PDF bytes agree. Commit the complete source before producing a qualification
freeze. The qualifier rejects a
dirty checkout, hidden index flags, stale source/tree identity, missing methods
and altered compiled dependencies. Supply the actual pinned Lean executable:

```bash
# Choose an external location; every child output below must be new.
EVIDENCE=$(mktemp -d /tmp/permansson-evidence.XXXXXX)
candidate_head=$(git rev-parse HEAD)
candidate_tree=$(git rev-parse 'HEAD^{tree}')
"$PY" -B -m verification.research.unified_integration_qualification freeze \
  --head "$candidate_head" --tree "$candidate_tree" \
  --compiler "$COMPILER" \
  --output "$EVIDENCE/freeze"
"$PY" -B -m verification.research.unified_integration_qualification run \
  --frozen "$EVIDENCE/freeze/freeze.json" --phase all \
  --output "$EVIDENCE/run"
```

Read `run/qualification.json` even after a zero exit. Require the exact H/tree,
`phase="all"`, `local_complete=true` and exactly five `PASS` observations:
`PermanssonLean`, `PermanssonResearch`, `kernel_types`, `research` and
`application`. Check both exact method records, their logs and the control
report digests. The CLI's zero exit and the general status
`LOCAL_OBSERVATIONS_EXTERNAL_GATES_OUTSTANDING` alone do not prove completion.
The report retains `release_complete=false`.

The freeze compiles the changed theorem modules into a separate object tree,
imports their actual declarations, records elaborated types and transitive
axioms, and binds the exact compiler, shared libraries and loaded module
closure. Scheduling follows local imports through precompiled intermediates.
Current receiver inventories include Lean IR signature files when present.
Recreate older freezes and expected policies before replay with this verifier.
Historical provider inventory formats and pins remain unchanged.

Execution checks both roots and the complete selected method vectors.
The source seal and reports live outside the source checkout, avoiding a
self-referential commit identity. The runtime binds the Python launcher path
separately from its resolved binary hash, records both Python prefixes and the
virtual-environment configuration digest, and observes an actual child using
the same sanitized execution environment. A virtual-environment launcher must
not be replaced by its base interpreter during test replay. These fields are
not a complete attestation of every installed Python dependency.

## Installed artifacts and predecessor anchors

`verification.research.unified_installed_qualification` builds candidate
distributions from committed Git bytes. Its version overlay changes only
candidate distribution metadata. It tests Python 3.12 and 3.13, both the direct
wheel and normalized-sdist wheel, installed resource completeness, the full
application suite, all literal examples and exact emitted receiving subjects.
All dependencies come from an explicitly provisioned hash-locked wheelhouse.

Choose a fresh output directory with **no Git checkout among its ancestors**.
The metadata overlay rejects even a sibling directory inside a larger checkout.
The orchestrator needs pip and the locked build and test dependencies, including
packaging. The builder uses the selected CPython's offline ensurepip so the
unchanged PR155 runner can invoke pip. Consumer environments remain pip-free.
Compare both source and installed discovery against the exact application
method list in `qualification_scope.v2.json`.

Keep the following two compiler checks separate.

- The installed qualifier binds each registered generated subject after all
  four artifact routes agree. It compiles the positive instance, audits the
  declarations and requires rejection of an added false conclusion. The
  subject receipt records direct imported objects.
- The [foundation replay](../../verification/research/math_foundation_replay_v2.py)
  checks eight specific fixtures with a positive instance, an exact-negation
  witness and a semantic mutation: 24 actual compiler observations. Run it
  separately from the repository root. Choose the timeout before starting;
  the CLI accepts 1–1,800 seconds per source, with 300 as the default.

```bash
"$PY" -B -m verification.research.math_foundation_replay_v2 \
  --repo . --compiler "$COMPILER" --timeout 300 \
  --output "$EVIDENCE/foundation"
```

Require exit 0, `report.json.status="PASSED"`, all 24 source observations and
all eight `case_classifications` with `accepted=true` and
`status="SEMANTIC_REJECTION_OBSERVED"`. An infrastructure failure of a negative
source does not satisfy semantic rejection. Bind the report and its source
hashes to H in the detached evidence inventory: this report does not contain
Git head/tree fields. Its dependency and import-closure flags do not claim a
full independent rebuild. Additional literal semantic or transitive-closure
claims require their own evidence.

For diagnosing installed artifacts before the full historical and receiving
proof gates are available, `verification.research.unified_installed_observation`
records separate source, build, installation and literal-replay outcomes. It
keeps every observed failure and pins any corrected checker used to resume a
phase. Logs are flushed while subprocesses execute; source-suite progress is
checkpointed with an explicit incomplete state. A terminated run cannot be
reported as a completed suite. Its partial report cannot satisfy or replace
the full qualifier below.

The preserved [resumed d760aa11 observation](../../research/post_v201/unified_integration/observations/resumed_d760aa11/README.md)
is an actual 1,001-test
application source-suite pass at the preceding clean commit. It establishes
that baseline result only; it neither diagnoses an earlier interrupted run nor
qualifies later edits. New source needs a new committed identity and execution.

```bash
"$PY" -B -m verification.research.unified_installed_qualification \
  --repo . --head "$candidate_head" --tree "$candidate_tree" \
  --python "$PY312" --python "$PY313" \
  --wheelhouse "$WHEELHOUSE" --historical-checkout "$HIST155" \
  --compiler "$COMPILER" --compiler-sha256 "$COMPILER_SHA256" \
  --output "$EVIDENCE/installed"
```

Require `installed/qualification.json` with the exact source H/tree and
`status="SELECTED_NATIVE_INSTALLED_EXECUTED_FULL_RELEASE_BLOCKED"`. Inspect all
four route/interpreter results, two repeat builds, two normalized-sdist builds,
all literal-case comparisons and registered receiving records. Only the exact
source-only skip and historical-version exclusion lists in the committed
artifact policy are permitted; arbitrary skipped tests are not completion.
`failure.json` or an interrupted directory is not a qualification report.
The historical subrecord is local exact-anchor evidence, while
`hosted_execution_authenticated` and the authority flags remain false.

The historical PR154 runner belongs at commit
`1c082cc9b96daa8f4746fa7cc98efe3bc76af961`, tree
`551c1df8a22aa605aab3badfc85f06742ed1a854`. The PR155 runner belongs at commit
`5d15113348be61000e2bf764a3eaf1fd88c10099`, tree
`b497c01599a45013812a6135de582a48da37556f`. Replay these immutable contracts
at their own checkouts. Enlarging the successor does not enlarge either old
acceptance scope or turn an old observation into a current one.

## Compatibility, review and publication

The compatibility policy selects all ten original XC-T slices as thirteen
explicit operation/runtime tuples. `verification/research/xcomp/qualify_v2.py`
freezes the source, catalogue, exact controls and provider roles before
execution, then reports S0–S6 independently. Upstream changes invalidate their
downstream and historical reverse consumers. Foreign native execution,
receiving execution, installed-artifact qualification and independent
acceptance remain separate evidence roles.

The operational CLI accepts a frozen, receiver-owned execution plan with fixed
adapters for generic receiving scopes, literal receiving subjects, historical
source replay, registered native pipelines and independent checks. It verifies
actual clean provider HEAD/tree/blob identities and freezes input bytes.
A preparation pass discovers policies without qualifying a tuple; an accepting
pass must use those frozen policies and rerun the computations. Failed jobs
retain their reasons, and an incomplete required portfolio exits nonzero. See
the [operational compatibility driver](../../research/post_v201/compatibility/OPERATIONAL_DRIVER_V2.md).

The cgroup controller provisions authentic CPU/memory/PID accounting and
termination surfaces. The separate
`federation.static_supervisor_candidate_v2` API provides a static-ELF-only worker
candidate with immutable executable descriptors, privilege separation, an
independent watchdog, cumulative retry/output accounting and atomic publication.
Its executable harness is
`verification/research/static_supervisor_kernel_qualification_v2.py`; the detailed
receiver contract is in the application's `docs/STATIC_SUPERVISOR_CANDIDATE.md`.
The dynamic-runtime candidate uses an exact finite runtime closure and read-only
private root. Its fixed pipelines cover matrix arithmetic, rational LP and
signed-Gram checks, closed/conditional native proofs, and validated-real scalar
exponential enclosures. Native proof replay calls the pinned Rust CLI directly
on read-only inputs; the independent reference runs separately, and conditional
results retain the exact used antecedents. The scalar driver additionally binds
the selected upstream source blobs and receiver adapter source.

The enclosing whole-run domain accounts for the trusted receiver, guards and
all worker descendants together. The host reader's CPU and conservative peak
RSS are additionally charged. Completion requires descendant quiescence and a
final resource sample; all stages share cumulative output/work limits. These
are implementation claims to be checked on the actual kernel. The preserved
[December 9 native observation](../../research/post_v201/qualification/native_observations_v2/2026-12-09-partial/README.md)
records its host limitations; it does not determine the capabilities of a new
host. Run the current preflight and retain actual kernel-suite results on the
selected machine. The [backend review route](XCOMP_BACKEND_REVIEW_V2.md)
requires all 13 static observations (12 main and one supplemental) and 18 dynamic
observations, plus a separate current independent decision, before its S2
candidate condition can pass. Provisioning or replay alone cannot manufacture
that decision. The default application does not invoke this candidate lane.
Provider distribution rights and FFBBP's constructive foundation policy retain
their own recorded scope.

The historical-case dossier preserves all 45 original and 11 later cases and
259 distinct declarations. Detached review decisions bind an identified,
authorized reviewer to the exact source, case, theorem type, artifact and
scope, including revocation and supersession. Self-produced source or compiler
evidence does not create an independent decision.

`verification.research.historical_case_execution_v2` supplies the native export
runner. At a clean pinned source it freshly compiles all 137 owning modules,
exports the 259 complete literal declaration types, universe contexts and
transitive axioms twice, and compares actual imported object inventories. It
writes detached local execution evidence with hosted, review and release
claims false. A parser-only transcript has no export authority. Run it with:

```bash
"$PY" -B -m verification.research.historical_case_execution_v2 \
  --head "$candidate_head" --tree "$candidate_tree" \
  --compiler "$COMPILER" --compiler-sha256 "$COMPILER_SHA256" \
  --output "$EVIDENCE/hist"
```

Require `hist/report.json.status="LOCAL_KERNEL_EXPORT_OBSERVED_REVIEW_REQUIRED"`
and `local_kernel_execution_observed=true`, the exact H/tree, 56 cases, 259
required declarations, 137 freshly compiled owning modules and both `discovery`
and `observed` export records. Verify the retained declarations, closure and
log digests. `FAILED_OR_INTERRUPTED` and `RUNNING_INCOMPLETE` are incomplete;
hosted execution, independent case acceptance and release remain false.
The wider imports are pinned precompiled dependencies, not all freshly rebuilt.

Use [historical case intake](HISTORICAL_CASE_REVIEW_V2.md) only with the real
merged source and authentic PR/push artifacts it requires. A local H replay can
prepare technical evidence but cannot stand in for the later merge or signed
role decisions. XCOMP's [preparation and accepting passes](../../research/post_v201/compatibility/OPERATIONAL_DRIVER_V2.md#prepare-expected-policies-then-replay)
are a separate provider lane and do not replace the live foundation replay.

The complete [manuscript](../../paper2/next-edition-candidate/README.md) and
[guide](../reference/next-edition-candidate/README.md) have a publication manifest
that records
the actual PDFs, source concordance, neutral numeric replays, reproducibility
and the scope of visual inspection. Literature comparisons distinguish
definitions, applications, established components and candidate advances;
unreviewed priority questions remain open.

## Remaining decisions

The original core, published documents, active 26-profile registry, native
C10/C11 capabilities, release gates and active workflows retain their source
identities. The inactive policy candidate is reviewed as source. Hosted PR
head/synthetic/base identities, authentic run attempts and artifacts, all six
required check contexts, and a real merged-main replay are required for later
activation or release. No local catalogue sets those decisions to approved.

I28 now selects positive, bounded deterministic state-dependent dwell times
on an explicitly supplied embedded sequence law. It constructs renewal arrivals,
a nonexplosive physical trajectory and its measurable pushforward law, with
source-space through-time retention and first-exit/clock-comparison theorems.
Embedded self-transitions are not treated as visible state jumps. General
random holding laws and a controlled semi-Markov/PDMP solver are outside this
selected subclass.

I29 selects measurable, pointwise nonempty countable action menus and bounded
terminal rewards. It supplies positive-epsilon measurable selection and a
finite-horizon kernel-value construction with cumulative selection error.
There is no assertion of exact attainment, compact-action generality or weak
continuity from measurability. These optional theorem sources add no public
solver capability; native source-bound qualification and independent semantic
review retain their own gates.

## Legacy hosted research regression dependency preparation

The unchanged Research Lean workflow uses standard-library discovery and did
not provision the new application/schema/build dependencies. The scoped
research test environment helper verifies the existing three lock-file Git
blob identities and prepares the exact pinned wheels and a temporary virtual
environment outside the checkout only when required. An explicit local
wheelhouse is used offline; missing dependencies otherwise fail outside the
hosted Research Lean lane. In that lane, hash-checked binary downloads from
PyPI are an explicit preparation step before the selected isolated tests, not
an online fallback in the application or full qualification runner. There is
no install into the ambient workflow interpreter, no provisioning during
discovery, no mocked schema validator, no omitted test, and no new provider
execution authority. The isolated test replay retains the same method ID and
source file, requires real execution with no skips or expected failures, and
logs the actual result. The scope test discovers through the selected
interpreter. The exact XCOMP loader rejects synthetic unittest import failures
rather than allowing them to masquerade as frozen control identities. The
process-group cleanup regression uses one race-safe proc-stat read; a reaped
process or zombie passes, while unrelated I/O errors still fail.
