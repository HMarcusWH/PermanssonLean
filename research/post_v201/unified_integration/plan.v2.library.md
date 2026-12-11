# Permansson — unified post-v2.0.1 integration PR v2

**Date:** 9 December 2026. **Status:** planning only, no source changes or publication.

## Executive directive

One large reviewable integration branch and one PR, with ordered commits and independently frozen scope gates. Finish all implementable residuals from the controlling v1.3.1 master plan, not merely another qualification wrapper. Preserve M-01–08/AE-00 and the already established N00–N17 mathematical providers. Work from actual source, reuse existing proof and numerical checker boundaries, and add only necessary receiving/packaging/integration modules. No operational/domain-specific optimization; neutral mathematical fixtures and read-only evidence provenance only.

Branch: `research/post-v201-unified-integration`. Title: Unified Application, Cross-Repository Assurance, Research Closure and Next-Edition Release Candidate.

## 1. Exact baseline and source precedence

Current main: `5d15113348be61000e2bf764a3eaf1fd88c10099`; tree `b497c01599a45013812a6135de582a48da37556f`; ordered parents `1c082cc9b96daa8f4746fa7cc98efe3bc76af961`, `16520b198626422274e3dd8408d83b413c34e48d`. Full remote tree nontruncated: 2,819 tracked blobs and 847 research Lean modules. PR155 premerge research run 48288168724 passed 2,771 tests; PR154 merged-main run 48286691365 passed 2,761. Six PR155 premerge workflows passed. PR155 postmerge workflows were queued or in progress at inspection. No local clean-clone or compilation performed in this planning turn.

Inputs reopened and hashed:

- `Permansson_Post_v2_0_1_Master_Build_Plan_v1_3_1_Adversarially_Audited_2026-12-08.md` — SHA-256 `5a00b0ce33edaffcac7c3287355eaf0f1929d3e12e7fb855386779bd3c46fa0d`
- `Permansson_v1_3_1_XCOMP_Workorders_2026-12-08.json` — SHA-256 `28bfd7af7f3370250b967ff9bf975ede2dd97059000d26ea67ab76ce4e06830a`
- `Permansson_Next_Major_PR_Workorders_v1_2026-12-08.json` — SHA-256 `0a76c404e649815ba975ac548ef4dcf160f4fbcf740b8e7f4b6c60a06cb326f6`

The master v1.3.1 U0–U10 overlay controls forward compatibility, with v1.2 annex retained for original mathematical requirements. The machine register retains all parent XCOMP work orders (58 acceptance clauses and 121 negative controls), 10 selected qualification slices and all original N00–N17 obligations; new entries are additional plans, not proof counts or results. The historical ledger and acceptance artifacts are immutable. Actual toolchain/compiler types override speculative proposed paths.

### Critical frozen-gate incompatibilities

- `verification/research/next_integration_qualification.py:verify_module_scope` requires exactly its original new-module set relative to #153. Preserve and replay at #154; adding more modules and merely increasing the expected count would invalidate the historical evidence. New candidate scope and baseline for the next PR.
- `verification/research/successor_release_candidate.py:verify_source` freezes the full application and research trees, plus workflows and other protected paths, relative to #154. Its end-to-end run at #155 is still unobserved. Replay that exact historical scope in a separate clean checkout; keep runner/policy bytes, fix actual defects only in versioned successor. The new PR must qualify its own source, not force the historical runner to accept new bytes.
- Existing old release gate selects exactly 26 exact profiles and two Linux CPython targets; current `capabilities.json` includes C10/C11 separately. Do not widen old allowlists or treat a staged candidate as active. New package version is proposed and reviewed before any actual distribution publication; no reuse of existing release version with different bytes.

### Other provider snapshots

| Repository | Current main observed | Boundary |
|---|---|---|
| FFBBP | `fe4a5acfa0e3ee914499cf028563ac6837c7900f` | PR45 now merged; selected historical #40 source replay stays pinned; no automatic rights/admission |
| zeta-23-lean | `f6471f0e2027e2aaaca1315e0768826ee01e5840` | Historic OPICA and ZE/ZG roles remain; no RH claim or repin |
| Riemann-Encabulator | `1b8d6de69ccd97002cb3cc40a3371183bd6850ec` | Separate 1.x source/package identity |
| Riemann-Encabulator-2 | `488b503371d1d573824d6c4b9493afd468dec7fa` | Separate 2.x alpha source/package identity |

## 2. Actual current disposition, not a reset to the old plan

| Track | Disposition | Observed provider / residual |
|---|---|---|
| P0 / I00 | Remote baseline refreshed; clean full census/replay still needed | 2819 blobs, 847 research files; exact tree; no local compile in planning turn |
| M-01–08, AE-00 | Merged at established technical scope; preserve | Original master and workorders.json; independent case review stays separate |
| R5c, A-01 R1–R5 | Fixed native research DAG | native_graph.py; not installed unified registry |
| AE-01/02, R6, A-03/04 | Selected checkout candidate + actual finite survival reflection | EquilibriumSurvivalPort; benchmark_candidate.py; original margin at declared scope; broaden only with proof |
| PD-01/02, NT | Finite mathematical signatures and stability/richness; selected literal proof emitter | HistorySemantics and Nontriviality; selected binary one-tick replay not universal |
| CT-00–05/R7 | Actual finite common-clock proofs; endpoint, killed point-start, conditional budget receipts | ContinuousTime/StoppedTrajectoryTV, ErgodicOccupation, KilledIntervalPort, BudgetIntervalPort; full-domain graph composition remaining |
| PO-01–04 | Parameterized disintegration and common finite-menu attainment | ConditionalBelief, BeliefPathCorrespondence; finite/general evidence integration remaining |
| EI-01–03 | Finite enumerated compatible family and specified count-law coverage | CompatibleModelSet, FiniteCoverage; finite proof receipt and assumption/source correspondence remaining |
| A-02/07 | Scoped first-moment proof and Ed25519 origin receiver | proof/evidence_consumer.py, federation/origin.py; generic trust/hosted proof auth remaining |
| A-05 | Two Dirac receiving proof classes and theorem lookup | expert/nonfinite_contract.py; no general nonfinite solver |
| A-06 | Six read-only importers | domain/importer.py; generic transformation lineage remaining; no operational domain model |
| A-08 | Legacy Linux released numeric scope; Windows legacy CI | New installed and whole-tree resource evidence remaining |
| A-09 / XCOMP-08 | PR155 staged selected qualification runner | No complete v1 end-to-end run observed; no active registry/version/policy transition |
| A-10 | 56 frozen dispositions; reviewer decisions separate | 15 pending,30 partial,11 source present review pending |
| A-11 / NOV | Addendum present; manuscript/guide and comparative novelty review remaining | 147 numbered source items observed; do not count as 147 new theorems |
| XCOMP-01/13 | Historical snapshot/ownership pilot | 110 source +43 environment records; refresh current FFBBP main and rights; no repin |
| XCOMP-02/12 | Exact wire and authority pilot | wire.py, authority.py, schemas; receiving package integration and full selected tuple matrix remaining |
| XCOMP-04/05 | Scoped source replay/evidence receiver | five selected native scenarios; independent local correspondence and broader authenticated proof consumers still scoped |
| XCOMP-03/06 | Selected native arithmetic/LP/conditional replay | native driver plus exact independent checker; backend installed aggregate limits and scalar exp remain |
| XCOMP-09 | Finite count law/TV/channel proof pilot | FFBBPFiniteLaw and FFBBPSelectedCounts; preserve scope and rights |
| XCOMP-10/11 | Native observation/identification foundations, not full foreign correspondence | actual selected source theorem mapping and receiver-specific claims remain |
| XCOMP-07 | Ten receiver scenarios and five provisioned replays | selected original 10 XC slices and installed reverse-consumer matrix not automatically closed |
| CT-06/advanced PO/continuous EI | Research-gated optional work | No unconditional full completion promised; attempt independent bounded slices inside same PR |

## 3. Target architecture and dependency policy

The same neutral request enters the versioned candidate selector, resolves a receiver-owned profile and native source contract, then executes a registered graph under a shared budget. Independently recomputed receipts bind exact input/label/domain/clock/property and source identities. Provider proof and local receiving proof are separate; an unsupported or conditional result cannot become unconditional because downstream code consumes it. Evidence and proof receipts remain separate from origin, human review and release activation.

```text
Legacy exact26 + C10/C11 (unchanged)        New versioned candidate selector
                                            |
                           Typed exact wire + expected subject + authority
                                            |
                         Registered R1–R5 / R6 / R7 / history / belief / EI
                                            |
               Native reference checker <-> selected provider replay (explicit)
                                            |
                 Aggregate budget / isolated receiving Lean / literal artifacts
                                            |
                      Selected installed profile & provider qualification
                                            |
                     Next-edition manuscript + guide + review dossier
                                            |
               Separate owner/reviewer activation, actual main replay, release
```

A closed candidate edge requires literal upstream source/model/receipt binding; preserve original property and full comparison domain. CT common-clock proof needs actual path/mark law; point-start killed and endpoint ports must not be extrapolated silently. FFBBP strict empty-axiom acceptance stays at its own source; Permansson conventional set remains Classical.choice, Quot.sound, propext. No cross-version compiled-object imports. For unsupported native backends or unknown rights, keep the corresponding tuple disabled and do not block independently qualified native work.

## 4. Single-PR execution waves

| Wave | Objective | Work packages |
|---:|---|---|
| 0 | Rebaseline and preserved historical replay | I00, I01 |
| 1 | Contract, authority, resource and independent dossier foundations | I02, I03, I05, I19, I24, I25 |
| 2 | Pinned native replays and exact arithmetic/probability providers | I04, I06, I07, I08 |
| 3 | Semantic bridges and literal finite application composition | I09, I10, I11, I14, I15, I16 |
| 4 | R6/R7 and expert/benchmark completion; research-gated extensions | I12, I13, I17, I18, I28 (research gated), I29 (research gated), I30 (research gated) |
| 5 | Unified selector, package qualification and staged security policy | I20, I21, I23 |
| 6 | All selected interoperability tuples and full next-edition candidate | I22, I26 |
| 7 | Final integrated build, scope freeze and exact-source review | I27 |

The optional lanes run in parallel with mandatory work after their listed prerequisites; include successful self-contained, tested mathematics in the same PR before the final scope freeze. Do not make any optional research proof a prerequisite for native release engineering. If it does not close, document exact failed proof and leave the capability absent, not a stub.

## 5. Work-package implementation specification

All paths below are proposed new files, not asserted present or collision-free in future source. During I00 inspect current paths and reuse suitable modules. Modifying existing files should be limited to necessary additive integration (research root imports, new versioned dispatch, source/test manifests and new docs); preserve frozen source byte identities and original release guard. Any necessary changes to historical shared tests must preserve their old exact behavior and be separately audited.

### I00 — Exact source census, predecessor replay and effective ledger

**Master-plan links:** P0, AE-00, M-01, M-02, M-03, M-04, M-05, M-06, M-07, M-08, A-01, R5c-06, XCOMP-01, XCOMP-13. **Dependencies:** none. **Wave:** 0. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `research/post_v201/workorders.json`
- `research/post_v201/next_integration/effective_status.v1.json`
- `verification/research/next_integration_inventory.py`
- `verification/research/next_integration_qualification.py`
- `verification/research/successor_release_candidate.py`
- `research/post_v201/next_integration/successor_release_candidate.v1.json`

**Proposed files / integration paths**

- `research/post_v201/unified_integration/baseline.v2.json`
- `research/post_v201/unified_integration/effective_status.v2.json`
- `research/post_v201/unified_integration/obligation_crosswalk.v2.json`
- `verification/research/unified_source_census.py`
- `verification/research/test_unified_source_census.py`

**Required implementation and proof results**

1. Verify real main identity, full tree/parents, complete path/blob inventory, current import coverage and pinned compiler/toolchain/dependency closure; capture PR154/155 actual source, jobs, test IDs, run attempts and artifacts with their authority. Wait for actual baseline qualification before promoting evidence; continue additive development on the observed anchor if explicitly recorded.
2. Replay PR154 frozen 67-module/716-record scope at the PR154 anchor, and run PR155 exact-normalized-sdist qualification at the PR155 anchor before changing the app or research tree. Preserve exact prior source, 129 selected controls and original input blobs. If infrastructure or original runner fails, retain actual result and repair only in a versioned successor with specific regression. Do not edit historical qualification contracts.
3. Audit every N00–N17 and original M/AE/PD/NT/CT/PO/A/EI/NOV requirement into source-present, compiled-at-scope, observed execution, unresolved, or external-review required; freeze exact residuals. Record current hard-coded sync/import/registry/manifest consumers and which additions trigger successor-specific gates.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I00.D01`: stale main or synthetic tree.
- `I00.D02`: protected object modified.
- `I00.D03`: historical runner executed against enlarged source.
- `I00.D04`: missing mandatory test hidden by count.
- `I00.D05`: old proof existence treated as independent acceptance.

**Exit gate:** Clean canonical baseline and additive ledger; actual predecessor replay reports, or explicit blocked scopes. Old source and acceptance unchanged.

### I01 — Cross-repository census, release identities and ownership

**Master-plan links:** XCOMP-01, XCOMP-13, A-07, NOV. **Dependencies:** I00. **Wave:** 0. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `research/post_v201/compatibility/source_inventory.v1.json`
- `research/post_v201/compatibility/census.py`
- `research/post_v201/compatibility/toolchain_matrix.v1.json`
- `research/post_v201/compatibility/provider_replay_reference.v1.json`

**Proposed files / integration paths**

- `research/post_v201/compatibility/source_inventory.v2.json`
- `research/post_v201/compatibility/provider_ownership.v2.json`
- `research/post_v201/compatibility/release_sources.v2.json`
- `verification/research/test_unified_provider_census.py`

**Required implementation and proof results**

1. Preserve all 110 original source pointers and 43 environment/rights records; verify full current trees for all five repositories, and historical ZP, ZE, ZG and FFBBP #40 roles. Add new observed FFBBP main (#45), not a silent replacement. Compare canonical paths, exact blob bytes, dependency locks, source vs package archives and provider versions. Rebuild only selected pins.
2. Verify selected provider availability and exact declared permission; record rights decisions separately. Retain independent constructive FFBBP policy, separate Lean versions and owner-specific admission. Map every new provider/operation to existing owner; no duplication of generic arithmetic or historical fixtures.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I01.D01`: wrong historical source role.
- `I01.D02`: same blob different dependency closure.
- `I01.D03`: latest ref used as immutable pin.
- `I01.D04`: unresolved rights silently treated as permission.
- `I01.D05`: prior native replay treated as new package qualification.

**Exit gate:** Nontruncated census and verified source pointer records, with rights and scope blockers explicit.

### I02 — Versioned typed wire and authority contracts

**Master-plan links:** XCOMP-02, XCOMP-12, XCOMP-04, A-01, A-02. **Dependencies:** I00, I01. **Wave:** 1. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `research/post_v201/compatibility/wire.py`
- `research/post_v201/compatibility/authority.py`
- `research/post_v201/compatibility/schemas/typed_object.v1.schema.json`
- `research/post_v201/compatibility/schemas/evidence.v1.schema.json`
- `apps/permansson/application-successor/src/permansson_app/identity.py`
- `apps/permansson/application-successor/src/permansson_app/federation/contracts.py`

**Proposed files / integration paths**

- `apps/permansson/application-successor/src/permansson_app/federation/typed_exchange_v2.py`
- `apps/permansson/application-successor/src/permansson_app/data/schemas/typed_exchange.v2.schema.json`
- `apps/permansson/application-successor/src/permansson_app/data/schemas/provider_execution.v2.schema.json`
- `research/post_v201/compatibility/foundational_policy.v2.json`
- `verification/research/test_unified_wire_authority.py`

**Required implementation and proof results**

1. Reuse existing pilot and app canonical encoders; expose versioned receiver-owned exact data contracts for matrix, rational, interval, count/raw/subprobability/probability, signed score, typed Boolean and model objects. Bind native bytes, semantic value, labels, units, timing and conversion witness. Explicit permutations and inverse checks.
2. Represent separately native numeric, native closed proof, native conditional proof, source-replayed Lean, receiving Lean, evidence reference and unsupported modes. Explicit used/discharged antecedents and axiom policy; origin, review, release and empirical status are orthogonal. Native numeric cannot require fabricated Lean fields.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I02.D01`: duplicate keys and noncanonical rationals.
- `I02.D02`: UTF-16 vs codepoint order and invalid Unicode.
- `I02.D03`: zero-row dimensions or changed axes.
- `I02.D04`: null vs absence, Boolean vs integer.
- `I02.D05`: raw mass silently normalized.
- `I02.D06`: conditional claimed closed or strict FFBBP nonempty axioms.

**Exit gate:** Complete independent round-trip/control corpus; registry and schema revision frozen before replay.

### I03 — Generalized receiver-owned proof and origin evidence

**Master-plan links:** A-02, A-07, XCOMP-04, XCOMP-12. **Dependencies:** I02. **Wave:** 1. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `apps/permansson/application-successor/src/permansson_app/proof/evidence_consumer.py`
- `apps/permansson/application-successor/src/permansson_app/federation/origin.py`
- `apps/permansson/application-successor/src/permansson_app/expert/nonfinite_contract.py`
- `apps/permansson/application-successor/src/permansson_app/replay.py`
- `apps/permansson/application-successor/src/permansson_app/evidence.py`
- `verification/research/next_integration_replay.py`

**Proposed files / integration paths**

- `apps/permansson/application-successor/src/permansson_app/proof/subject_binding_v2.py`
- `apps/permansson/application-successor/src/permansson_app/proof/receiving_execution_v2.py`
- `apps/permansson/application-successor/src/permansson_app/federation/trust_policy_v2.py`
- `apps/permansson/application-successor/src/permansson_app/federation/provider_registry_v2.py`
- `apps/permansson/application-successor/src/permansson_app/data/schemas/proof_execution_receipt.v2.schema.json`
- `apps/permansson/application-successor/tests/test_subject_binding_v2.py`
- `apps/permansson/application-successor/tests/test_provider_origin_v2.py`

**Required implementation and proof results**

1. Extend the existing Ed25519/challenge and first-moment proof consumer, not a second trust store. Receiver selects exact request bytes, goal/fully elaborated type, premise inventory, source closure, rule/axiom policy and allowed origin before intake. Separate local observed execution from authenticated hosted or signed detached records.
2. Bind actual source/job/attempt/checkout, raw artifacts and SHA-256, compiled type and dependency paths, executable identity and mutation results. Use existing nonce consumption and revocation semantics; no provider-supplied trust roots. Re-derive claim status independently; exact semantic rejection must be attributable to the falsified goal, not infrastructure errors. No execution of supplied source as a side effect of data intake.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I03.D01`: forged source or log with valid numeric receipt.
- `I03.D02`: wrong proposition with equal answer.
- `I03.D03`: stale attempt, expired/revoked key, nonce reuse.
- `I03.D04`: conditional dependency dropped.
- `I03.D05`: false rejection from missing compiler.
- `I03.D06`: signed data origin treated as permission or independent review.

**Exit gate:** Selected signed and local modes have receiver-owned expected subjects and genuine evidence; unavailable authentication stays unverified.

### I04 — Pinned isolated source replay and reverse consumers

**Master-plan links:** XCOMP-05, XCOMP-04, XCOMP-07, A-02, A-07. **Dependencies:** I01, I02, I03. **Wave:** 2. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `verification/research/xcomp/provider_replay.py`
- `verification/research/assurance_provider_run.py`
- `verification/research/assurance_qualification.py`
- `research/post_v201/compatibility/PROVIDER_REPLAY.md`

**Proposed files / integration paths**

- `research/post_v201/compatibility/toolchain_matrix.v2.json`
- `research/post_v201/compatibility/provider_replay_matrix.v2.json`
- `verification/research/xcomp/replay_v2.py`
- `verification/research/xcomp/closure_audit_v2.py`
- `verification/research/test_provider_replay_v2.py`

**Required implementation and proof results**

1. Provision distinct clean source roots and artifact roots for Lean 4.33.0-rc2, 4.34.0 and 4.35.0 using actual pinned manifests; verify actual loaded object/source paths and imported module closure with compiler observations, not only import regexes. Replay exact native selected types and receiving theorem separately.
2. Retain the historical OPICA policy-adapter-only claim and signed-Gram recipe ZE; rerun five #153 provider scenarios on selected receiver and compare recorded native type/axiom inventories. Add new exact-type replays for selected FFBBP observation/identification theorems only after I01 scope and rights checks. No change to other repos, no RH claim or foreign .olean import.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I04.D01`: cross-version .olean.
- `I04.D02`: ambient or shadow imports.
- `I04.D03`: changed manifest or wrong compiler alias.
- `I04.D04`: stale stdout/no compiler.
- `I04.D05`: wrong ZE/ZG/ZP role.
- `I04.D06`: FFBBP strict policy weakened.

**Exit gate:** Actual native replay plus independently compiled receiving correspondence for theorem-bearing tuples; external-only otherwise.

### I05 — Whole-run resource supervisor for multiple processes

**Master-plan links:** R5c-05, A-08, A-01, XCOMP-06, XCOMP-07. **Dependencies:** I00, I02. **Wave:** 1. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `apps/permansson/application-successor/src/permansson_app/single_worker.py`
- `apps/permansson/application-successor/src/permansson_app/budget.py`
- `verification/research/composition/native_run.py`
- `research/post_v201/compatibility/encabulator_native.py`

**Proposed files / integration paths**

- `apps/permansson/application-successor/src/permansson_app/federation/aggregate_budget_v2.py`
- `apps/permansson/application-successor/src/permansson_app/federation/worker_supervisor_v2.py`
- `apps/permansson/application-successor/src/permansson_app/federation/platform_contract_v2.py`
- `apps/permansson/application-successor/tests/test_aggregate_budget_v2.py`
- `verification/research/test_provider_process_tree.py`

**Required implementation and proof results**

1. Preserve existing single-worker Linux seccomp mode. For provider subprocess modes, design an independently tested aggregate process-tree budget with enforceable limits (e.g. delegated cgroup v2 on supported Linux runners) for cumulative CPU/work, peak memory, combined outputs, process lifetime, cancellation, bounded process creation and cleanup. Pre-provision executables; no network/source fetch during request execution.
2. One outer budget across producer, native verifier, independent checker and final output, including failed attempts. Atomic result publication and bounded staging; reject unsupported platform/enforcement rather than downgrade. Distinguish kernel enforcement from observation and per-process limits. Platform/backend admission is scoped.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I05.D01`: two workers individually below but jointly above limit.
- `I05.D02`: child survives cancellation.
- `I05.D03`: child process attempts forbidden expansion.
- `I05.D04`: nested budget reset.
- `I05.D05`: combined output overflow.
- `I05.D06`: unsupported platform falsely qualified.
- `I05.D07`: failed provider promoted to infeasible or accepted.

**Exit gate:** Real measured descendant boundary controls on each selected platform. No external runtime capability admitted without enforceable containment.

### I06 — Installed explicit Encabulator arithmetic, LP and Gram candidate modes

**Master-plan links:** XCOMP-03, XCOMP-06, XC-T06, XC-T07, XC-T08, A-01, A-04. **Dependencies:** I02, I03, I04, I05. **Wave:** 2. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `research/post_v201/compatibility/external_lp.py`
- `research/post_v201/compatibility/encabulator_native.py`
- `research/post_v201/compatibility/encabulator_qualification.py`
- `PermanssonResearch/Compatibility/ExternalLPStandardForm.lean`
- `PermanssonResearch/Compatibility/ExternalLPFixtures.lean`
- `apps/permansson/application-successor/src/permansson_app/engines/lp.py`

**Proposed files / integration paths**

- `apps/permansson/application-successor/src/permansson_app/federation/encabulator_candidate_v2.py`
- `apps/permansson/application-successor/src/permansson_app/federation/provider_artifacts_v2.py`
- `apps/permansson/application-successor/src/permansson_app/data/schemas/external_arithmetic.v2.schema.json`
- `research/post_v201/compatibility/encabulator_backend_profile.v2.json`
- `verification/research/test_installed_encabulator_candidate.py`
- `verification/research/test_external_certificate_scope_v2.py`

**Required implementation and proof results**

1. Use existing independent LP shift/slack and original-coordinate checker and selected native reflection theorems. Separate E1 checked bounded arithmetic, E2 wide/metered, Node proposal, Rust replay, native conditional proof and Lean receiving modes. Implement explicit installed/provider-root dispatch with verified binaries and package identities; no silent fallback. Check exact domain intersection, original constraints/labels, objective signs/offsets and dual/Farkas certificates. Unbounded ray separate from legacy profile.
2. Use actual signed Gram/PortableLinear scope, exact coordinate mappings, zero-gap and masking boundaries; use real provider replay and independent exact checker for all enabled tuples. Install from exact selected archives/lockfiles in isolated staged runner; do not claim a package installed merely from source availability.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I06.D01`: 6+20=26 expanded variables outside Node cap 24.
- `I06.D02`: reordered/equal-objective wrong LP.
- `I06.D03`: slack/sign/offset/constraint omission.
- `I06.D04`: false Farkas or improving ray.
- `I06.D05`: overflow or timeout promoted to infeasible.
- `I06.D06`: wrong Gram mask or norm.
- `I06.D07`: missing planner/runtime treated as supported.

**Exit gate:** Actual installed provider calls with independent original-input checks, separate proof receipts and aggregate-budget evidence.

### I07 — Encabulator scalar exponential and interval correspondence

**Master-plan links:** XCOMP-03, XCOMP-06, XC-T09, CT-05, R7. **Dependencies:** I02, I04, I05. **Wave:** 2. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `research/post_v201/compatibility/encabulator_native.py`
- `PermanssonResearch/ContinuousTime/IntervalBounds.lean`
- `PermanssonResearch/ContinuousTime/ScoreEnclosure.lean`
- `apps/permansson/application-successor/src/permansson_app/engines/ct_interval.py`
- `apps/permansson/application-successor/src/permansson_app/receipts/ct_interval.py`

**Proposed files / integration paths**

- `PermanssonResearch/Compatibility/ExternalExpEnclosure.lean`
- `apps/permansson/application-successor/src/permansson_app/federation/exp_enclosure_v2.py`
- `research/post_v201/compatibility/exp_correspondence.v2.json`
- `verification/research/test_external_exp_enclosure.py`

**Required implementation and proof results**

1. Inspect selected provider Interval::exp source and its exact domain, output/overflow behavior. Independently validate zero input, coarse x<=-127 bracket, reciprocal for negative input, Taylor positive terms and strict tail ratio, monotone endpoints and representability. Compile receiving scalar enclosure theorem or retain numeric-only independent interval check. Preserve native provider version and exact output interval.
2. Keep scalar enclosure separate from actual Poisson time distribution and killed/score tail theorem; bind returned interval only to its checked input and approximation guarantee. No strictly positive assertion when lower endpoint is zero.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I07.D01`: zero not enclosed exactly.
- `I07.D02`: negative reciprocal reversed.
- `I07.D03`: coarse lower zero asserted positive.
- `I07.D04`: wrong truncation index or tail ratio.
- `I07.D05`: interval straddles strict threshold.
- `I07.D06`: overflow treated as a valid interval.

**Exit gate:** Selected scalar tuples pass exact/enclosure independent checker; theorem authority only with compiled receiver.

### I08 — Finite probability-law and channel correspondence completion

**Master-plan links:** XCOMP-09, XC-T03, PO-01, PD-01, EI-01. **Dependencies:** I02, I04. **Wave:** 2. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `PermanssonResearch/Compatibility/FFBBPFiniteLaw.lean`
- `PermanssonResearch/Compatibility/FFBBPSelectedCounts.lean`
- `research/post_v201/compatibility/finite_law.py`
- `research/post_v201/compatibility/count_receipt.py`
- `research/post_v201/compatibility/repeated_counts.v1.json`

**Proposed files / integration paths**

- `PermanssonResearch/Compatibility/FiniteLawCorrespondenceV2.lean`
- `research/post_v201/compatibility/finite_law_contract.v2.json`
- `apps/permansson/application-successor/src/permansson_app/federation/finite_law_v2.py`
- `verification/research/test_finite_law_correspondence_v2.py`

**Required implementation and proof results**

1. Audit already-proved sum, scaling/splitting, event, conditioning, pushforward, channel and half-L1 declarations; reuse rather than duplicate. Close any missing exact mapping of repeated raw labels, complete domain, positive normalizer, raw/subprobability/killed mass and normalized represented law. Source replay for any selected FFBBP theorem; independent mathematical correspondence without source vendoring.
2. Bind actual finite count/rational carrier to Permansson probability rows and measure; keep same-law versus same-data distinction and independent vs dependent composition. Exact inverse is probability-equivalence not raw-list identity. Unsupported real/noncommensurate/signed inputs explicit.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I08.D01`: all-zero normalization.
- `I08.D02`: duplicates dropped.
- `I08.D03`: missing label or changed denominator.
- `I08.D04`: survival subprobability renormalized.
- `I08.D05`: full L1 mislabeled TV.
- `I08.D06`: dependent history treated as IID.

**Exit gate:** Source/type/atom/event/TV correspondence and full independent wire+law controls at declared finite scope.

### I09 — Observation, predictive history and hidden monitor interoperability

**Master-plan links:** XCOMP-10, XC-T04, PD-01, PD-02, PO-01, PO-02, PO-03, R5c-02, R5c-03. **Dependencies:** I03, I04, I08. **Wave:** 3. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `PermanssonResearch/HistorySemantics/ReachableHistory.lean`
- `PermanssonResearch/HistorySemantics/RegimeTransport.lean`
- `PermanssonResearch/PartialObservation/FiniteBeliefCorrespondence.lean`
- `PermanssonResearch/PartialObservation/BeliefPathCorrespondence.lean`
- `PermanssonResearch/Composition/ObserveFirstResidence.lean`

**Proposed files / integration paths**

- `PermanssonResearch/Compatibility/FFBBPObservation.lean`
- `PermanssonResearch/Compatibility/HistoryLawCorrespondenceV2.lean`
- `research/post_v201/compatibility/history_information_contract.v2.json`
- `verification/research/test_xcomp_observation_history_v2.py`

**Required implementation and proof results**

1. Resolve literal public finite observation/channel/variation types under selected source scope. Prove/check exact common-stage joint marked history law with observe-first and after-transition chronology, initial and terminal semantics, hidden monitor before filtering, nonnegative forward mass and complete continuation legality. Do not infer a general posterior from finite law.
2. For supported modes establish correct pointwise vs almost-sure semantics, distinct null atoms vs nonatomic observations, absent blind value, actual attained feasible tree and selected terminal law. Common-channel and independent-product bounds used only with corresponding premises; actual dependent path bound uses actual conditional rows.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I09.D01`: changed observation timing.
- `I09.D02`: same readout different hidden menu or monitor.
- `I09.D03`: future/hidden read.
- `I09.D04`: null default promoted to posterior.
- `I09.D05`: missing label treated as zero error.
- `I09.D06`: blind absent treated as zero.
- `I09.D07`: correct optimum wrong selected terminal law.

**Exit gate:** Selected finite cross-provider observations bind actual laws and required receiving proofs, not just numerical agreement.

### I10 — Structural identification and statistical assurance correspondence

**Master-plan links:** XCOMP-11, XC-T05, EI-01, EI-02, EI-03, NT-02. **Dependencies:** I03, I04, I08, I09. **Wave:** 3. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `PermanssonResearch/Identification/CompatibleModelSet.lean`
- `PermanssonResearch/Identification/FiniteCoverage.lean`
- `apps/permansson/application-successor/src/permansson_app/identification/checker.py`
- `apps/permansson/application-successor/src/permansson_app/identification/coverage.py`
- `research/post_v201/compatibility/PROVIDER_ASSURANCE.md`

**Proposed files / integration paths**

- `PermanssonResearch/Compatibility/FFBBPIdentification.lean`
- `research/post_v201/compatibility/identification_assurance.v2.json`
- `verification/research/test_xcomp_identification_v2.py`

**Required implementation and proof results**

1. Map selected public FFBBP.StructuralFoundations actual theorem types to represented observation-law fibers, typed coarsening inclusion, effect constancy/nonidentification and exact domain membership. Preserve restrictions of finite signed integer interval results; no extrapolation to unrestricted real minimax. New theorem bridge only when existing native proof lacks actual object correspondence.
2. Separate posterior, sampling confidence region, finite sample, exact declared model family, coverage, sign and uniform gap. Require complete transported starts and sampling assumptions. External evidence remains conditional/external unless actual hypotheses and receiving proof are discharged.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I10.D01`: equal baseline observation claimed causal identity.
- `I10.D02`: wrong count scale distinction.
- `I10.D03`: omitted quotient premise.
- `I10.D04`: finite sample declared exhaustive.
- `I10.D05`: opposite signs declared directional.
- `I10.D06`: empty set positive margin.
- `I10.D07`: post-selection claimed prospective.

**Exit gate:** Exact typed finite evidence bridges and explicit unresolved external/model assumptions; no empirical status promotion.

### I11 — Package native R1–R5 as typed consumer-owned composition

**Master-plan links:** A-01, R1, R2, R3, R4, R5, R5c-04, R5c-05, R5c-06. **Dependencies:** I02, I03, I05, I09. **Wave:** 3. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `verification/research/composition/native_graph.py`
- `verification/research/composition/native_run.py`
- `PermanssonResearch/Composition/NativeFiniteGraph.lean`
- `PermanssonResearch/Composition/PipelineSoundness.lean`

**Proposed files / integration paths**

- `apps/permansson/application-successor/src/permansson_app/composition_v2/__init__.py`
- `apps/permansson/application-successor/src/permansson_app/composition_v2/graph.py`
- `apps/permansson/application-successor/src/permansson_app/composition_v2/receivers.py`
- `apps/permansson/application-successor/src/permansson_app/data/schemas/composition_graph.v2.schema.json`
- `apps/permansson/application-successor/tests/test_composition_graph_v2.py`
- `verification/research/test_composition_receiving_v2.py`

**Required implementation and proof results**

1. Keep fixed v1 R1–R5 graph intact. Introduce a versioned application composition selector with registered exact edge rules, independently re-derived child subject/receipt binding, shared budgets and source-owned model/domain. First migrate or explicitly use checkout-required R1–R5 graph under verified source boundary; preserve four coarse roles k0/k1/a0/a1 and actual R5 continuation/monitor semantics.
2. Reject cycles, unsupported rule composition, missing premises and conditional-to-closed promotion; preserve native exact/numeric/interval/evidence-only distinction. Validate producer-to-checker graph re-evaluation and atomic publication. No arbitrary executable workflow supplied by caller.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I11.D01`: role or parent digest substitution.
- `I11.D02`: changed property/start/horizon/label.
- `I11.D03`: incomplete transported starts.
- `I11.D04`: cycle and unregistered rule.
- `I11.D05`: false positive via absent continuation.
- `I11.D06`: two passes with reset work budget.

**Exit gate:** Complete fixed native graph through new application boundary with independently checked actual receipts and old route unchanged.

### I12 — R6 general equilibrium candidate and actual-law edge completion

**Master-plan links:** AE-01, AE-02, A-04, A-01, R6. **Dependencies:** I03, I05, I06, I11. **Wave:** 4. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `PermanssonResearch/Games/EquilibriumRegimeTransport.lean`
- `PermanssonResearch/Composition/EquilibriumSurvivalPort.lean`
- `PermanssonResearch/Composition/FinitePrimitiveSurvival.lean`
- `PermanssonResearch/ApplicationBridge/EquilibriumTransportReceipt.lean`
- `apps/permansson/application-successor/src/permansson_app/proof/equilibrium_transport.py`
- `apps/permansson/application-successor/src/permansson_app/receipts/equilibrium_transport.py`

**Proposed files / integration paths**

- `PermanssonResearch/Composition/EquilibriumPropertyPortV2.lean`
- `apps/permansson/application-successor/src/permansson_app/composition_v2/r6.py`
- `apps/permansson/application-successor/src/permansson_app/proof/equilibrium_transport_v2.py`
- `apps/permansson/application-successor/tests/test_r6_composition_v2.py`
- `verification/research/test_r6_actual_law_v2.py`

**Required implementation and proof results**

1. Audit literal generic receipt domain; extend the existing survival-specific receiving port to bounded declared finite marked-path properties and actual typed primitives where the original theorem applies. Separate baseline/intervention approximate models, fixed original intervention roles and model approximation; check every start and actual joint policy distance. Reuse known proof; no global equilibrium solver.
2. Check original-unit regrets and discounted residuals at actual opponents; all-tied identity separate from missing gap, joint versus independent policy, direct reference-distance proof where needed. Reflect two-leg errors and original margin; integrate actual R6 edge in graph with receiving proof; no regret-only inference. If extension proof fails retain prior survival-only scope and mark broader property unsupported.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I12.D01`: both nonzero role errors.
- `I12.D02`: changed held-fixed roles.
- `I12.D03`: false original margin.
- `I12.D04`: all ties vs missing gap.
- `I12.D05`: correlated equal marginals.
- `I12.D06`: both players independently projected claimed Nash.
- `I12.D07`: omitted start or wrong comparator.

**Exit gate:** Compiled generic receiving port for supported exact input domain and actual graph edge, not just isolated arithmetic receipt.

### I13 — R7 interval composition with full actual-law binding

**Master-plan links:** CT-05, R7, A-01, XCOMP-06, XC-T10. **Dependencies:** I07, I11, I12. **Wave:** 4. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `PermanssonResearch/ContinuousTime/KilledIntervalPort.lean`
- `PermanssonResearch/ContinuousTime/BudgetIntervalPort.lean`
- `PermanssonResearch/ContinuousTime/StoppedTrajectoryTV.lean`
- `apps/permansson/application-successor/src/permansson_app/ct_contract.py`
- `apps/permansson/application-successor/src/permansson_app/engines/ct_interval.py`
- `apps/permansson/application-successor/src/permansson_app/receipts/ct_interval.py`
- `apps/permansson/application-successor/src/permansson_app/proof/ct_killed_emit.py`

**Proposed files / integration paths**

- `PermanssonResearch/Composition/ContinuousTimeIntervalPortV2.lean`
- `apps/permansson/application-successor/src/permansson_app/composition_v2/r7.py`
- `apps/permansson/application-successor/src/permansson_app/proof/ct_interval_v2.py`
- `apps/permansson/application-successor/src/permansson_app/data/schemas/ct_composition.v2.schema.json`
- `apps/permansson/application-successor/tests/test_r7_composition_v2.py`
- `verification/research/test_ct_actual_interval_v2.py`

**Required implementation and proof results**

1. Lift current point-start killed, endpoint and conditional-budget candidate routes to explicitly enumerated full-start domains and supplied rational initial laws where proved. Check actual generator/clock, typed model and property on each leg; retain killed path vs endpoint distinction and signed omitted-score bound. Separate error expression from actual margin certificate; prove applied bound and avoid double counting.
2. Use rigorous outward rational intervals, strict Poisson tail ratio and validated score/threshold bounds; propagate both legs, absolute value and infimum across complete domain. An interval crossing the relevant cut is unresolved. Integrate registered R7 node into new composition graph, keeping scalar exp backend optional and independently checked.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I13.D01`: endpoint substituted for killed event.
- `I13.D02`: time zero outside region.
- `I13.D03`: missing start or altered rate.
- `I13.D04`: signed omitted score treated as probability.
- `I13.D05`: negative margin or zero lower bound rounded positive.
- `I13.D06`: valid scalar interval wrong original process.

**Exit gate:** Actual selected time/path property theorem + literal receipts + graph transport + numeric enclosures; unsupported types remain explicit.

### I14 — Generic predictive-history and richness receiving proofs

**Master-plan links:** PD-01, PD-02, NT-01, NT-02, XCOMP-10. **Dependencies:** I03, I09. **Wave:** 3. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `PermanssonResearch/HistorySemantics/Signature.lean`
- `PermanssonResearch/HistorySemantics/FiniteRefinement.lean`
- `PermanssonResearch/HistorySemantics/LayeredRefinement.lean`
- `PermanssonResearch/Nontriviality/RichnessTransport.lean`
- `apps/permansson/application-successor/src/permansson_app/engines/history_quotient.py`
- `apps/permansson/application-successor/src/permansson_app/proof/generalized.py`

**Proposed files / integration paths**

- `PermanssonResearch/ApplicationBridge/HistoryQuotientReceiptV2.lean`
- `apps/permansson/application-successor/src/permansson_app/proof/history_quotient_v2.py`
- `apps/permansson/application-successor/src/permansson_app/receipts/history_evidence_v2.py`
- `apps/permansson/application-successor/tests/test_history_quotient_v2.py`
- `verification/research/test_history_quotient_reflection_v2.py`

**Required implementation and proof results**

1. Verify residual domain of current selected deterministic binary one-tick emitter; generalize finite labeled rational histories, declared mark alphabet, admissible restart, common stage/horizon and all feasible intervention labels where proof reflection permits. Bind full signature incl readout and common support; verify stable refinement, termination and quotient property descent only with actual premises.
2. Reuse nontriviality and uniqueness proofs with explicit forward vs persistent richness and verified separation/occupation assumptions; support scoped evidence rather than universal numerical richness. Preserve equality of law vs equality of readout vs predictive equivalence.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I14.D01`: baseline matches but intervention differs.
- `I14.D02`: one-tick equality not stable.
- `I14.D03`: same future laws different readout.
- `I14.D04`: off-support restart.
- `I14.D05`: monitor not factored through quotient.
- `I14.D06`: pointwise richness claimed persistent.

**Exit gate:** Compile literal generic supported finite receipt; independent recomputation and actual quotient/property theorem bind the same subject.

### I15 — Belief chronology, full policy receipt and general theorem-evidence integration

**Master-plan links:** PO-01, PO-02, PO-03, PO-04, XCOMP-10, A-05. **Dependencies:** I03, I09, I11. **Wave:** 3. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `PermanssonResearch/PartialObservation/ConditionalBelief.lean`
- `PermanssonResearch/PartialObservation/BeliefBellman.lean`
- `PermanssonResearch/PartialObservation/BeliefPathCorrespondence.lean`
- `PermanssonResearch/Composition/CompleteBeliefValue.lean`
- `apps/permansson/application-successor/src/permansson_app/engines/belief_tree.py`
- `apps/permansson/application-successor/src/permansson_app/proof/belief_emit.py`

**Proposed files / integration paths**

- `PermanssonResearch/ApplicationBridge/BeliefLawReceiptV2.lean`
- `apps/permansson/application-successor/src/permansson_app/proof/belief_law_v2.py`
- `apps/permansson/application-successor/src/permansson_app/composition_v2/belief.py`
- `apps/permansson/application-successor/src/permansson_app/data/schemas/belief_law_evidence.v2.schema.json`
- `verification/research/test_belief_receiving_v2.py`

**Required implementation and proof results**

1. Reuse actual parameterized disintegration and a.e. law/finite-menu attainment. Bind both finite chronology conventions to installed receipt and actual selected terminal/monitor law with exact menus and complete positive-mass history. Reuse existing finite hidden-support and blind-policy results; no unconditional infinite-horizon general belief solve.
2. Expose general standard-Borel theorem-evidence instances only for exact constructed measurable objects and all discharged premises. Add countercontrols distinguishing nonatomic support, marginal-specific versions, pointwise vs a.e. legality and hidden monitor augmentation. Do not replace general measurable proof with finite numeric Bayes.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I15.D01`: null singleton classified impossible.
- `I15.D02`: changed observation marginal reuses old a.e. proof.
- `I15.D03`: unknown or empty common menu.
- `I15.D04`: hidden state read.
- `I15.D05`: terminal law or chronology swapped.
- `I15.D06`: absent blind value becomes zero.

**Exit gate:** New receiving finite-law receipt passes actual proof replay; general evidence remains theorem-specific and premise-scoped.

### I16 — Identification and coverage literal receipt integration

**Master-plan links:** EI-01, EI-02, EI-03, XCOMP-11, A-01, A-05. **Dependencies:** I03, I10. **Wave:** 3. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `PermanssonResearch/Identification/CompatibleModelSet.lean`
- `PermanssonResearch/Identification/FiniteCoverage.lean`
- `apps/permansson/application-successor/src/permansson_app/identification/checker.py`
- `apps/permansson/application-successor/src/permansson_app/identification/replay.py`
- `apps/permansson/application-successor/src/permansson_app/identification/coverage.py`

**Proposed files / integration paths**

- `PermanssonResearch/ApplicationBridge/IdentifiedSetReceiptV2.lean`
- `apps/permansson/application-successor/src/permansson_app/proof/identified_set_v2.py`
- `apps/permansson/application-successor/src/permansson_app/composition_v2/identified_set.py`
- `apps/permansson/application-successor/src/permansson_app/data/schemas/identified_set_evidence.v2.schema.json`
- `apps/permansson/application-successor/tests/test_identified_set_receiving_v2.py`
- `verification/research/test_coverage_correspondence_v2.py`

**Required implementation and proof results**

1. Construct exact receiving theorem for explicitly enumerated finite compatible model family and complete transported starts; verify min/max signed effect, minimum absolute effect, zero witness, sign and nonempty-domain predicates. Numeric candidate must not self-certify membership/exhaustiveness beyond declared family.
2. Reflect selected finite count-law confidence guarantee under exact supplied design assumptions, simultaneous coverage event, freeze/cutoff and structural constraints. Distinguish model membership, coverage, posterior, direction, uniform margin and scientific identification. Conditional theorem stays conditional until external premises proven; no claims from historical observational datasets.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I16.D01`: missing compatible model or start.
- `I16.D02`: opposite signs with nonzero absolute gap.
- `I16.D03`: empty compatible set.
- `I16.D04`: arbitrarily small positive effects.
- `I16.D05`: wrong sample size/dependent design.
- `I16.D06`: after-known freeze or mislabelled confidence.
- `I16.D07`: coverage mistaken for causal identification.

**Exit gate:** Literal scoped proof and receipt correspondence for finite family; statistical conditions explicit and independently checked where possible.

### I17 — X1 and AE application packaging and full literal benchmark replay

**Master-plan links:** A-03, A-04, AE-01, AE-02. **Dependencies:** I03, I05, I12. **Wave:** 4. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `apps/permansson/application-successor/src/permansson_app/benchmark_candidate.py`
- `apps/permansson/application-successor/src/permansson_app/benchmark_sources.py`
- `apps/permansson/application-successor/src/permansson_app/x1_candidate.py`
- `verification/research/approx_equilibrium/`
- `research/paper_closures/spec/certificates/x1_exact_tables.json`

**Proposed files / integration paths**

- `apps/permansson/application-successor/src/permansson_app/benchmarks_v2/__init__.py`
- `apps/permansson/application-successor/src/permansson_app/benchmarks_v2/source_contract.py`
- `apps/permansson/application-successor/src/permansson_app/data/schemas/benchmark_candidate.v2.schema.json`
- `apps/permansson/application-successor/tests/test_benchmark_installed_v2.py`
- `verification/research/test_benchmark_receiving_v2.py`

**Required implementation and proof results**

1. Recheck X1 full literal 18-state model, exact eight variants, all actual comparison starts, historical transition/terminal tables and class/occupation targets. Do not replace with a smaller illustrative model. Keep existing checkout-backed verified-source worker. Establish installed route by reviewed packaging of permitted exact sources/fixtures or explicitly support checkout-required mode only.
2. Four AE operations regret, local kite repair, discounted verification and transport reuse original research CLI and independent checker. Freeze source bytes, exact supported limits, original-unit and normalization semantics, receiving proof where actually implemented. No arbitrary sys.path injection or undeclared checkout execution.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I17.D01`: wrong fixed table or missing comparison start.
- `I17.D02`: two-world reduction substituted for full model.
- `I17.D03`: wrong learner/equilibrium mode.
- `I17.D04`: outside kite and fake repair.
- `I17.D05`: missing packaged resource or foreign checkout.
- `I17.D06`: silent widened dimensions or changed payoff units.

**Exit gate:** Real installed-wheel and archive-derived-wheel replay of exact benchmark/candidate scope, or explicit checkout-only status with verified source.

### I18 — Nonfinite expert evidence catalogue and typed premise consumers

**Master-plan links:** A-05, A-02, M-08, PO-02, PO-04. **Dependencies:** I03, I15. **Wave:** 4. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `apps/permansson/application-successor/src/permansson_app/expert/nonfinite_contract.py`
- `apps/permansson/application-successor/src/permansson_app/proof/evidence_consumer.py`
- `PermanssonResearch/Probability/FirstMomentDualAttainment.lean`
- `PermanssonResearch/Probability/FirstMomentAttainment.lean`

**Proposed files / integration paths**

- `apps/permansson/application-successor/src/permansson_app/expert/theorem_evidence_v2.py`
- `apps/permansson/application-successor/src/permansson_app/expert/typed_premises_v2.py`
- `apps/permansson/application-successor/src/permansson_app/data/schemas/nonfinite_expert.v2.schema.json`
- `apps/permansson/application-successor/src/permansson_app/data/nonfinite_evidence_catalog.v2.json`
- `apps/permansson/application-successor/tests/test_nonfinite_evidence_v2.py`

**Required implementation and proof results**

1. Preserve two existing real Dirac proof instances. Resolve literal compiled first-moment, optimal coupling, contraction, regenerative occupation, compact Feller and general belief providers; select only constructed instances or exact theorem/premise evidence. Require source, full type, actual measure/model, applicable moment and measurability assumptions and verified discharges. No arbitrary symbolic inference.
2. Version the theorem-source lookup separately from genuine receiving-proof execution; support conditional evidence when some hypotheses are supplied but not established. Strong theorem scope does not imply computable numerical routine.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I18.D01`: bare declaration name.
- `I18.D02`: missing moment/regularity/existence premise.
- `I18.D03`: wrong measure/model proof.
- `I18.D04`: forged type or source.
- `I18.D05`: unbounded input.
- `I18.D06`: evidence lookup labelled compiled proof.

**Exit gate:** Scoped typed catalogue, actual generated receiving proofs for selected instances, explicit unsupported mathematical domains.

### I19 — Evidence-only source lineage and neutral semantic adapters

**Master-plan links:** A-06, EI-01, EI-03. **Dependencies:** I00, I02. **Wave:** 1. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `apps/permansson/application-successor/src/permansson_app/domain/importer.py`
- `apps/permansson/application-successor/src/permansson_app/domain/clock.py`
- `apps/permansson/application-successor/src/permansson_app/domain/bundle.py`
- `apps/permansson/application-successor/src/permansson_app/domain/roles.py`
- `apps/permansson/application-successor/src/permansson_app/domain/adapters/`
- `apps/permansson/application-successor/docs/DOMAIN_IMPORTS.md`

**Proposed files / integration paths**

- `apps/permansson/application-successor/src/permansson_app/domain/lineage_v2.py`
- `apps/permansson/application-successor/src/permansson_app/domain/transform_manifest_v2.py`
- `apps/permansson/application-successor/src/permansson_app/domain/semantic_v2/__init__.py`
- `apps/permansson/application-successor/src/permansson_app/data/schemas/source_lineage.v2.schema.json`
- `apps/permansson/application-successor/tests/test_domain_lineage_v2.py`
- `verification/research/test_neutral_source_provenance_v2.py`

**Required implementation and proof results**

1. Reuse the six existing read-only importers and safe archive indexing; add generic transformation manifests binding exact source/member/row identifiers, content hashes, parser/transform version, units, timezones, event vs known-at timestamps, revisions, roles, duplicate policy, missingness and censoring. Synthetic public-service or machine fixtures demonstrate lineage and prospective freeze.
2. Historical archives only for permissible provenance/metadata and immutable evidence preservation; retain source nonclaims, no domain-specific intervention optimization, new operational model or inferred transition probabilities. Require exact rights and source inventory for case-specific provenance, record unresolved scope. Do not execute code from archives.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I19.D01`: future leak or timezone ambiguity.
- `I19.D02`: duplicate row or wrong artifact role.
- `I19.D03`: modified source bytes.
- `I19.D04`: missingness treated as zero.
- `I19.D05`: retrospective data promoted to prospective.
- `I19.D06`: descriptive import promoted to identified model.

**Exit gate:** Read-only provenance replay with exact transformation lineage and explicit nonclaims; no real-world strategy inference.

### I20 — Unified successor candidate registry, dispatch and reports

**Master-plan links:** A-01, A-02, A-03, A-04, A-05, A-06, A-07, A-09, XCOMP-08. **Dependencies:** I03, I05, I06, I08, I11, I12, I13, I14, I15, I16, I17, I18, I19. **Wave:** 5. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `apps/permansson/application-successor/src/permansson_app/data/capabilities.json`
- `apps/permansson/application-successor/src/permansson_app/data/claim_registry.json`
- `apps/permansson/application-successor/src/permansson_app/generalized_candidate.py`
- `apps/permansson/application-successor/src/permansson_app/benchmark_candidate.py`
- `apps/permansson/application-successor/src/permansson_app/reports.py`
- `apps/permansson/application-successor/src/permansson_app/acceptance.py`
- `research/post_v201/next_integration/candidate_registry.v1.json`

**Proposed files / integration paths**

- `apps/permansson/application-successor/src/permansson_app/successor_candidate_v2.py`
- `apps/permansson/application-successor/src/permansson_app/candidate_registry_v2.py`
- `apps/permansson/application-successor/src/permansson_app/candidate_reports_v2.py`
- `apps/permansson/application-successor/src/permansson_app/data/successor_candidate_registry.v2.json`
- `apps/permansson/application-successor/src/permansson_app/data/schemas/successor_candidate_request.v2.schema.json`
- `apps/permansson/application-successor/src/permansson_app/data/schemas/successor_candidate_result.v2.schema.json`
- `apps/permansson/application-successor/tests/test_successor_dispatch_v2.py`
- `apps/permansson/application-successor/tests/test_candidate_legacy_regression_v2.py`

**Required implementation and proof results**

1. A single explicitly versioned candidate entry point selects closed enumerated capability/mode/platform/provider tuples and registered graph edges. Preserve original exact26+C10/C11 dispatcher, schemas, statuses, acceptance and package contract. Reuse staged generalized and benchmark engines via reviewed wrappers; no duplicate engines. Generate distinct numeric/interval/conditional/evidence-only/receiving-proof results with uncertainty and authorization flags.
2. Inventory every hard-coded consumer of registry IDs, schema IDs, proof/result dimensions, package metadata and discovery. Stage prospective successor package version/metadata and migration contract separately; never publish different bytes under an existing release version. Maintain versioned backwards-compatible legacy fixtures. A candidate support entry is not active or production-qualified.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I20.D01`: wildcard profile accepted.
- `I20.D02`: legacy request silently routed to new mode.
- `I20.D03`: numeric/interval or proof status conflation.
- `I20.D04`: unsupported platform or unqualified provider.
- `I20.D05`: new registry active via caller field.
- `I20.D06`: same released version with changed distributed bytes.

**Exit gate:** Unified installed candidate entry point with exhaustive enumerated registry contract, independent checking and unchanged historical active routes.

### I21 — Full installed artifact and platform qualification

**Master-plan links:** A-08, A-09, XCOMP-06, XCOMP-08. **Dependencies:** I05, I20. **Wave:** 5. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `verification/research/successor_release_candidate.py`
- `verification/research/next_integration_installed.py`
- `verification/application_successor/check_installed_package.py`
- `apps/permansson/application-successor/scripts/build_distributions.py`
- `apps/permansson/application-successor/requirements-build.lock`

**Proposed files / integration paths**

- `verification/research/unified_installed_qualification.py`
- `verification/research/test_unified_installed_qualification.py`
- `research/post_v201/unified_integration/platform_matrix.v2.json`
- `research/post_v201/unified_integration/artifact_scope.v2.json`

**Required implementation and proof results**

1. Run #155 historical gate unchanged on exact anchor; new v2 scope on enlarged candidate. Build exact pinned candidate distributions twice, rebuild exact normalized sdist twice, check complete wheel payload and deterministic bytes where required, install both routes in fresh CPython 3.12 and 3.13 Linux x86_64 environments. Install and verify hash-locked dependencies; no ambient checkout/PYTHONPATH, no undeclared network. Record actual metadata, wheel/sdist hashes, exact installed resources and all selected tests.
2. Run full legacy application and new selected scenarios, exact proof emit/replay with installed request/receipt bytes, all negative resource/input cases and real aggregate budget tests. Windows/macOS optional supported targets only after actual OS architecture/interpreter and equivalent enforcement/replay; unsupported otherwise. Do not infer qualification from Windows legacy tests.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I21.D01`: same minor interpreter used twice.
- `I21.D02`: package imports source checkout.
- `I21.D03`: sdist wheel payload differs.
- `I21.D04`: missing lock dependency or fixture.
- `I21.D05`: proof source from different request.
- `I21.D06`: unbounded output/child leak.
- `I21.D07`: unqualified platform marked supported.

**Exit gate:** Complete per-distribution/per-platform literal execution results, or explicit disabled tuple. No release authorization yet.

### I22 — All ten interoperability slices and reverse-dependency regression

**Master-plan links:** XCOMP-07, XCOMP-08, XC-T01, XC-T02, XC-T03, XC-T04, XC-T05, XC-T06, XC-T07, XC-T08, XC-T09, XC-T10. **Dependencies:** I04, I06, I07, I08, I09, I10, I12, I13, I20, I21. **Wave:** 6. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `research/post_v201/compatibility/provider_assurance.v1.json`
- `verification/research/assurance_qualification.py`
- `research/post_v201/compatibility/provider_replay_reference.v1.json`
- `research/post_v201/next_integration/observations/native_providers_baseline.v1.json`

**Proposed files / integration paths**

- `research/post_v201/compatibility/acceptance_matrix.v2.json`
- `research/post_v201/compatibility/fixture_manifest.v2.json`
- `research/post_v201/compatibility/release_compatibility.v2.json`
- `research/post_v201/compatibility/COMPATIBILITY_POLICY_V2.md`
- `verification/research/xcomp/qualify_v2.py`
- `verification/research/test_xcomp_integration_v2.py`

**Required implementation and proof results**

1. Freeze exact consumer-selected producer/receiver identities, source and binary/package digests, lock closures, modes, domains, native formats, rule/axiom policies, resource profiles, test method identities and explicit unsupported exclusions for XC-T01–10. Preserve v1.3.1 stage DAG S0–S6 per tuple; full portfolio status requires every applicable obligation, but unrelated native work not blocked.
2. Execute actual selected provider, independent reference check, receiving proof if claimed and installed qualification; include one neutral end-to-end composition and legacy OPICA/Gram reference replay without repinning. Affected reverse-dependency graph maps changed source/provider/mapping/lock/registry to requalification; unknown impact fail closed. No skipped required test or after-result scope reduction.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I22.D01`: failed tuple reused.
- `I22.D02`: wrong native/semantic digest.
- `I22.D03`: unobserved or missing premise.
- `I22.D04`: changed receiver pin/lock or mapping.
- `I22.D05`: legacy consumer bypass.
- `I22.D06`: unapproved scope reduced after failure.
- `I22.D07`: numeric-only result marked Lean established.

**Exit gate:** Per-tuple evidence and explicit blockers for all 10 planned slices, stage-specific statuses and no unsupported portfolio-wide claim.

### I23 — Staged release and workflow/security transition dossier

**Master-plan links:** A-09, XCOMP-08, A-07. **Dependencies:** I00, I20, I21. **Wave:** 5. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `docs/operations/successor_release_candidate_v1.md`
- `docs/operations/next_application_release_policy_candidate.md`
- `verification/application_successor/release_gate.py`
- `verification/integrity/policy.py`
- `docs/operations/pr113_required_gate_replacement_unapproved/`

**Proposed files / integration paths**

- `docs/operations/unified_release_policy_candidate_v2.md`
- `research/post_v201/unified_integration/release_policy_candidate.v2.json`
- `docs/operations/unified_workflow_candidate/manifest.json`
- `docs/operations/unified_workflow_candidate/qualification.yml`
- `verification/research/test_unified_policy_transition_v2.py`

**Required implementation and proof results**

1. Create reviewed inactive successor policy with exact new/old registry ID sets, versioned schema/routing and qualification methods, supported selected vs full releases, actual artifact and evidence bindings, package version proposal and independent expected identities. Preserve historic require_full_scope and CLAIMS; no activation required for candidate tests.
2. Stage dedicated candidate qualification workflow outside .github/workflows with immutable proposed action pins, permissions, triggers, names, isolation, source/event and attempt binding, authenticated upload/download and artifact verification, and exact old/new workflow hash inventory. Investigate Node20 deprecation separately within staged policy; no unreviewed pin, permission or workflow change. Actual active migration only after required owner and independent scope-specific review.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I23.D01`: legacy 26-profile gate relaxed.
- `I23.D02`: fake reviewer or owner flags.
- `I23.D03`: same context name collides with required check.
- `I23.D04`: wrong artifact run/attempt.
- `I23.D05`: unknown or changed action pin.
- `I23.D06`: policy must activate itself to qualify.

**Exit gate:** Reviewable inactive policy and workflow candidate + executable negative controls; external approval remains separate.

### I24 — Engineering dossier for all 45+11 historical criteria

**Master-plan links:** A-10, NOV, M-01, M-02, M-03, M-04, M-05, M-06, M-07, M-08. **Dependencies:** I00, I03. **Wave:** 1. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `docs/reference/CASE_SOURCE_CROSSWALK.md`
- `research/post_v201/next_integration/effective_status.v1.json`
- `verification/integrity/`
- `docs/operations/PR113_MERGE_COMPLETION_2026-10-28.md`

**Proposed files / integration paths**

- `research/post_v201/unified_integration/certification_target.v2.json`
- `research/post_v201/unified_integration/case_evidence_crosswalk.v2.json`
- `research/post_v201/unified_integration/review_decision_schema.v2.json`
- `verification/research/historical_case_dossier_v2.py`
- `verification/research/test_historical_case_dossier_v2.py`

**Required implementation and proof results**

1. Map each original frozen criterion and later claim to exact FQN/type/premises, positive and negative controls, actual checked source and artifact identity. Maintain distinct original_45/D-08 versus later_11/D8. Reuse Tranche 3–10 and PR113 authenticated source/job machinery; produce separate engineering candidate evidence with exact review scope.
2. Record 15 pending, 30 partial-scope and 11 source-present/review-pending unchanged unless genuine authorized independent decisions occur outside implementation. Implement detached reviewer identity/role/scope/revocation verification, not fabricated decisions. Distinguish mathematical, engineering, scholarly, and empirical review.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I24.D01`: omitted case.
- `I24.D02`: case IDs conflated.
- `I24.D03`: source present marked reviewed.
- `I24.D04`: wrong PR/attempt or reviewer scope.
- `I24.D05`: self-review claimed independent.
- `I24.D06`: review withdrawn but accepted.

**Exit gate:** 56/56 evidence dossiers with explicit missing obligations and reviewer readiness; genuine independent acceptance never manufactured.

### I25 — Theorem-level novelty and prior-art crosswalk

**Master-plan links:** NOV, A-10, A-11. **Dependencies:** I00, I01. **Wave:** 1. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `paper2/v2.0.1/indices/statement_index.json`
- `docs/research/UNIQUENESS_CROSSWALK.md`
- `docs/research/GENERALIZED_DYNAMICS_CROSSWALK.md`
- `docs/reference/CASE_SOURCE_CROSSWALK.md`

**Proposed files / integration paths**

- `research/novelty/statement_catalog.v2.json`
- `research/novelty/literature_register.v2.json`
- `research/novelty/theorem_crosswalk.v2.json`
- `research/novelty/prior_art_comparison.md`
- `research/novelty/novelty_boundaries.md`
- `verification/research/test_novelty_catalog_integrity_v2.py`

**Required implementation and proof results**

1. Use actual 147 indexed numbered items, 24 older core interpretations, 56 separate case/claim entries and subsequent new statements; retain definition/example/lemma/theorem classification and actual theorem source. Crosswalk precise assumptions and conclusions rather than names. Read primary full texts listed in master prior-art register and newly relevant verified literature before each novelty assessment. Respect source and licensing limits.
2. Record established result/formalization/new synthesis/framework-specific result/counterexample/unresolved, exact reference and premise differences. Complete five historical pending entries and three incomplete reconciliations or record specific open reasons. Do not claim originality merely because Lean checks or based on absence of search hits. Independent scholarly review separate.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I25.D01`: definition counted as theorem.
- `I25.D02`: duplicate statement ID or mismatched manuscript label.
- `I25.D03`: known substrate relabeled novel.
- `I25.D04`: bibliographic discovery claimed full comparison.
- `I25.D05`: unreviewed priority claim.

**Exit gate:** Complete traceable statement inventory and source/primary-literature comparison at available scope; unresolved entries explicit.

### I26 — New full manuscript and reference guide candidate

**Master-plan links:** A-11, NOV. **Dependencies:** I12, I13, I14, I15, I16, I18, I19, I20, I22, I24, I25. **Wave:** 6. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `paper2/v2.0.1/indices/statement_index.json`
- `paper2/addenda/generalized-dynamics-candidate/README.md`
- `docs/research/GENERALIZED_DYNAMICS_CROSSWALK.md`
- `docs/reference/CASE_SOURCE_CROSSWALK.md`

**Proposed files / integration paths**

- `paper2/next-edition-candidate/main.tex`
- `paper2/next-edition-candidate/indices/statement_index.json`
- `paper2/next-edition-candidate/indices/source_crosswalk.json`
- `paper2/next-edition-candidate/appendices/compatibility.tex`
- `docs/reference/next-edition-candidate/README.md`
- `docs/reference/next-edition-candidate/source_catalog.json`
- `research/post_v201/unified_integration/publication_candidate.v2.json`
- `verification/research/test_next_edition_concordance.py`

**Required implementation and proof results**

1. Create full new manuscript/guide candidate after source and mathematical acceptance gates, not just another addendum. Preserve reviewed v2.0.1/v1.1.1 originals, exact hashes and old conclusions. Integrate all qualified new mathematical statements, scope restrictions, counterexamples, selected app contracts, compatibility and source/evidence crosswalk. Keep manuscript version provisional until owner review.
2. Generate literal statement/source/guide chapter/case/provider catalog from exact new source; rerun neutral numerical examples, generate companion and artifact manifest. Two clean reproducible builds, inspect every rendered page/equation/table/link/font/clipping issue, record PDF and page hashes or actual reproducibility limitation. No new empirical conclusions or claim of external review.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I26.D01`: prose exceeds theorem hypotheses.
- `I26.D02`: paper claims active unsupported app capability.
- `I26.D03`: historical edition bytes changed.
- `I26.D04`: wrong source/case label.
- `I26.D05`: missing link or failed visual QA.
- `I26.D06`: review/publication status invented.

**Exit gate:** Full reviewable manuscript and guide candidate plus exact source-to-prose crosswalk and reproducibility receipts. Publish only by separate authorization.

### I27 — Integrated build, source seal and qualification report

**Master-plan links:** A-01, A-08, A-09, A-10, A-11, XCOMP-07, XCOMP-08, NOV. **Dependencies:** I00, I21, I22, I23, I24, I25, I26. **Wave:** 7. **Status:** PLANNED_NOT_EXECUTED.

**Existing providers to inspect and reuse**

- `verification/research/next_integration_qualification.py`
- `verification/research/assurance_qualification.py`
- `verification/research/successor_release_candidate.py`
- `verification/integrity/ci_context.py`

**Proposed files / integration paths**

- `research/post_v201/unified_integration/qualification_scope.v2.json`
- `research/post_v201/unified_integration/control_crosswalk.v2.json`
- `research/post_v201/unified_integration/candidate_manifest.v2.json`
- `verification/research/unified_integration_qualification.py`
- `verification/research/test_unified_qualification.py`
- `docs/operations/UNIFIED_INTEGRATION_HANDOFF.md`

**Required implementation and proof results**

1. Freeze actual candidate source/branch and exact discovered method IDs and elaborated theorem fingerprints after implementation and before qualifying execution. Verify both Lean targets, complete root imports, transitive axiom/type inventory, source firewall, full inherited regressions and selected receiving proofs, all new planned controls, installed artifacts, actual provider replays and old source preservation. Source-seal report generated outside checkout, no self-referential commit hashes.
2. Integrate all successful independently scoped packages in one draft PR; unresolved optional or rights-gated portions remain clearly disabled, not silently omitted. Actual hosted PR synthetic H/S/B and main merge M identities, raw run/attempt logs and authenticated artifacts recorded; requalify any touched dependency. Separate staging merge, active transition, independent 45+11 decisions and release authority.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I27.D01`: stale synthetic source or moved branch.
- `I27.D02`: test discovery count equals expected but wrong methods.
- `I27.D03`: skip/xfail treated as pass.
- `I27.D04`: uncompiled theorem type fingerprint.
- `I27.D05`: changed source or package under prior receipt.
- `I27.D06`: missing provider or external review treated complete.

**Exit gate:** All selected mandatory source and execution gates passed or recorded as blocked without promotion. All six unchanged workflows green, exact-head merge and real merged-main replay required before any release decision.

### I28 — Conditional research extension: non-common-clock continuous time

**Master-plan links:** CT-06. **Dependencies:** I00, I13. **Wave:** 4. **Status:** PLANNED_RESEARCH_GATED.

**Existing providers to inspect and reuse**

- `PermanssonResearch/ContinuousTime/UniformizedSemigroup.lean`
- `PermanssonResearch/ContinuousTime/ActualClockPath.lean`
- `PermanssonResearch/ContinuousTime/StoppedTrajectoryTV.lean`

**Proposed files / integration paths**

- `PermanssonResearch/ContinuousTime/ExtendedClock/Scope.lean`
- `PermanssonResearch/ContinuousTime/ExtendedClock/HoldingLaw.lean`
- `verification/research/test_extended_clock_scope.py`
- `paper2/addenda/extended-clock-candidate/README.md`

**Required implementation and proof results**

1. Research-gated: inspect existing finite generator converse and uniformization before adding state-dependent true-jump interpretation; target a genuinely different bounded finite holding-law or finite semi-Markov slice if actual path correspondence can compile. Declare solution/clock/filtration/nonexplosion premises and actual retention event. A broader PDMP/ODE/SDE roadmap is a scope specification only unless real proofs completed. No unrestricted solver.
2. Keep real path vs sampled path, event clock vs physical flow, and controlled vs exogenous holding distinct. Only admit proved neutral mathematical slice.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I28.D01`: changed clock reused as common clock.
- `I28.D02`: nonexplosion assumed from finite sampled time.
- `I28.D03`: sampled membership claimed through-time.
- `I28.D04`: state-dependent dwell law replaced by tick frequency.

**Exit gate:** Optional compiled new slice with actual path and controls; otherwise record exact theorem blocker, no placeholder module or capability.

### I29 — Conditional research extension: measurable control beyond common finite menu

**Master-plan links:** PO-04. **Dependencies:** I00, I15. **Wave:** 4. **Status:** PLANNED_RESEARCH_GATED.

**Existing providers to inspect and reuse**

- `PermanssonResearch/PartialObservation/BeliefBellman.lean`
- `PermanssonResearch/PartialObservation/BeliefPathCorrespondence.lean`

**Proposed files / integration paths**

- `PermanssonResearch/PartialObservation/AdvancedControl/Scope.lean`
- `PermanssonResearch/PartialObservation/AdvancedControl/CompactMenu.lean`
- `verification/research/test_advanced_belief_scope.py`

**Required implementation and proof results**

1. Research-gated: audit weak-Feller and measurable selection/attainment under pinned Mathlib. Target explicit compact or countable-menu subclass only if measurability, nonempty admissible action set, exact policy class, actual value and attainment or epsilon-optimality are proved. Preserve existing common finite action proof. Do not assert general decentralized or continuous-time POMDP results.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I29.D01`: measurable maximizer asserted from pointwise existence.
- `I29.D02`: supremum mislabeled attained.
- `I29.D03`: hidden feasibility assumed from a.e. support.
- `I29.D04`: weak continuity inferred from disintegration.

**Exit gate:** Optional literal theorem at declared scope or explicit research blocker. No stub or numeric promotion.

### I30 — Conditional research extension: certified non-enumerated uncertainty sets

**Master-plan links:** EI-02, EI-03. **Dependencies:** I00, I16, I06. **Wave:** 4. **Status:** PLANNED_RESEARCH_GATED.

**Existing providers to inspect and reuse**

- `PermanssonResearch/Identification/CompatibleModelSet.lean`
- `PermanssonResearch/Identification/FiniteCoverage.lean`
- `PermanssonResearch/Compatibility/ExternalLPStandardForm.lean`

**Proposed files / integration paths**

- `PermanssonResearch/Identification/OuterSet/CertifiedBounds.lean`
- `apps/permansson/application-successor/src/permansson_app/identification/outer_set_v2.py`
- `verification/research/test_identified_outer_set_v2.py`

**Required implementation and proof results**

1. Research-gated: bounded neutral rational polytope or interval outer region with explicit nonempty compatible domain and verified inclusion. Prove full-domain lower/upper effect bounds via exact certificate and receiving theorem for the supported affine/interval subclass; never substitute finite grid/sample enumeration for continuum coverage. Additional sampling/selection assumptions remain explicit.

**Mandatory discriminator controls (planning IDs, not executed tests)**

- `I30.D01`: empty set positive certificate.
- `I30.D02`: sample coverage of continuum.
- `I30.D03`: nonlinear objective treated as affine.
- `I30.D04`: sign certainty from absolute margin.
- `I30.D05`: misspecified structural model treated covered.

**Exit gate:** Optional checked outer-bound theorem and independent certificate; unsupported continuous family remains unresolved.

### Existing-file wiring and preservation map

| Existing path | Required handling |
|---|---|
| `PermanssonResearch.lean` | Append only actual new research imports in deterministic order; preserve all predecessor bytes outside additions and rerun full direct import gate. |
| `apps/permansson/application-successor/IMPLEMENTATION_MANIFEST.json` | Reconcile actual tracked application inventory after additive candidate files; preserve existing file identity/role contract; regenerate from new selected tree, not guessed path count. |
| `apps/permansson/application-successor/docs/README.md` | Add next candidate entry point and explicit mode/authority/platform restrictions; preserve old instructions. |
| `apps/permansson/application-successor/docs/GENERALIZED_DYNAMICS_CANDIDATE.md` | Keep v1 route intact; link v2 candidate and migration notes, do not claim installed/production support before qualification. |
| `docs/operations/README.md` | Link inactive policy candidate and exact historical/new gate runbooks. |
| `research/post_v201/compatibility/README.md` | Add navigation to versioned tuple/compatibility scope; preserve original pilot claims. |
| `research/post_v201/next_integration/effective_status.v1.json` | Do not rewrite historical dispositions; add successor effective_status.v2.json under unified_integration. |
| `apps/permansson/application-successor/pyproject.toml` | Preserve active historical package metadata in this staging PR. Prepare separately versioned candidate package metadata/build recipe with distinct artifact identity; changes to active version require reviewed release transition. Resolve existing hard-coded metadata tests before selecting actual version. |
| `apps/permansson/application-successor/src/permansson_app/data/capabilities.json` | Preserve exact 26+2 registry; add new versioned candidate registry and explicit new entry point only. |
| `apps/permansson/application-successor/src/permansson_app/data/claim_registry.json` | Preserve old claim semantics and proof/nonclaim status; no promotion via candidate. |
| `verification/application_successor/release_gate.py` | Preserve exact legacy full-scope validator and claims; separate proposed v2 policy and executable candidate gate. |
| `verification/research/next_integration_qualification.py` | Keep historical exact-module scope; run against original anchor, create v2 verifier for enlarged tree. |
| `verification/research/successor_release_candidate.py` | Keep historical protected-tree guard, execute at original PR155 source; new full candidate verifier. |
| `.github/workflows/` | No active changes; candidate workflow recipe in docs/operations/unified_workflow_candidate; existing required discovery used for pure tests. |
| `paper2/v2.0.1/` | Preserve reviewed edition and its indices byte-for-byte; new edition candidate in separate namespace. |
| `PermanssonLean/; PermanssonLean.lean; lean-toolchain; lake-manifest.json; application/; release/; archival/; paper/` | Preserve protected source and prior artifacts. Do not edit or repin to make a new candidate pass. |

Implementation dependencies do not mean every external provider must qualify for independently supported native work. A foreign-provider lane may end in an explicit disabled status, but that is not a pass of its qualification gate. Freeze which optional proofs are actually included before the final manuscript and qualification scope. Adding a proof later requires updating the exact source-to-statement crosswalk and rerunning affected qualification.

### Original master-plan obligation index

| Original ID | Effective forward disposition | Candidate packages |
|---|---|---|
| P0 | REFRESH_AND_REPLAY | I00, I01 |
| AE-00 | PRESERVE_MERGED_TECHNICAL_SCOPE | I00 |
| AE-01 | CANDIDATE_EXTEND_AND_QUALIFY | I12, I17 |
| AE-02 | SURVIVAL_SCOPE_MERGED_GENERIC_PROPERTY_RESIDUAL | I12 |
| AE-03 | OPTIONAL_SEPARATE_OWNER_SCOPING_NOT_REQUIRED | Separate owner-scoped project |
| M-01 | PRESERVE_MERGED_TECHNICAL_SCOPE_REVIEW_SEPARATE | I00, I24, I25 |
| M-02 | PRESERVE_MERGED_TECHNICAL_SCOPE_REVIEW_SEPARATE | I00, I24, I25 |
| M-03 | PRESERVE_MERGED_TECHNICAL_SCOPE_REVIEW_SEPARATE | I00, I24, I25 |
| M-04 | PRESERVE_MERGED_TECHNICAL_SCOPE_REVIEW_SEPARATE | I00, I24, I25 |
| M-05 | PRESERVE_MERGED_TECHNICAL_SCOPE_REVIEW_SEPARATE | I00, I24, I25 |
| M-06 | PRESERVE_MERGED_TECHNICAL_SCOPE_REVIEW_SEPARATE | I00, I24, I25 |
| M-07 | PRESERVE_MERGED_TECHNICAL_SCOPE_REVIEW_SEPARATE | I00, I24, I25 |
| M-08 | PRESERVE_MERGED_TECHNICAL_SCOPE_REVIEW_SEPARATE | I00, I24, I25 |
| PD-01 | MERGED_FINITE_MATH_LITERAL_RECEIPT_RESIDUAL | I09, I14 |
| PD-02 | MERGED_FINITE_REFINEMENT_INTEGRATION_RESIDUAL | I14 |
| NT-01 | MERGED_SCOPED_RICHNESS_EVIDENCE_INTEGRATION | I14, I18 |
| NT-02 | SCOPED_CROSSWALK_UPDATE | I10, I14, I25 |
| CT-00 | PRESERVE_SOURCE_PREMISES | I00 |
| CT-01 | MERGED_FINITE_COMMON_CLOCK_REPLAY | I00, I13 |
| CT-02 | MERGED_ACTUAL_KILLED_LAW_RECEIPT_DOMAIN_RESIDUAL | I13 |
| CT-03 | MERGED_COMMON_CLOCK_ERROR_APPLIED_RECEIPT_RESIDUAL | I13 |
| CT-04 | MERGED_CALENDAR_OCCUPATION_EVIDENCE_INTEGRATION | I00, I18 |
| CT-05 | MERGED_INTERVAL_PORTS_EXP_AND_COMPOSITION_RESIDUAL | I07, I13 |
| CT-06 | OPTIONAL_RESEARCH_GATED | I28 |
| PO-01 | MERGED_CHRONOLOGY_FINITE_PORT_RESIDUAL | I09, I15 |
| PO-02 | MERGED_PARAMETRIC_DISINTEGRATION_SCOPE_BINDING | I15, I18 |
| PO-03 | MERGED_HIDDEN_LAW_RECEIVING_MONITOR_RESIDUAL | I15 |
| PO-04 | MERGED_COMMON_FINITE_MENU_ADVANCED_OPTIONAL | I15, I29 |
| A-01 | NATIVE_GRAPH_UNIFIED_R1_R7_INTEGRATION | I11, I12, I13, I20 |
| A-02 | SCOPED_RECEIVER_GENERAL_AUTHENTICATION_RESIDUAL | I03, I04 |
| A-03 | FIXED_X1_CANDIDATE_INSTALLED_REPLAY_RESIDUAL | I17 |
| A-04 | AE_CANDIDATE_PACKAGING_AND_PROOF_RESIDUAL | I12, I17 |
| A-05 | DIRAC_AND_LOOKUP_TYPED_EVIDENCE_RESIDUAL | I18 |
| A-06 | READ_ONLY_LINEAGE_ONLY | I19 |
| A-07 | SCOPED_ED25519_PROVIDER_NEUTRAL_AUTHORITY_RESIDUAL | I03, I04 |
| A-08 | ACTUAL_INSTALLED_PLATFORM_AND_TREE_ENFORCEMENT_RESIDUAL | I05, I21 |
| A-09 | STAGED_POLICY_V2_NO_ACTIVATION | I20, I21, I23, I27 |
| A-10 | ENGINEERING_DOSSIER_EXTERNAL_REVIEW_BLOCKER | I24 |
| A-11 | NEXT_EDITION_AND_REPRODUCTION_CANDIDATE | I25, I26, I27 |
| EI-01 | FINITE_MODEL_SET_LITERAL_OBSERVATION_AND_LINEAGE | I10, I16, I19 |
| EI-02 | FINITE_FIBER_AND_RECEIVING_PROOF_OPTIONAL_OUTER_SET | I16, I30 |
| EI-03 | CONDITIONAL_COVERAGE_LITERAL_SCOPE_AND_PROSPECTIVE_BOUNDARY | I16, I19, I30 |
| NOV | THEOREM_LEVEL_REVIEW_PREPARATION | I25, I26 |

## 6. Parent XCOMP work order and qualification coverage

Every original clause is retained verbatim in the JSON companion and must be individually reconciled at I00, not merely counted as closed by a new provider. The new work packages select residuals and qualification dependencies.

| Parent work order | Work packages | Original acceptance clauses | Original negative controls |
|---|---|---:|---:|
| XCOMP-01 | I00, I01 | 3 | 5 |
| XCOMP-13 | I00, I01 | 3 | 4 |
| XCOMP-02 | I02 | 4 | 14 |
| XCOMP-12 | I02, I03 | 4 | 8 |
| XCOMP-04 | I02, I03, I04 | 4 | 9 |
| XCOMP-05 | I04 | 4 | 8 |
| XCOMP-03 | I06, I07 | 5 | 12 |
| XCOMP-06 | I05, I06, I07, I13, I21 | 7 | 12 |
| XCOMP-09 | I08 | 6 | 10 |
| XCOMP-10 | I09, I14, I15 | 4 | 11 |
| XCOMP-11 | I10, I16 | 4 | 9 |
| XCOMP-07 | I04, I05, I22, I27 | 5 | 10 |
| XCOMP-08 | I20, I21, I22, I23, I27 | 5 | 9 |

| Tuple | Target | Implementation packages | Boundary |
|---|---|---|---|
| XC-T01 | Historical OPICA Permansson provider retention | I01, I04, I22 | No repin, new provider admission or host theorem authority. |
| XC-T02 | Exact wire and labeled object exchange | I02, I22 | Data correspondence only; no native proof or release claim. |
| XC-T03 | Finite count law / probability correspondence | I08, I22 | Requires native proof replay XCOMP-05 for theorem claims and rights clearance for source use; raw zero mass stays distinct. |
| XC-T04 | Finite observation, chronology and event binding | I09, I22 | No blanket standard-Borel or general hidden-event theorem. |
| XC-T05 | Structural identifiability and uncertainty evidence | I10, I16, I22 | No statistical coverage or identification without actual additional premises. |
| XC-T06 | Original-coordinate exact LP certificates | I06, I22 | Node proposal/Rust replay/native Lean modes distinct; XCOMP-05 for theorem promotion; unbounded mode not in old Permansson receipts. |
| XC-T07 | Bounded native arithmetic v1 and v2 (separate tuples) | I06, I22 | One entry per generation/profile; common supported domain only; independent checker retained. |
| XC-T08 | Native conditional proof receipt interoperability | I03, I06, I22 | Only selected native rule grammar. Local Lean entailment requires XCOMP-05 and receiving proof. |
| XC-T09 | Validated scalar exponential enclosure | I07, I22 | Scalar enclosure only, not CT process law. Lean correspondence requires XCOMP-05. |
| XC-T10 | Continuous-time interval property composition | I13, I22 | Requires native CT-01/02 actual law, CT-03 as applicable, full CT-05 and relevant R7 interval gates; never inferred from scalar exp alone. |

All tuple stages S0–S6 preserved. Candidate S0–S3, authorized integration and actual merged replay, and independent S4/S6 approval must not be conflated. The final matrix includes concrete dependency identities, exact test methods, proof modes, installed artifacts and unsupported exclusions frozen before execution. Historical reference receipt is not a new selected replay.

## 7. N00–N17 predecessor crosswalk

| Previous work package | Successor audit/integration |
|---|---|
| N00 | I00, I01 |
| N01 | I12, I17 |
| N02 | I09, I14 |
| N03 | I14 |
| N04 | I14, I25 |
| N05 | I00, I13 |
| N06 | I00, I13 |
| N07 | I13 |
| N08 | I13 |
| N09 | I00, I18 |
| N10 | I07, I13 |
| N11 | I09, I15 |
| N12 | I15 |
| N13 | I15, I29 |
| N14 | I16, I30 |
| N15 | I16 |
| N16 | I11, I17, I18, I19, I20, I21 |
| N17 | I00, I22, I24, I25, I26, I27 |

## 8. Proposed integration wiring and qualification commands

Freeze an exact read-only Git anchor before implementation. Create new worktrees for the historical PR154 and PR155 runners; never alter their pinned assumptions. Use the actual pinned toolchain and local approved build dependencies. At the final integrated candidate create exact scopes with independent expected proof types, mandatory test identities and output directories outside source. Example command shape (new runner interfaces are proposed, not executed):

```bash
# At historical PR154 clean worktree, actual pinned Lean environment:
python verification/research/next_integration_qualification.py \
  --head "$(git rev-parse HEAD)" --tree "$(git rev-parse HEAD^{tree})" \
  --output /absolute/new/pr154-focused.json
# At historical PR155 worktree, both supported interpreters and locked builder:
python verification/research/successor_release_candidate.py \
  --head "$(git rev-parse HEAD)" --tree "$(git rev-parse HEAD^{tree})" \
  --python /absolute/python3.12 --python /absolute/python3.13 \
  --output /absolute/new/pr155-selected-qualification
# At new candidate:
lake build PermanssonLean
lake build PermanssonResearch
python -m unittest discover -s verification/research -p 'test_*.py' -v
# Use existing exact repository sync, application contract, preservation and archive gates.
# New versioned runner must bind exact actual scope, discovered IDs and evidence.
```

The original CI remains intact. Do not make a required-check success depend on an unavailable optional provider, but never label that provider qualified. Stage candidate workflow config outside active workflows; actual hosted full-profile evidence needs an approved trigger or a genuine authorized runner. A green test suite cannot replace full artifact/receiver replay. No unapproved active workflow, release, tag, trust root or production registry changes.

## 9. Final merge-readiness checklist

- Exact Git source, tree, parents, worktree cleanliness, source closure and toolchain identities, with old source/published artifacts preserved.
- Every new or affected theorem compiled; audit complete elaborated declarations, universes and axiom sets; new research root imports all new Lean modules. No custom axiom or proof placeholder.
- All frozen planned controls mapped to actual discovered test methods. Run positive and negative tests with exact method counts, no skips/xfail/fake proof rejection; keep full inherited suite and both default/research builds.
- Independently verify original inputs, source semantic bindings, actual selected graph law/properties, interval bounds, used premises, error budgets and release mode; unsupported results never promoted.
- Full selected installed wheel and exact normalized-sdist-derived wheel qualification on actual supported environments, pinned dependency installation and resource isolation; source-bound receiving proof replays and actual native provider checks.
- Complete 10-slice compatibility matrix, explicit exclusions and reverse-dependency controls, historical provider retention. No forced all-portfolio prerequisites for unrelated native work.
- Full next-edition manuscript/guide and reproducibility candidate reflect only actually qualified results, with external publication/review remaining separate.
- All six existing premerge checks on exact genuine synthetic source; merge authorized only at verified head. Actual merged-main replay after merge, not a synthetic event relabeled as main.
- Independent review and publication decisions remain distinct. Preserve the 15 pending +30 partial +11 review-pending historical dispositions unless genuine authorized decisions arrive.

## 10. Explicit boundaries and blockers

- Actual postmerge PR155 CI and clean pinned environment
- Full PR155 historical standalone execution before extending scope
- Provider source/package rights and actual native pinned environments; FFBBP no assumed redistribution or strict-policy relaxation
- Enforceable aggregate descendant budget and actual supported platform qualification
- Independent review and owner decisions for security/registry/release activation, 45+11 case acceptance and scholarly publication
- Optional new research proofs under exact hypotheses; no full PDMP/SDE, unrestricted solver or causal identification implied

The mandatory plan covers all implementable engineering, verification, selected mathematics and documentary work. It does not assert unrestricted equilibrium search (AE-03), arbitrary PDMP/ODE/SDE solving, general decentralized control, unrestricted nonfinite or continuous model identification, deployment of a new live provider service, or new operational conflict recommendations. A separate Rust rewrite and final SYNEQIS integration are downstream; this PR freezes interoperable reference contracts and tests they can inherit. No new paper version or production release is authorized by this planning document.

## 11. Planning validation and limitations

Validated JSON dependencies, unique path entries and planned control IDs, mandatory/optional separation, complete mapping of 13 XCOMP work orders, 10 qualification slices and 18 predecessor N work packages. Retained all original clause text in machine register. Proposed paths are not actual newly created repository files; exact declaration census, full source comparison of every provider, actual literature review, code implementation, full standalone qualification and new compiler runs have not been performed by this planning audit. Live FFBBP main refreshed without asserting new admission or redistributable rights. The user asked for a plan; no new GitHub branch or PR was opened.

| Metric | Count |
|---|---:|
| package count | 31 |
| mandatory package count | 28 |
| optional package count | 3 |
| proposed path entries | 159 |
| new obligation entries | 61 |
| new planned controls | 186 |
| retained xcomp acceptance count | 58 |
| retained xcomp negative count | 121 |
| retained n acceptance count | 71 |
| retained n discriminator count | 121 |
| master original work order ids mapped | 43 |
| existing file or tree dispositions | 16 |
