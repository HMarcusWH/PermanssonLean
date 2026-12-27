# Successor application — roadmap and execution status

Developed on branch `feature/application-successor-full` (pull requests #115 and
#117, both merged). Version 0.2.0 was released on 2026-11-01 as
`permansson-app-v0.2.0`; [`RELEASE_ACCEPTANCE_0_2_0.md`](RELEASE_ACCEPTANCE_0_2_0.md) is
the release record. The original-plan tables and decisions below retain that
development history. The December continuation maps later bounded interfaces
separately, without enlarging the published release.

It is not an acceptance record. The distinct gates in
[`ACCEPTANCE_STATUS.md`](ACCEPTANCE_STATUS.md) describe the November release, and nothing
here asserts independent certification or empirical identification.
**A completed engineering step is not application acceptance.**

## Native 0.4.1 receipt validation

The [0.4.1 patch](../README.md#recheck-a-saved-result) preserves the
[44 research operations](RESEARCH_040.md) introduced in 0.4.0 and adds
stricter checks for saved numeric results. The [release procedure](RELEASE_ACCEPTANCE.md)
qualifies the same four installation routes.

## Native 0.3.0 release integration

Version 0.3.0 introduced the native interface. Its [native release procedure](RELEASE_ACCEPTANCE.md)
qualifies the existing 20-profile V2 interface and compatible 26-profile
numeric interface on both supported Python versions, from both distribution
routes. It adds the `permansson-native` console alias, a final-version policy,
raw installed evidence checks and a versioned manual-workflow transition.
The ordinary release does not require the full portfolio certificate, external
provider admission or completion of unrelated historical reviews. A release
exists when its authenticated publication manifest and tag exist.

The dated continuation and original-plan dispositions below remain history.
The old development overlay is not used to package final 0.3.0 software.

## December continuation after merged PR #162

Use the [V2 guide](UNIFIED_INTEGRATION_V2.md) for the current 20-profile,
47-case candidate and the
[operator handoff](https://github.com/HMarcusWH/PermanssonLean/blob/main/docs/operations/UNIFIED_INTEGRATION_HANDOFF.md)
for source and installed qualification. The following additions supersede
earlier absence descriptions only within their stated scopes:

| Earlier work item | Later source interface | Remaining distinction |
| --- | --- | --- |
| S01/P2 cross-profile contracts | V2 `typed_exchange` data correspondence and `composition_graph` for the registered R6/R7 actual-law graph | This is a fixed registered composition, not arbitrary composition of all profiles or a universal legacy importer. |
| S02/P3 proof evidence | Source/receiving evidence and the selected first-moment [signed execution consumer](../src/permansson_app/proof/evidence_consumer.py) | A consumed signed execution is bound to its receiver-selected subject. Ordinary numeric/example receipts remain `NOT_EXECUTED`; independent review and release are separate. |
| S04/P5 FIX-01 | V2 `benchmark`: fixed X1 and four approximate-equilibrium operations | Bounded candidate calculations do not add a profile to the published 0.2.0 registry. |
| S11/P5 ADV-01 | V2 `nonfinite_evidence` catalogue lookup and `nonfinite_dirac` receiving source for a constructed real first-moment instance | No general nonfinite numerical solver or universal model-identification claim is made. |
| S12/P6 domain and federation | [Six source-specific archive inventories](DOMAIN_IMPORTS.md), V2 `source_lineage`, typed exchange and explicit sampling/identification-assurance interfaces | Evidence roles and conditional coverage retain their assumptions; they do not identify external causal `α/P/U`. |
| External native execution | [Registered pipeline qualification](NATIVE_PIPELINE_CANDIDATE.md) and reviewed candidate-backend route | Exact host/runtime observations and independent review remain required; production admission is unchanged. |
| P7 installed delivery | Development overlay `0.3.0.dev20261209+g<full-source-head>` and separate installed qualification | Neither the overlay nor the 47-case runner authorizes a new public release. |

The earlier generalized module remains documented under its
[own request format](GENERALIZED_DYNAMICS_CANDIDATE.md). Actual run results
must be read at their recorded commit, tree, artifact and environment.

## Evidence tiers kept separate

| Tier | Meaning | How it is produced here |
| --- | --- | --- |
| Numeric | exact rational computation plus an independent checker that does not import the producer | `permansson_app` CLIs; profile-specific receipts and checker records, with scientific reports retaining `kernel_checked_proof=NOT_EXECUTED` ([record shapes](EVIDENCE_AND_RECEIPTS.md)) |
| Source binding | a Lean source candidate re-derived byte-for-byte from the original request and receipt bytes | `proof/*_emit.py` and `proof/control_source_check.py` |
| Instance replay | the pinned Lean v4.34.0 compiler elaborates the candidate; `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`; live-test semantic mutations fail at the family's targeted proof obligation | `verification/research/test_application_*_live_lean.py`, `scripts/end_to_end.py --lean` (positive compilation and axiom audit) |
| Exact-head CI | GitHub workflows on one commit; results never transfer to a later commit | pull requests #115 and #117 |
| Release | the owner-dispatched release workflow and its gate, under the owner-engineering policy | 0.2.0, see [`RELEASE_ACCEPTANCE_0_2_0.md`](RELEASE_ACCEPTANCE_0_2_0.md) |
| Independent acceptance, empirical identification | outside this work | independent review only |

<a id="built-so-far"></a>

## Built for the original numeric release

- **Numeric profiles.** 26 additive exact profiles are registered in
  `data/capabilities.json`, next to the two closed native providers (C10,
  C11).
- **Lean bridges.** The original 24 source-bound bridge modules sit under
  `PermanssonResearch/ApplicationBridge/`. Each has an emitter, a byte
  recheck family and a pinned-Lean live replay with semantic mutations; see
  [`CAPABILITY_SCOPES.md`](CAPABILITY_SCOPES.md). `permansson-app lean-emit`
  and `lean-recheck` reach every family through one command.
- **Inventory.** `IMPLEMENTATION_MANIFEST.json` (v2) separates fixed
  historical facts from a current inventory recomputed by
  `scripts/inventory.py`. Every untracked planned path carries a disposition.
- **Walkthrough.** `scripts/end_to_end.py` checks the numeric/native fixture collection end
  to end and fails closed on any unexpected checker or CLI status.

Local and CI evidence remains tied to the commit and run that produced it.
The original counts above are not a census of all later candidate modules.

## Status against the original plans

These retained planning dispositions describe the original scope. The
December continuation above identifies later implementations and does not
rewrite their historical release or acceptance status.

### Build plan batches (v2 build plan, S00–S14)

| Batch | Title | Status on this branch |
| --- | --- | --- |
| S00 | Numeric integration prototype | implemented (native C10/C11, strict envelopes, independent checks) |
| S01 | Full contract, semantics, identity and legacy import | **partial**: legacy reader, semantic digests and per-profile strict schemas exist; each exact profile runs under a shared whole-run budget; the cross-profile versioned contract layer does not exist |
| S02 | Evidence bridge, claims and genuine native replay | **partial**: evidence, claims and detached bundles exist; no authenticated proof-evidence consumer |
| S03, S03L | Finite strategic-world realization; exact LP substrate | implemented, with `FiniteWorldInput` and `LinearProgramReceipt` bridges |
| S04 | Exact finite analysis and frozen-menu control | implemented except FIX-01 (benchmarks/X1), which is deferred |
| S05–S10 | Exit/grammar/quantitative; feedback and residence; constrained, robust and adaptive control; belief and safety; metric, quotient and nonlinear; multi-agent | implemented for bounded finite scopes, each with a bridge |
| S11 | Expert nonfinite and specialized profiles | ADV-02 implemented (rational algebra); ADV-01 deferred |
| S12 | Domain imports and local federation | **envelope-only, read-only**; source-grade importers deferred |
| S13 | Application acceptance and current release documentation | documentation done; numeric release 0.2.0 made under the owner-engineering policy; independent acceptance **not** done |
| S14 | Optional dedicated CI profile transition | **not performed** (review-gated) |

### Deployment phases (implementation and deployment instructions, P0–P7)

| Phase | Status on this branch |
| --- | --- |
| P0 Source reconciliation | done (manifest v2 with dispositions) |
| P1 Numerical foundation | done |
| P2 Full contracts | **partial** (as S01) |
| P3 Evidence and proof integration | **partial**: source-bound candidates and live replays done; no authenticated evidence consumer, so outputs keep `NOT_EXECUTED` |
| P4 Finite model and LP correspondence | done for bounded instances |
| P5 Full mathematical engines | done for bounded finite scopes; FIX-01 and ADV-01 deferred |
| P6 Domain integration | **envelope-only** |
| P7 Packaging and release preparation | **done**: 0.2.0 released on 2026-11-01 as `permansson-app-v0.2.0` for the selected scope (26 profiles, Linux CPython 3.12/3.13). It has locked reproducible builds, the whole-run budget, installed-distribution qualification on both platforms and the authenticated release gate ([`RELEASE_ACCEPTANCE.md`](RELEASE_ACCEPTANCE.md)). The release workflow came with pull request #118. |

### Final engineering round (R0–R6)

These steps were a short sprint inside the phases above. That sprint did not
complete P2, P3, P6 or P7. P7 was subsequently completed for the selected
0.2.0 numeric release by the separate release procedure recorded above.

| Step | Work item | Content | Status |
| --- | --- | --- | --- |
| R0 | REL-02 | this roadmap; first inventory reconciliation | done |
| R1 | APP-05 | one `lean-emit` / `lean-recheck` CLI over every emitter family | done |
| R2 | OPT-06 | private-control stage saddle profile and `PrivateStageReceipt` | done |
| R3 | OPT-09 | adaptive admitted-block control and `AdaptiveBlockReceipt` | done |
| R4 | OPT-05 | risk-cap Farkas infeasibility and `FlowInfeasibilityReceipt` | done |
| R5 | ANA-01 | CQ-1 certificate transport and `CQ1TransportReceipt` | done |
| R6 | REL-02 | documentation set, end-to-end walkthrough, staleness-audit repairs | done |

## Staleness audit (2026-10-31): resolution and recorded decisions

An external read-only audit of `a3df725` raised 33 work orders.

**Repaired on this branch:**

- **E2E-01–03.** The walkthrough now fails closed on checker and CLI status.
  It uses the Research harness's axiom parser and process-group runner. That
  runner kills the whole process group on POSIX; its Windows fallback,
  `taskkill /T`, is unit-tested here but not qualified on Windows. Installed
  runs no longer inherit `PYTHONPATH`, and the import location is checked.
- **INV-01–06.** The manifest is now v2, with the historical/current split,
  the spread-string repair, fixture rows, dispositions, a detached head
  receipt and invariant tests. No tracked row or record can claim a CI
  result, with or without a run identity.
- **DOC-03–09.** The stale Lean statements in the numeric guides are
  corrected, and this crosswalk was added.
- **PKG-01–02.** The package metadata is corrected and the build backend
  pinned to the lock. `scripts/build_distributions.py` builds a
  byte-reproducible wheel and sdist from a clean commit with the locked tools
  only.
- **QA-01.** Regressions cover stale phrases, bridge and profile
  documentation, and both release scopes: the default C10/C11 policy, against
  which every additive profile is blocked as undeclared, and the successor
  policy, whose method lists must equal the real tests.
- **CI-04.** The evidence guide lists every explicit gate state a report
  carries (`NOT_ASSESSED`, `NOT_IDENTIFIED`, `NOT_EXECUTED`, nine `null`
  dimensions), and a test keeps it in step with the code.

**Decisions recorded here instead of code:**

| Order | Decision |
| --- | --- |
| CON-02 | A first release is **numeric-only**. Scientific reports keep `kernel_checked_proof=NOT_EXECUTED`; candidate metadata and native wrapper results keep `lean_status=NOT_EXECUTED`. Promotion requires a separate, independently reviewed proof-evidence consumer that authenticates compiler runs for a selected subset. |
| CON-03 | The default `data/acceptance_policy.json` still selects only C10/C11. The owner selected a separate scope, `acceptance_policy.successor_numeric.v1.json`, for the 26 exact profiles. It is numeric only, on Linux CPython 3.12 and 3.13, with each capability's real test-method IDs, budget tests, walkthrough row, installed qualification, source identity and wheel/sdist. An assessment against it is at most `EVIDENCE_COMPLETE_REVIEW_REQUIRED`. |
| Release authority | **Owner-engineering policy** (owner decision, 2026-11-01). The policy (format v3) names `OWNER_ENGINEERING_POLICY`: the owner approves and activates a release by dispatching the release workflow; no independent security review is claimed, and the policy cannot be parsed if it claims one. |
| Version | **0.2.0** (owner decision, 2026-11-01). Choosing the version authorizes nothing. |
| Release audit 2026-11-01 | HARD-01 (forged budget-child environment) repaired: the public command always runs the budgeted parent, and the child applies its limits itself. HARD-02 (exact 26-profile, two-platform target) and HARD-03 (authenticated evidence origin) are enforced by the release gate. HARD-04: metadata and documentation describe the released scope. |
| PKG-04 | **Implemented.** Every exact profile command runs under one whole-run budget: wall clock, CPU, address space, output and stream limits in a limited child, with outputs published only after success (`permansson_app.budget`, `tests/test_resources_budget.py`, `tests/test_engine_resource_limits.py`). This is in addition to the per-profile structural bounds. |
| Platform | **Linux first.** The first release supports Linux with Python 3.12 and 3.13; other platforms are refused with `PLATFORM_UNQUALIFIED`. A Windows bounded-process controller with equivalent guarantees would be a separate, later decision. |
| CON-06 | FIX-01 (benchmarks/X1) and ADV-01 (nonfinite expert evidence) are deferred (`DEFERRED_SCOPE`); nothing nonfinite is computed or claimed. |
| CON-01, CON-04, CON-05 | The cross-profile contract layer, source-grade domain importers and real federation providers are deferred. Federation stays read-only with no remote execution. |
| CI-04 | Every numeric `scientific_report.json` keeps `scientific_claims_verified=false`, `empirical_identification=NOT_IDENTIFIED` and nine unassessed certificate dimensions. Raw receipts and native wrapper results have their own [record shapes](EVIDENCE_AND_RECEIPTS.md). |

**Not actionable in this work (owner or independent review):**

- **CI-01.** Exact-head Research Lean completion, read per commit on the
  pull request.
- **CI-02.** *Resolved separately, by owner decision.* The required
  `archive-reproducibility` job failed with `E_TOOLING_CLOSURE` because two
  files under `verification/integrity/` changed after the tooling snapshot
  T `71cc34fa` was taken; this branch added none. The staged T2 candidate
  could not be activated (it requires PR #113's final head to be fully green
  and an approval from a roster that is `UNCONFIGURED`). The owner chose a
  narrow repair for the existing 25 workflows, pull request #116: T's own
  verifier replays the historical bundle in a clean T checkout, and the
  current source is bound to the approved closure delta. It is approved by
  an owner-engineering policy, which is not an independent security review
  (`docs/operations/ARCHIVE_SUCCESSOR_CONTRACT_V1.md` at the repository
  root).
  It relaxes nothing in `verification/archive/` and rewrites no historical
  approval. The 30-workflow T2 migration stays review-gated.
- **CI-03.** Independent mathematics review and research CERT. Independent
  security review is not part of the numeric release: its release authority
  is an owner-engineering policy, named as such.
- **PKG-03.** *Done for 0.2.0.* The authenticated Linux × CPython
  3.12/3.13 distribution matrix ran in the release workflow, added by pull
  request #118. Windows is out of scope.

## Out of scope

* Activating or relaxing a GitHub Actions workflow or guard, other than by
  a separate owner-approved pull request: the archive repair (#116) and the
  release workflow (#118) were made that way.
* Running or claiming independent research CERT for the original 45 or the
  later 11 claims.
* Empirical identification, publication of results, merging to `main`, or
  activating a release other than by the owner's dispatch of the release
  workflow.
* Editing the protected theory core, the legacy `application/` root, the
  pinned toolchain or Lake configuration, or the existing C10/C11 providers.

## Inventory reconciliation

`IMPLEMENTATION_MANIFEST.json` gives every untracked planned path a
`disposition_current` with a reason (vocabulary in its `dispositions`
section):

- excluded generated build products;
- supersessions to implemented paths, with the targets checked;
- deferred alternate layouts naming related implemented files, without
  claiming full equivalence. These include the planned release-qualification
  files: release 0.2.0 was qualified without them, by the installed-distribution
  runner and the release gate;
- deferred contract-layer, domain or scope items;
- review-gated CI and release surfaces.

From the repository root, run:

```bash
python apps/permansson/application-successor/scripts/inventory.py --check
```

This verifies these dispositions and that the current counts match the
tracked tree.
