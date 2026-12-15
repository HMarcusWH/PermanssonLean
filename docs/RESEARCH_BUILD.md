# Building the separate Permansson research library

[Documentation index](README.md) ·
[Next-generation architecture](PERMANSSON_RESEARCH_ARCHITECTURE.md) ·
[Frozen v0.1.8 formalization map](FORMALIZATION_MAP.md) ·
[Research CI](../.github/workflows/research-lean.yml)

## Research source after the unified integration

At [the #164 merge](https://github.com/HMarcusWH/PermanssonLean/commit/80a093c892fbaca2f6f4e3fbd479c52ea95af561),
[PermanssonResearch.lean](../PermanssonResearch.lean) directly imports all 862
research files. The [v2.1.0 source inventory](../paper2/v2.1.0/indices/source_crosswalk.json)
counts 928 Lean files across the two libraries, including 64 frozen-core files
and both root files. The November figure of 710 research files below belongs
to the reviewed manuscript's source. These are file counts.

The [current formalization map](CURRENT_FORMALIZATION_MAP.md) explains the
completed discrete core, later research declarations and native application
scope. The [v2.1.0 paper](../paper2/v2.1.0/README.md) and
[reference](reference/v2.1.0/README.md) are the current reading route. Their
publication does not turn a file inventory into independent mathematical
acceptance.

From the repository root with Git and elan, use [Lean 4.34.0](../lean-toolchain)
and the committed [mathlib revision](../lake-manifest.json). Allow network
access for the first toolchain, dependency and cache downloads. Keep the pins
unchanged for a reproducible build.

```bash
git rev-parse HEAD
lake env lean --version
lake exe cache get
lake build
lake build PermanssonResearch
```

To focus on a single declaration after setup, run
`lake build PermanssonResearch.Composition.FiniteMarkedPathPortV2`.
The [proof guide](PROOF_GUIDE.md#reproduce-the-checks) shows how to inspect
a type and its transitive axioms. The [checkout guide](VERIFYING_A_CHECKOUT.md)
covers Python dependencies, source identity, research regressions and CI.
For native artifact qualification use the [release checks](VERIFYING_A_CHECKOUT.md#qualify-the-native-application-release).
For the separately selected full-portfolio certificate use the [operator handoff](operations/UNIFIED_INTEGRATION_HANDOFF.md#prepare-the-replay-environment).
Prepare both roots before its source freeze, which itself compiles selected
theorems. Record the real compiler path, binary digest and any prepopulated caches.
Run heavy compiler lanes sequentially when memory is limited. The
[research index](research/README.md) separates earlier lane status from the
current providers; the [verification index](../verification/research/README.md)
identifies each replay's evidence and limits.

<a id="current-manuscript-source-and-navigation--20-november-2026"></a>

## Reviewed manuscript source and navigation — 20 November 2026

The [reviewed second-edition paper v2.0.1](../paper2/v2.0.1/README.md) uses mathematical source `c5a36cd6189e2a249d5f4bc11f31698917dc8b10`. Its [November mathematical crosswalk](paper2/MATHEMATICAL_CROSSWALK.md) routes all 31 sections and 16 appendices; [verification](paper2/VERIFICATION.md) distinguishes manuscript build, exact calculations, Lean compilation, source identity and independent acceptance.

| Inventory at the manuscript source | Count and interpretation |
|---|---|
| Frozen-core Lean files | 64; default root directly lists 63, with `PermanssonLean/Regime/SurvivalBridge.lean` explicitly not directly listed |
| Research Lean files | 710; directly listed by `PermanssonResearch.lean` |
| Other Lean files | 24; verification/other roles rather than additional default-root modules |
| Total Lean files | 798 |
| Lexical declaration/example units | 7,690 extracted source units; not a theorem or individual semantic-certification count |
| Python files in the broader inventory | 793; algorithms, independent checks, fixtures and supporting tools have distinct roles |

These are source inventory facts, not a newly executed compiler run. The preserved [guide manifest](reference/MODULE_MANIFEST_v1.1.1.json) records c5a's 2,332 tracked paths; the later PR #127 documentation snapshot `f0dee1c11a20f96c9a11b380e942b9252e6ebe44` has 2,338. The original toolchain/dependency pins remain unchanged.

From the repository root, `lake build` selects the default frozen core and `lake build PermanssonResearch` selects the separate research root. Use the declared source commit and record actual execution results. The [current residual-status page](paper2/RESIDUAL_STATUS.md) reconciles selected source contracts with the stronger or separately evidenced requirements retained in Appendix P.

The sections below remain dated historical checkpoints. Their module/test counts, conditional/open descriptions and PR labels belong to their named commits; they do not overwrite the current manuscript's source map or promote historical acceptance states.

## Verified integrated checkpoint — 19 October 2026

**Main:** [`3931e4dccafb47b3cdf70177c0cf337102c90731`](https://github.com/HMarcusWH/PermanssonLean/commit/3931e4dccafb47b3cdf70177c0cf337102c90731),
PR [#102](https://github.com/HMarcusWH/PermanssonLean/pull/102) merged. This is an
**exact-source historical checkpoint**, not a live dashboard or a new research release.
At this source, the original 64-module core remains frozen; all **646** research
`.lean` files are directly imported by `PermanssonResearch.lean`.

The six configured post-merge `main` workflows all passed for this exact source:
[Original Lean](https://github.com/HMarcusWH/PermanssonLean/actions/runs/39330505437),
[Research Lean](https://github.com/HMarcusWH/PermanssonLean/actions/runs/39330505589),
[Application contract](https://github.com/HMarcusWH/PermanssonLean/actions/runs/39330505114),
[Executable verification](https://github.com/HMarcusWH/PermanssonLean/actions/runs/39330505207),
[Research integrity](https://github.com/HMarcusWH/PermanssonLean/actions/runs/39330505373),
and [Integrity portability](https://github.com/HMarcusWH/PermanssonLean/actions/runs/39330505416).
The inspected Research Lean run reports **1,093 passing research test methods**,
complete root-import coverage, pinned Lean compilation and transitive-axiom
checks. Neither a test count nor a checked declaration count is a theorem count.

| Milestone | Integrated disposition and limit |
|---|---|
| [#76](https://github.com/HMarcusWH/PermanssonLean/pull/76) | Accepted **v0.2.0 companion** at earlier research source `5822cdff0fc360d9e368e10ff5f7576c3141a1b3`; **not** an automatic release of later proof closures |
| [#79](https://github.com/HMarcusWH/PermanssonLean/pull/79) | Added 233 research Lean modules addressing 42 **selected, assumption-scoped** paper closure contracts; did not establish every unrestricted atlas aspiration |
| [#80](https://github.com/HMarcusWH/PermanssonLean/pull/80), [#87](https://github.com/HMarcusWH/PermanssonLean/pull/87) | Added localized good-history/visit and original-margin reporting-error bridges and repaired additive-source proof verification |
| [#81](https://github.com/HMarcusWH/PermanssonLean/pull/81) | Added source/CI evidence reconciliation and **historical** 45-case acceptance index; no retroactive blanket acceptance of later PRs. Alternative PR #82 closed without merging. |
| [Selected merged #83–#101](https://github.com/HMarcusWH/PermanssonLean/pulls?q=is%3Apr+is%3Aclosed) | Strengthened proof adversaries, projected-law transport, solver/model boundary fixtures and C10/C11 CLIs. PR #91 was closed without merging (superseded by #92); do not treat all numbers in this range as merges. |
| [#102](https://github.com/HMarcusWH/PermanssonLean/pull/102) | First arbitrary-measurable binary coordinate/action transport slice; full update-kernel and all-initial/full-path recovery remains to be connected |

The [C10 six-state replay CLI](../apps/permansson/closure-successor/README.md)
and [C11 finite stationary replay CLI](../apps/permansson/closure-successor-c11/README.md)
are distinct from the original **draft v0.1.0 reporting Application Standard**.
The C10 `VERSION.json` still carries `DRAFT__COMPILER_CI_PENDING`; this document
reports compiler-backed source CI **without changing that version-status record**.
Neither replay tool establishes empirical identification, external causal
validity, or Exact GR/PR status for arbitrary submitted models.

**Still conditional/open:** the old X1 replete region remains leaky; the strict
multi-agent autonomy result does not settle every generalized MA2 target;
all-time and approximate transport results retain their finite, first-moment,
common-mass, information or property-factorization hypotheses. The complete
measurable two-player transport and further application adapters remain scoped
follow-up work. Negative countermodels and proof hypotheses must not be removed
from the statements they qualify.

The older status sections below preserve **dated snapshots**. Labels such as
"current", "draft", and "not merged" in their historical context describe the
named 15–17 October commit only. They do **not** supersede the integrated
19 October checkpoint or rewrite the archived CI/review evidence.

## C-Exit D (PR #69) — unconditional restart (16 October 2026)

**Main:** `6191a1acbf00867042a21c8e6c4a532af43017bc` (PR #68 merged; PRs #1–#68 merged).
**PR #69** (`claude/zen-einstein-ub8zgr`) adds
`RegimeExit/ShiftedPrefixStationarity.lean` and `RegimeExit/StoppedFutureRestart.lean`
(both directly imported by `PermanssonResearch.lean`), discharging PR #68's
`HasCanonicalShiftedPrefixLaws` / `HasCanonicalLastStateRestart` predicates and
proving the unconditional finite and countable first-exit future-law identities.
See [lane document](LANE_C_EXIT_RESTART.md) and anchors C69.1–C69.5 in the
[implementation index](V020_IMPLEMENTATION_INDEX.md). Focused workflow:
`.github/workflows/c-exit-restart-d-smoke.yml`. The original frozen core,
toolchain, manifest and v0.1.8 release are unchanged.

## Current active C-Exit draft and merged B2 (15 October 2026)

**Main:** `af9d1084664e9e51f7aba0045e98532e58c18829` after merged [PR #65](https://github.com/HMarcusWH/PermanssonLean/pull/65). All four post-merge main workflows passed: [Research Lean](https://github.com/HMarcusWH/PermanssonLean/actions/runs/38772480255), [Original Lean](https://github.com/HMarcusWH/PermanssonLean/actions/runs/38772479542), [Executable verification](https://github.com/HMarcusWH/PermanssonLean/actions/runs/38772480217), [Application contract](https://github.com/HMarcusWH/PermanssonLean/actions/runs/38772479825). B2's source-only proofs are merged, not a v0.2.0 paper or independent external peer review.

**PR #66 C-Exit exact routing** is a [draft](https://github.com/HMarcusWH/PermanssonLean/pull/66), not certified: see [source crosswalk and test contract](LANE_C_EXIT_ROUTING.md). All statements in new modules are research proof targets until the final source HEAD and synthetic merge pass the full Lean, axiom, independent exact rational, and source firewall gates. PR #67 strategic switching is not included. The original frozen core is unchanged.

## Historical A2/B2 checkpoints — preserved verbatim below

## Current branch and merge status (15 October 2026)

**Main:** `a9d914520c68741a23cda89357499f3cf3f1500a` after merged [PR #64](https://github.com/HMarcusWH/PermanssonLean/pull/64). All four post-merge main workflows passed: [Research Lean](https://github.com/HMarcusWH/PermanssonLean/actions/runs/38736758059), [Original Lean](https://github.com/HMarcusWH/PermanssonLean/actions/runs/38736758899), [Executable verification](https://github.com/HMarcusWH/PermanssonLean/actions/runs/38736758104), [Application contract](https://github.com/HMarcusWH/PermanssonLean/actions/runs/38736758072).

**B2 in draft:** [PR #65](https://github.com/HMarcusWH/PermanssonLean/pull/65), [B2 source and theorem ledger](LANE_B2_SEQUENTIAL_EFFECTS.md). Generic actual four-corner path-law effects, two-sided triangles, uniform conditional margins and original baseline-margin bridges, normed vector interaction, compatible admitted-grammar bridge and explicit Boolean adversaries are implementation targets, not certified until exact-head/synthetic-merge Lean, Python, axiom and source gates pass. This branch does not change the v0.1.8 core.

## A2 implementation — historical PR #64 checkpoint (15 October 2026)

[PR #64](https://github.com/HMarcusWH/PermanssonLean/pull/64) implements the
proposed A2 primitive-kernel TV and two-budget finite constitutive-certificate
transport in the *research* library, including a separately typed general TV-Lipschitz
metric-valued property bridge. A2 exact rational regressions now comprise 18 proposed
current-head tests (the older db1c7e78 verified checkpoint includes 16),
including off-graph zero-support and non-Lipschitz controls. A full verified checkpoint is [`fe38bd4d`](https://github.com/HMarcusWH/PermanssonLean/actions/runs/38728397965),
with 4,034 build jobs, 594/594 research regressions, 3,802 audited declarations,
319/319 direct research imports, D0-F and C10 evidence checks. A later
[`db1c7e78` focused run](https://github.com/HMarcusWH/PermanssonLean/actions/runs/38728807954)
passed 16/16 adversarial Python tests and Lean A2 smoke. Both are scoped to
their own heads. At those cited pre-merge checkpoints its source status was **DRAFT / under CI and review**; PR #64 subsequently merged and post-merge main CI passed, as recorded in the current status above. Older checkpoints were not retroactively upgraded. See
[Lane A2 ledger](LANE_A2_PRIMITIVE_TV.md) and the [v0.2.0 theorem ledger](V020_RESEARCH_PROOF_LEDGER.md); inspect the exact final PR head,
test results, and transitive axiom audit before promotion.

PR #62 (C11-A) has merged to main at `d137ac2308285f843a1ccf76fede74b4b6b65131`,
with 4/4 post-merge workflows green. Any statement below calling C11-A
“draft/open” is a historical snapshot from before that merge, not current.

## Current research status and v0.2.0 handoff (15 October 2026)

**Snapshot base:** main@57aa4eb3b58df770630f16b04940cb5933317709. These statuses are scoped to that commit and the observed PR metadata; consult GitHub for newer heads/CI. The older chronological C1–C10 commentary below is a historical work log and contains pre-merge descriptions that do **not** supersede this section.

| Lane | Merged / in progress | Status boundary |
|---|---|---|
| A — ConstitutiveQuasi/CQ-1 | PRs #36–38 merged | finite subordinate certificate, quantitative output/TV transport; not Exact GR without original gates |
| B — GrammarRobust | PR #51 merged | typed partition grammar, minimal blocks, and genuine path-law **joint-only** uniform PR witness; not a general sequential metric interaction theorem |
| C — MultipleLimit | PRs #52–61, C1–C10 merged | recurrent-class semantics, exact finite-state hitting/occupation/typed GR and rational C10 constitutive receipts |
| C11-A | [PR #62](https://github.com/HMarcusWH/PermanssonLean/pull/62) draft/open · [C11 research ledger](LANE_C11_CLASS_STATIONARY_CERTIFICATION.md) | exact rational class stationary certification under construction; final-head CI and review outstanding |
| D — ReverseSolver | PRs #39–50 merged | finite-menu and controlled-kernel/Bellman/typed nonstationary/history-dependent optimization; not general reach-and-stay/robust-control theory |
| Original v0.1.8 | immutable snapshot c018f79ea4ce46f4f679ad5bca254509778fc53c | original discrete GR/PR core and historical paper release unchanged |

The integrated future mathematical plan is now explicitly specified in [PERMANSSON_V020_MATHEMATICAL_INTEGRATION_SPEC.md](PERMANSSON_V020_MATHEMATICAL_INTEGRATION_SPEC.md), linked from the [roadmap](FUTURE_THEORY_ROADMAP.md) and [architecture](PERMANSSON_RESEARCH_ARCHITECTURE.md). The additions are **proposed** A2 (primitive TV), A3 (contractive long run), B2 (sequential joint constitution), C-Exit (sub-Markov routing), D2 (reach-and-stay/switching), E1 (approximate typed quotient), F1 (multi-agent CL/OL) and X1 (MPE-learning flagship). Do not mark those proposed upgrades PROVED based only on overlap with earlier modules.

**Current base CI evidence:** all four main-branch workflows (Original Lean, Research Lean, Executable verification and Application contract) passed at 57aa4eb3b58d. PR #62 has its own exact-head and merge gates, independent of this document-only integration. A new documentation PR is neither a mathematical proof nor a release.

**Historical status text (originally dated 14 October 2026):** The separate research library has merged
CQ-1 (PRs #36–38), D0/D1 (PRs #39–50), finite partition-grammar Lane B
(PR #51), absorbing-class Lane C1 (PR #52), finite recurrent-class
occupation laws Lane C2 (PR #53), original finite Exact GR iff
classification Lane C3 ([PR #54](https://github.com/HMarcusWH/PermanssonLean/pull/54))
and exact six-state stationary coordinates/periodic marginals Lane C4
([merged PR #55](https://github.com/HMarcusWH/PermanssonLean/pull/55)).
C4 was verified on the final PR head and synthetic merge and again on
the actual main merge commit `68bbb8025c931d0519621e4a827a50250945ddb7`;
all four post-merge workflows passed (see PR #55).

**Merged C5:** [PR #56](https://github.com/HMarcusWH/PermanssonLean/pull/56)
formally proved the sharp finite *positive-atom* observed family, exact
coverage/no-spurious iff, positive basin witnesses, exact class-weight
aggregation and the conservative C3 singleton Exact GR bridge. Its
final verified PR head was
`916520de307694ee90e31b6c5e0ddf8ae3ef34a8`, and it merged to main
as `ea821bb253cd25d038a4454ee4d833232c8d7b19`. The proof-source
gate audited **2,760 declarations** with the standard 3-axiom allowlist,
**167/167 research regressions** and **240** direct imports; all four
final-head PR and post-merge main workflows passed. The review remains
assistant-conducted and is not independent scholarly peer review.

**Merged C6:** [PR #57](https://github.com/HMarcusWH/PermanssonLean/pull/57)
established an actual typed alpha-only observed-event disruption, margin 1 and
original uniform relative PR, together with the changed sharp observed limit
family. It merged at `b6e91f9badce1a2292a0ef6f1be8d7922c167cdf`
after all four final-head CI workflows passed, as did the post-merge workflows.
This does not amount to independent scholarly peer review.

**Merged C7:**
[PR #58](https://github.com/HMarcusWH/PermanssonLean/pull/58)
proves the canonical eventual-true event iff good recurrent-class selection
a.s. and the exact original finite typed PR criterion. Its last mathematical
head `24024033f034a9cf1693e24177a183fe0c29dc9c` passed all four workflows,
including [Research Lean #38397469362](https://github.com/HMarcusWH/PermanssonLean/actions/runs/38397469362)
and **217** independent exact rational regressions, the transitive axioms audit,
251 direct imports and source firewall. C7 merged into `main` as
`784aaa2b5a74efa1a827de2fcbf6b81b30d29de4`. The merge preserved the verified C7 commit history;
post-merge CI results must be reported separately, not presumed.

**Merged C8:** [PR #59](https://github.com/HMarcusWH/PermanssonLean/pull/59)
formally proved finite positive-edge support constitution G1–G7, actual
original-PR opposing-class effect/margin and qualitative typed intervention
support invariance. Its final source HEAD
`cf43b79cf01f369ffe3cd548bafbce4f9a9a8082` passed
[Research Lean #38430883202](https://github.com/HMarcusWH/PermanssonLean/actions/runs/38430883202)
with **2,982** audited declarations, **267/267** exact regressions, **260**
research imports, D0 golden checks and source firewall. All four
exact-head workflows passed, including Original Lean, Executable and
Application contract Ubuntu+Windows. C8 merged into main at
`6c5a1c29bb05702eddc4634e51153643445be569`, and all four
post-merge workflows passed. Formal CI is not empirical identification
or external mathematical peer review.

**Merged C9:** [PR #60](https://github.com/HMarcusWH/PermanssonLean/pull/60)
completed the finite-menu original strategic constitution synthesis. Its final source
head `f474be8a66d0227459e701911441ec2549fd255e` passed all four
workflows, including [Research Lean #38469985022](https://github.com/HMarcusWH/PermanssonLean/actions/runs/38469985022):
**317/317** exact-rational regressions, **3,078** audited declarations within
`propext`, `Classical.choice`, `Quot.sound`, **266** root imports, D0-F
golden, original default build, and source firewall. Original Lean, executable
verification, and the Ubuntu/Windows application contracts also passed.
C9 merged into `main@b4989fc4fc633601197cdfa733fbce3f5c9ea2c8` on
13 October. Its finite-menu real-margin maximizer was noncomputable; it
was **not** an executable infinite-horizon rational absorption evaluator.

**C10 historical PR #61 checkpoint (written before merge; present status: merged):**

[Exact execution/release ledger](LANE_C10_EXACT_CONSTITUTIVE_EXECUTION.md) ·
[Release-evidence reproduction](C10_RELEASE_EVIDENCE.md) ·
[Audited v1.1 acceptance contract](PR61_C10_Exact_Constitutive_Execution_Spec_v1.1_AUDITED.md).

C10 supplies executable exact finite-rational bottom-SCC and
Cramer/Dirichlet absorption calculations, actual infinite-path
eventual-observation probabilities, checked numerical receipts,
and correspondence with the original typed constitutive-margin
semantics.

The current `Permansson.C10.rational-margin.v2` format reports
all-state `effects` and the separate `comparison_effects`
projection onto the complete frozen original B₁. The margin
minimizes only over B₁; optimization covers only the declared
finite intervention menu. Historical v1 rational-margin receipts
remain separately verifiable but are rejected by the strict v2
release-evidence gate.

The `Permansson.C10.release-evidence.v2` bundle binds the frozen
specification, Git source and synthetic merge, exact rational
receipt, original six-state Lean witness, and separate rational
initial-law evaluation. The latter retains its own
`Permansson.C10.initial-law.v1` and
`Permansson.C10.mixed-law.v1` schemas. The mixed-law query
does not replace the original pointwise B₁ optimizer.

The original uniform-relative PR correspondence requires an
accepted receipt, exact descriptor and B₁ transport, and a
genuine original Exact GR theorem. The C9 positive-margin/support
equivalence additionally requires literal `almostSureWeak`
convergence mode. A numerical result or JSON status cannot
supply a missing theorem premise.

**Historical verified checkpoint (14 October 2026):**
PR source `30edfd40c05c03be6851e6cf3591506d7a844d07`,
synthetic merge `3831b7f65038834558be4dce3e5a97009559a6a7`.

All four exact-head workflows passed. Research Lean
[#38632157542](https://github.com/HMarcusWH/PermanssonLean/actions/runs/38632157542)
reported 552/552 tests, 3,582 transitive declarations audited
under `propext`, `Classical.choice`, `Quot.sound`, 309/309
research imports, successful original and mixed-law proof replay,
D0-F golden verification, original default build, and source
firewall. Original Lean, executable verification and Ubuntu/Windows
application contracts also passed.

The source-bound C10 artifact was `11926991633`, archive SHA-256
`e776a024facc39086624a39257e406e6d0d5a4372d14c922cacb358e8fcc2d0e`.
These are historical checkpoint identifiers, not claims about
any later source head.

**Review boundary:** All eleven earlier Codex threads were
answered and resolved. They have not been independently re-reviewed
on the final head. The latest final-head Codex review request
received a usage-limit response. Code-review completion, CI
verification, and independent scholarly peer review are distinct.

**Release rule:** Any subsequent source or documentation commit
requires fresh exact-head and synthetic-merge CI. Current run
identifiers and artifacts belong in the live PR release record.
At the historical checkpoint described above, PR #61 had not yet merged and its final-head Codex review was outstanding. PR #61 subsequently **merged into main**; do not reinterpret the historical pre-merge wording as current status or as a claim that independent scholarly review occurred.

The frozen v0.1.8 theory, original Lean core, toolchain,
dependency manifest, application contract and C1–C9 proofs
remain unchanged. No arbitrary empirical-model certification,
external causal identification or formally verified Python/JSON
parser is claimed.

See the [C4 verified ledger](LANE_C4_SIX_STATE_PRECISION.md),
[C3 ledger](LANE_C_EXACT_GR_CHARACTERIZATION.md),
[C2 ledger](LANE_C_RECURRENT_CLASSES.md), and
[Lane B ledger](LANE_B_PARTITION_GRAMMAR_CONSTITUTION.md).

The complete mathematical v0.1.8 formalization and the original paper stay
frozen. Green Lean CI for a research PR means its stated theorem obligations
compiled and its proof dependencies passed the axiom audit; it does **not**
automatically complete additional release witnesses or independent review.

## Why there are now two libraries

The existing `PermanssonLean` is the established discrete v0.1.8 formalization.
`PermanssonResearch` is a separate, non-default Lean library for proposed future
proofs. It may **import** established declarations, but it must not rewrite,
replace, reinterpret or weaken any original theorem or the core's verification
boundary.

The default Lake target remains exactly `PermanssonLean`.
The companion research target must be named explicitly in the build command.
Both libraries share the same repository-level pinned Lean toolchain and mathlib
manifest: Lean 4.34.0 / mathlib v4.34.0. Do not run `lake update` for routine
builds or import the OpenAI Math fork, whose inspected toolchain differs, without
a separate compatibility and proof-verification plan.

The unchanged immutable source snapshot is
`c018f79ea4ce46f4f679ad5bca254509778fc53c`.
The live repository may receive additional documentation, verification and
research-library files; that does not retroactively modify the snapshot.

## Directory contract

```text
lakefile.toml
lean-toolchain
lake-manifest.json
PermanssonLean.lean                  # original root; unchanged
PermanssonLean/                     # existing proofs; unchanged
PermanssonResearch.lean             # explicit research-library root
PermanssonResearch/
  Compatibility.lean                # compile-time bridge to existing definitions
.github/workflows/lean.yml          # original core CI; unchanged
.github/workflows/research-lean.yml # separate research CI
```

The `Compatibility.lean` module imports original strategic-regime and
finite-prefix TV declarations. It checks their names and provides one short
**wrapper of the already-proved held-world-primitive fact**. The wrapper is a
compatibility smoke test, not a new mathematical assertion, an empirical model,
a solver, or the first CQ-1 theorem.

## Reproduce locally

From the repository root (the directory containing `lakefile.toml`), install
the pinned Lean toolchain with elan, then run:

```bash
lake env lean --version
lake exe cache get
lake build
lake build PermanssonResearch
```

The first build continues to compile the original default formalization;
the second compiles the research root and every module imported by it. A passing
`lake build` alone does **not** establish that the research library compiled.

The dedicated [Research Lean workflow](../.github/workflows/research-lean.yml)
runs on pushes to `main` and PRs targeting `main` as well as manually.
Its lean-action `build-args: PermanssonResearch` builds the non-default research
root **before** the `axiom-audit-root: PermanssonResearch` audit.

**Subtle implementation detail:** lean-action's axiom-audit helper itself runs
plain `lake build` before reading the compiled environment. Since the default
target remains `PermanssonLean`, configuring only `axiom-audit-root` would
not be sufficient: the explicit research build must precede the audit.

The workflow also:
- runs plain `lake build` as a separate original-core regression;
- rejects any new research Lean module omitted from the root imports;
- rejects source proof placeholders or custom axiom declarations in the research
  source directory;
- audits transitive dependencies using axiom-audit's configured allowlist
  (`propext`, `Classical.choice`, `Quot.sound`).

An import-checking rule requires every research `.lean` file to be imported
**directly** by `PermanssonResearch.lean`, even when submodule imports also
would reach it transitively. This is deliberately stronger than ordinary
compilation and prevents future untracked modules from escaping the research
build. When adding `PermanssonResearch/Foo.lean`, add its `import PermanssonResearch.Foo`
to the research root in the same PR.

The new workflow does not change the original `Lean` check or its evidence.
The two workflows should be assessed independently.

## How to add a mathematical extension

Before writing code:

1. Read the [master research architecture](PERMANSSON_RESEARCH_ARCHITECTURE.md)
   and the specific PR milestone. Keep its theorem statuses *proposed*.
2. Inspect exact declarations in the existing `PermanssonLean/` files, checking
   universe parameters, typeclasses, measurable-space requirements and imports.
3. Freeze the requested theorem's assumptions, quantifiers, inputs/outputs and
   explicitly forbidden stronger conclusions. Attach minimal adversarial examples.
4. Create a scoped file under `PermanssonResearch/`, add it to
   `PermanssonResearch.lean`, then build both targets and audit axioms.
5. Add appropriate formal negative examples and executable regression fixtures.
   Compile success never substitutes for the mathematical or empirical claim
   review; report exact declarations added and their proved types.
6. Preserve the original paper, `PermanssonLean.lean`, existing proof sources,
   the application schema and historical release/verification artifacts unless
   a separately reviewed release migration explicitly authorizes changes.

The first CQ-1 mathematical slice is documented in the
[CQ-1 finite-path bridge](CQ1_FINITE_PATH_BRIDGE.md). It connects bounded
finite-horizon observables to the original canonical path and property interfaces;
it does **not** complete the quasi-regime certificate.

The CQ-1 finite-path property and TV bridge is implemented in merged PR #36.
The CQ-1 finite constitutive certificate is implemented in merged PR #37:
[CQ-1 Part 2](CQ1_FINITE_CONSTITUTIVE_CERTIFICATE.md).
The certificate-transport theorem is merged in PR #38:
[CQ-1 Part 3](CQ1_CERTIFICATE_TRANSPORT.md). D0-A and D0-B are merged in
PRs #39–40. The fixed-intervention-menu solver, current conditional
rational-to-typed boundary and D0-C's now-proved
finite rational/canonical correspondence are scoped in
[D0 frozen menu](D0_FROZEN_MENU.md).

## Pass/fail acceptance checklist

- [ ] `lake build` passes for the original library at the PR head.
- [ ] `lake build PermanssonResearch` passes with the existing lockfile.
- [ ] `Research Lean` has a successful axiom audit for the research namespace.
- [ ] Every research source file is a direct import of the research root.
- [ ] Source-level placeholder and custom-axiom scanner passes.
- [ ] `Lean` (original) CI remains green at the PR head.
- [ ] The PR diff contains no changes to `PermanssonLean/`, `PermanssonLean.lean`,
  `paper/`, `application/`, historical release metadata or verification records.
- [ ] The immutable commit and frozen release hashes retain their original meaning.
- [ ] No new mathematical or empirical theorem is represented as proved solely
  by the scaffold.

If CI fails, report the specific job, log, committed head SHA and correction.
Do not assert that all gates passed because an earlier commit was green.

D0-B finite exact-matrix and selection proofs are scoped separately from
the D0-A frozen typed-intervention menu; consult [D0 frozen menu](D0_FROZEN_MENU.md)
for the scope boundary. No executable output is certified as an induced
strategic-world optimum without the missing representation bridge.

PR #40 D0-B proves an independent exact rational finite-word/recursion
identity and computable finite-menu argmax. Typed menu selection remains
conditional on the separate exact-value correspondence; do not count the
numerical Python rechecker as a formal proof of the software implementation.
