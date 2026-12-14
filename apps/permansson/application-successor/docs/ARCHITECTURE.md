# Application successor — governance and evidence architecture

The original governance modules extend the numeric application while preserving
the theory core, legacy `application/` contract and accepted release artifacts.
Their numeric release used the owner-dispatched workflow added in PR #118.
The [December V2 candidate](UNIFIED_INTEGRATION_V2.md) adds separately scoped
receiving, provider and installed-qualification interfaces; it does not change
that earlier release authority.

## Directed trust boundary

```mermaid
flowchart TD
  S[Selected source and model] --> V[Version, semantics and resource limits]
  V --> N[Numeric producer and independent checker]
  N --> R[Detached result receipts]
  R --> E[Provenance and externally pinned evidence]
  E --> A[Selected-scope assessment]
  A --> O[Separate owner release activation]
```

The Lean bridges and the application emitters (`proof/*_emit.py`, dispatched
by `permansson-app lean-emit`) produce candidate instances, not a proof merely
by generating source. `replay.py` does not invoke arbitrary Lean
source; it compares separately authenticated compile, axiom and negative-mutation
evidence for one exact source/mode/platform/theorem identity. Each of the three
records must attest the exact replay transcript (its `artifact_sha256` is the
SHA-256 of the transcript's canonical bytes), so the emitted source, theorem
type, toolchain, exits and axiom set come from the authenticated evidence, not
from the caller. Only an isolated, independently reviewed compiler runner may
produce those receipts.

External case-study packages enter through the bounded `domain/bundle.py` reader.
Only explicitly declared data assets are inspected; ZIP-contained scripts are
**never executed**, and support matrices or event counts cannot become identified
causal `alpha/P/U` by casting or relabeling them.

The [original federation contract](FEDERATION_CONTRACT.md) is detached exact-set,
read-only evidence exchange; its compatibility
check never grants remote execution or mathematical acceptance. A matching digest
without an independently authenticated source is only an integrity check.

## December candidate interfaces

| Interface | Role and boundary |
| --- | --- |
| `successor_candidate_v2` | Dispatch one registered profile/mode request inside a Linux single worker; check its complete receipt. |
| `successor_examples_v2` | Read the packaged 47-case catalogue, execute each selected case twice with receipt verification, and publish a complete summary. It leaves compiler execution and installed qualification separate. |
| Receiving-source modules under `proof/` | Bind generated declarations to their complete original request and receipt. The [receiving-module guide](UNIFIED_INTEGRATION_V2.md#receiving-modules) states each mathematical scope. |
| `proof/evidence_consumer.py` | Check signed execution bytes for the receiver-selected first-moment instance; source binding, origin, authority and independent review remain distinct. |
| Registered native pipeline | Execute only provisioned roles in the [native qualification candidate](NATIVE_PIPELINE_CANDIDATE.md); production admission and the reviewed candidate-backend route are separate. |
| Source and installed qualifiers | Bind actual observations to the clean selected commit/tree, compiler, Python versions, wheel/sdist and dependency closure. Follow the [operator handoff](https://github.com/HMarcusWH/PermanssonLean/blob/main/docs/operations/UNIFIED_INTEGRATION_HANDOFF.md). |

The original 26-profile registry and the V2 20-profile registry are different
contracts. A standalone application run cannot stand in for all qualification
lanes or turn a source catalogue into evidence of execution.

## Deliberately limited scopes

- The original registry's 26 exact profiles and two native C10/C11 providers
  remain separately registered; see [capability scopes](CAPABILITY_SCOPES.md).
  V2 modes and external provider qualification retain their own contracts.
- The 56 legacy mathematical case/claim IDs are imported as **review items**
  directly from `research/paper_closures/post_merge_112/` source maps; none is
  automatically certified by a successful Python or Lean build.
- Application acceptance is **eligible for external review at most**. The
  `AcceptanceAssessment.authorized_release` field cannot be set by a caller's
  JSON flag, a self-issued review, or the PR merge state.
- Archival reproduction uses the current
  [owner-engineering archive successor contract v2](https://github.com/HMarcusWH/PermanssonLean/blob/09c4341c22dfb22c750bfb02d4eaa4486782b77d/docs/operations/ARCHIVE_SUCCESSOR_CONTRACT_V2.md),
  whose policy accounts for the 26 installed workflows. This is the active
  successor route after the separate PR #116 repair and PR #118 release
  workflow addition. The proposed 30-workflow T2 migration and independent
  security review remain separate, uncompleted gates. The successor route
  does not rewrite historical archive evidence or edit `verification/archive/`;
  a CI result must be read at the commit and run that produced it.
