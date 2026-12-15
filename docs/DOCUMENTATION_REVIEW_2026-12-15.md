# Integrated release documentation review — 15 December 2026

[Documentation](README.md) · [Baseline inventory](DOCUMENTATION_INVENTORY.json) · [Release guide](../release/unified-v2.1.0/README.md) · [Version lineage](paper2/VERSION_LINEAGE.md)

## Source and review scope

The release work starts from merged PR #164, commit
`80a093c892fbaca2f6f4e3fbd479c52ea95af561`, tree
`94f67e78cbb804ea4c49f3e10a30087898c18feb`. The new release source and eventual
published artifacts have their own later identities. This document describes
the documentation work; it is not a hosted CI result or a publication receipt.

The [inventory](DOCUMENTATION_INVENTORY.json) accounts for **546 tracked files**
at that baseline: **452 Markdown, HTML and text files**, plus **94 PDF, TeX,
BibTeX and citation files**. Each record includes its Git blob, format, role,
preservation disposition and current reader route. ZIP contents remain covered
by their existing manifests and are not double counted. New v2.1.0 publication
sources and artifacts have their own edition index and manifest.

The inventory inspected every listed path and text structure where applicable.
Current entrypoint content and edition navigation were reviewed for this release.
It is **not a new line-by-line scientific review of all historical documents**.
Large November concordance and theorem tables retain their body; their entry
points now identify the new edition. The application and publication workstreams
review their respective release content separately.

## Changes to the reader routes

| Area | Change |
|---|---|
| Repository home and documentation index | Lead with native application 0.3.0 source, paper v2.1.0 and reference v2.1.0. Identify merged #164 as the starting source and route published-artifact claims to their actual manifests. |
| Current quickstart and application walkthrough | Document the installed `permansson-native` interface, source invocation, saved requests, independent receipt replay and the 47-case runner. Keep the 26-profile numeric interface and 20-profile unified interface distinct and overlapping. |
| Formalization and proof reading | Add [CURRENT_FORMALIZATION_MAP.md](CURRENT_FORMALIZATION_MAP.md). Preserve the frozen discrete-core ledger and connect later subjects to their actual declarations, assumptions and current edition indexes. |
| Verification | Separate ordinary source/CI checks, native installed release qualification, publication reproduction and advanced full-portfolio qualification. Retain the original V2 success predicate and describe the additive V3 composite receiver. |
| Operations | Link the explicit archive-policy V3 transition, native software gate and publication release. Retain the earlier 25/26-workflow history and inactive 30-workflow proposal with their original scope. |
| Reviewed-edition documentation | Keep v2.0.1 counts, source pins, theorem tables and case decisions; add current edition navigation and explicit version lineage. Link the preserved 0.2.0 application record at its retained path. |

The main edited baseline surfaces are the root README, documentation index,
current quickstart, unified integration map, application walkthrough, checkout
verification, proof guide, research build guide, research index, operations
index and portfolio handoff, research verification index, and the reviewed
edition's navigation pages. The inventory labels those 23 baseline files
`current_reader_guidance`, with a narrower review scope for preserved edition
tables. The new formalization map and this review are additional files.

## Release and evidence distinctions

The native application supports Linux x86-64 on CPython 3.12 and 3.13. Its
four installed routes cover the direct wheel and source-rebuilt wheel on both
minors. The 47 registered examples on each route give 188 example executions.
Generated Lean source is compared as bytes; the hosted native software manifest
retains `lean_status=NOT_EXECUTED`. Any claimed receiving compilation has a
separate actual compiler receipt.

The old full-portfolio certificate remains a distinct deliverable. The guide
no longer tells an ordinary documentation contributor to run that entire
campaign as a routine completion requirement. Its host-kernel, provider and
independent-review conditions are still required when claiming that certificate.

The paper's publication category is author preprint. The preserved scientific dossier
still has 15 `PENDING`, 30 `PARTIAL_SCOPE` and 11
`SOURCE_PRESENT_REVIEW_PENDING` records. The 28 source-implemented packages,
I05 host/runtime candidate and I28–I29 optional research statuses retain their
separate qualification meaning. The release work does not manufacture
independent acceptance, empirical identification or novelty priority.

## Preservation

The original v0.1.8 formalization map, old getting-started guide,
`CONTRIBUTING.md` and original verification README are inherited PR79 objects
outside the five reviewable documentation exceptions. Their bytes are preserved;
current guidance lives in the editable indices and new pages. Earlier paper
editions, reference editions, scientific ledgers and recorded test results keep
their identities. The updated navigation tells a reader which edition a
historical `OPEN`, `DRAFT` or `PASS` statement describes.

## Verification observations

These are checks of the edited working copy, not a claim about a future release
commit or hosted job. Final CI and artifact runs must bind the actual final
source separately.

| Check | Observed result |
|---|---|
| `python3.13 -B verification/repository_gate.py` | **67/67 PASS**, including preserved original paper bytes, version boundaries and README synchronization. |
| `python3.13 -B paper2/v2.1.0/computations/unified_exact.py` | Exit zero; documented `one_leg_loss=271/1000`, `two_leg_margin_lower=229/500`, `joint_TV=1`, and the program's explicit non-execution/non-empirical fields. |
| Source invocation of `python3.13 -B -m permansson_app.successor_examples_v2 --list` | Exit zero; lists the 47 registered case/profile/mode triples. This lists examples and does not execute them. |
| Relative Markdown paths and Markdown/HTML anchors in changed guides | **4,115 relative links checked across 26 changed or new Markdown guides; zero missing paths or anchors.** This includes the new archive V3 guide. External web availability and PDF internals are separate checks. |

Publication builds and rendered-page inspection belong to the
[v2.1.0 publication record](../paper2/v2.1.0/README.md). Installed application,
workflow transition and published-asset checks belong to the
[release record](../release/unified-v2.1.0/README.md). No new regression suite was
added for prose changes.
