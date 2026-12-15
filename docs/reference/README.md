# Permansson — Mathematical and Executable Reference Guide

[Documentation](../README.md) · [Publication history](../archive/README.md) · [Guide editions and source changes](../archive/GUIDE_HISTORY.md)

## Current edition: version 2.1.0

**[Read the 205-page PDF](v2.1.0/Permansson_Reference_v2.1.0.pdf)** · [Complete Markdown](v2.1.0/README.md) · [Paper v2.1.0](../../paper2/v2.1.0/README.md) · [Paper BibTeX](../../paper2/v2.1.0/CITATION.bib)

Marcus Hermansson’s 15 December 2026 technical reference accompanies the
v2.1.0 author preprint. The 54 chapters include the 46 from November and eight
new chapters on the mathematics and evidence behind the native application.

| Reader’s question | Where to start |
| --- | --- |
| Which chapters explain my result? | [Map of manuscript C32–C37 to guide G01–G08](../UNIFIED_INTEGRATION.md#read-the-new-chapters) and [Volume G](v2.1.0/unified_volume.md) |
| Why do some commands mention application 0.2.0? | Volumes A–F preserve the November commands. Read [the opening notes](v2.1.0/README.md#using-the-application-with-this-edition) and [run a native 0.3.0 example](../APPLICATION_WALKTHROUGH.md) for the current interface. |
| Where do I check a mathematical claim? | [Proof guide](../PROOF_GUIDE.md), [source catalog](v2.1.0/source_catalog.json) and [changes to assumptions and examples](../archive/GUIDE_HISTORY.md#prior-0501) |
| How can I reproduce the PDFs? | [Build both documents](../../paper2/v2.1.0/README.md#reproduction-from-a-full-checkout), [inspect the publication manifest](../../paper2/v2.1.0/publication_manifest.json) and [check the release scope](../../release/unified-v2.1.0/README.md) |

The two clean builds produced identical PDFs for each work. Every page was
rendered for layout inspection. The publication record leaves scholarly review
and independent case decisions separate.

## Preserved reference: version 1.1.1

[November guide PDF](Permansson_Mathematical_Reference_Guide_v1.1.1.pdf) · [November manuscript v2.0.1](../../paper2/v2.0.1/README.md) · [Guide history](../archive/GUIDE_HISTORY.md)

**Reading a historical source link?** The two November maps open relative paths
in the checkout you are browsing. At the December merge, 32 of 224 distinct
chapter targets had changed since [the November source tree](https://github.com/HMarcusWH/PermanssonLean/tree/c5a36cd6189e2a249d5f4bc11f31698917dc8b10).
All 166 case targets still matched. Use the [paired links and change notes](../archive/guide-targets.csv)
to open either revision or [retrieve one file with Git](../archive/GUIDE_HISTORY.md#source-links).

**Proofread technical reference** (20 November 2026). The guide is six volumes, 46 chapters and 126 A4 pages. It documents the frozen core, evolving research library, finite numerical applications, exact verification and bounded real-world casebook. No independent mathematical case-acceptance is asserted by the documentation itself.

- [Read the preserved Markdown](Permansson_Mathematical_Reference_Guide_v1.1.1.md)
- [Navigate 46 chapters to exact cited files](CHAPTER_SOURCE_CROSSWALK.md)
- [Navigate all 56 certification cases through their 166 source catalog entries](CASE_SOURCE_CROSSWALK.md)
- [Inspect every tracked source/module, with Git blob SHAs and suggested reading paths](MODULE_MANIFEST_v1.1.1.json)

## Related second-edition manuscript

The [reviewed manuscript v2.0.1](../../paper2/v2.0.1/README.md) is the integrated scientific exposition for this edition. This v1.1.1 guide remains the preserved 46-chapter technical reference with its original hashes, source pins and case dispositions. Use the [November guide-to-paper map](../paper2/GUIDE_TO_PAPER.md) to navigate all 46 chapters, all 56 literal cases and the 166 source-catalog identifiers into the manuscript's actual section/appendix structure.

The paper's section IDs and the guide's chapter IDs are separate namespaces. Editorial topic routes, source correspondence and independent acceptance remain separate. The guide's 2,332-file inventory stays pinned to c5a; the later f0 repository snapshot has 2,338 tracked paths because it includes this guide publication. Neither count is a fresh compiler result. See [version lineage](../paper2/VERSION_LINEAGE.md) and [November residual obligations and later bounded extensions](../paper2/RESIDUAL_STATUS.md).

**December preview.** The 9 December [candidate paper](../../paper2/next-edition-candidate/README.md),
[guide](next-edition-candidate/README.md) and [preview Volume G](next-edition-candidate/unified_volume.md)
belong together. The [edition comparison](../archive/GUIDE_HISTORY.md#prior-0502)
explains what changed before v2.1.0. The [approximate-equilibrium addendum](../../paper2/addenda/approximate-equilibrium-v0.1.0/README.md)
has its own source pin.

## Editorial note for D06.4

In the preserved D06.4 sentence calling `eta` a “positive margin parameter,” read `eta` as the finite-persistence failure tolerance in `[0,1]`. The persistence check is `min_survival >= 1 - eta`; the computed uniform absolute comparison margin `kappa` is checked separately for strict positivity. The [CQ1 profile contract](../../apps/permansson/application-successor/docs/NUMERIC_CQ1.md), [engine](../../apps/permansson/application-successor/src/permansson_app/engines/cq1.py) and [independent checker](../../apps/permansson/application-successor/src/permansson_app/receipts/cq1.py) already use that contract.

The [current guide's opening notes](v2.1.0/README.md#editorial-notes-for-the-retained-reference) carry the same correction without changing the historical body. The [candidate correction index](../paper2/CANDIDATE_CORRECTIONS.md) also routes the existing C27 and output-measurability clarifications. For current source and replay status, follow the [integration map](../UNIFIED_INTEGRATION.md), [semantic review](../operations/PUBLICATION_SEMANTIC_REVIEW_V2.md) and [replay handoff](../operations/UNIFIED_INTEGRATION_HANDOFF.md).

## Pinned edition and source

- **Markdown SHA-256:** `2ce83a40d69a9ab4122749dd47cc07546ded2882ceaaaeea24552d0380b7fd13`.
- **PDF SHA-256:** `4326061573494c1049e360c3be963a03b9074b5e862c2b245ba1cfc882c350ec`.
- These two hashes identify the preserved v1.1.1 files. Its older theorem/historical event links retain their original immutable SHA references.
- The navigational repository inventory is pinned to commit [`c5a36cd6189e2a249d5f4bc11f31698917dc8b10`](https://github.com/HMarcusWH/PermanssonLean/commit/c5a36cd6189e2a249d5f4bc11f31698917dc8b10) and Git tree `e3211713f1ef508ea891f534509116accaad56a4`.
- The index has 2332 tracked files, 798 Lean files (64 core, 710 research), and 793 Python files.
- Research root imports 710/710 research modules directly. Core root imports 63/64 core modules directly; `PermanssonLean/Regime/SurvivalBridge.lean` is not directly listed.
- 409 distinct existing paths are mentioned explicitly in the guide; only 294 are Lean/Python modules. Paths with no direct mention are **still indexed**, with **suggested chapter-family navigation** explicitly marked as inferred.

## What the links do—and do not—prove

| Kind | Meaning |
|---|---|
| Exact chapter reference | The preserved guide names this path at its pinned source, or a uniquely resolvable filename in that chapter. |
| Module-family navigation | A reading suggestion derived from the source directory (not proof ownership or a theorem dependency). |
| Appendix J S-number | One of 166 exact source-catalog references; it resolves to a tracked file. |
| Case source route | A literal join from a frozen case to catalog S-numbers; it does not confer acceptance. |
| Direct root import | The root Lean file imports that module explicitly; compilation and proof scope are different questions. |

**Frozen independent decisions:** original 15 `PENDING`, original 30 `PARTIAL_SCOPE`, later 11 `SOURCE_PRESENT_REVIEW_PENDING`. The guide remains a qualified technical reference.

## Build and validation entrypoints

```bash
lake exe cache get
lake build
lake build PermanssonResearch
```

These build the default frozen core and separate research library; they do not reexecute external empirical identification. For application replay, use the [successor application's guide](../../apps/permansson/application-successor/README.md). For pinned checks, see [research build](../RESEARCH_BUILD.md) and [verification](../../verification/README.md).

## Updating this index

On a new guide edition or source commit, rebuild the indexes against that **new fixed commit**, preserve the prior edition and its hashes, compare all 166 source-catalog paths and 56 literal cases, and update the README links only after validation. Do not silently repoint historical theorem/source links. The machine-readable manifest records each path and its exact Git blob identity.
