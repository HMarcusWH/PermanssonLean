# How the mathematical reference guide changed

[Read the current guide](../reference/v2.1.0/Permansson_Reference_v2.1.0.pdf) · [November guide](../reference/Permansson_Mathematical_Reference_Guide_v1.1.1.pdf) · [Publication history](README.md) · [Guide to the November paper](../paper2/GUIDE_TO_PAPER.md)

**15 December 2026 · Editorial comparison for [PRIOR-050](../paper2/EARLIER_PAPER_CONCORDANCE.md#prior-050).** The reference guide grew from six working volumes to a 54-chapter companion to Marcus Hermansson’s v2.1.0 preprint. The older books still matter when a claim depends on which starting states were tested or which software ran.

For example, B04 in v0.9 gave a survival test on the initial basin. Version 0.9.1 corrected it to cover the **whole region**. Imagine a region with two states. From the only allowed start the process stays forever. From the other state it exits immediately. At horizon one with zero tolerance, the basin passes and the region fails. The [Lean definition](../../PermanssonLean/Regime/Persistence.lean) requires the second test.

| If you need to… | Use |
| --- | --- |
| Identify a draft, a PDF variant or a published source file | [Edition dates, filenames and SHA-256 digests](guide-editions.csv) |
| Trace a section from the first draft to v2.1.0 | [Section comparison with Markdown lines and change notes](guide-sections.csv) |
| Check whether a cited file changed after November | [Paired Git links, blob IDs and effects on the cited use](guide-targets.csv) |

## Reading order

All dates are in 2026. The early documents credit Marcus Hermansson’s research and formalization. Their title pages do not assign separate authorship of the guide text. The December editions name Marcus Hermansson as author. The early copies are in the author archive. For a citation use the title, version, date and file digest. Separate public downloads and Git upload dates for the early drafts have not been established.

| Edition | What the reader gained | Where it leads |
| --- | --- | --- |
| 19 Nov · A–B, C, D, E and F drafts v0.1 | A–B introduce the model and persistence. C adds the reverse solver, D exact calculation, E verification and F the casebook. The working PDF compilations through C, D and E have 36, 51 and 68 pages. | The v0.5 compilation joins 46 chapters in 82 pages. |
| 19 Nov · v0.9, v0.9.1 and v0.9.2 | The 71-page reference consolidates the draft. The next two editions add the 24-entry declaration review in Appendix G, then the 24 interpretations and examples in Appendix H. | [Changes in the mathematical claims](#prior-0501) |
| 19 Nov · v1.0 | Appendix I records the installed numerical walkthrough for application **0.2.0**. Its 86 pages preserve the scope of that experiment. | [Historical application release](../../apps/permansson/application-successor/docs/RELEASE_ACCEPTANCE_0_2_0.md) |
| 20 Nov · v1.1 and v1.1.1 | The 125-page additive edition links examples to later research and introduces Appendices J and K. The proofread guide has 126 pages. [PR #127](https://github.com/HMarcusWH/PermanssonLean/pull/127) merged it on 20 Nov. | [Preserved Markdown](../reference/Permansson_Mathematical_Reference_Guide_v1.1.1.md) and [reviewed paper v2.0.1](../../paper2/v2.0.1/README.md) |
| 9 Dec · editorial preview | Adds opening corrections and Volume G. [PR #156](https://github.com/HMarcusWH/PermanssonLean/pull/156) merged the candidate on 11 Dec. The retained text includes later revisions through [PR #163](https://github.com/HMarcusWH/PermanssonLean/pull/163) on 14 Dec. | [Preview guide](../reference/next-edition-candidate/README.md) and [preview manuscript](../../paper2/next-edition-candidate/README.md) |
| 15 Dec · v2.1.0 | The current 205-page guide explains native **0.3.0**, updates Volume G and preserves the November body. [PR #165](https://github.com/HMarcusWH/PermanssonLean/pull/165) merged it on 15 Dec. | [Current guide](../reference/v2.1.0/README.md), [paper](../../paper2/v2.1.0/README.md) and [publication record](../../release/unified-v2.1.0/PUBLICATION_MANIFEST.json) |

## PRIOR-050.1

### Which explanations or assumptions changed?

The following comparisons concern the guide. The manuscript numbers in the [original reconciliation](../paper2/EARLIER_PAPER_CONCORDANCE.md#prior-050) refer to the reviewed paper’s [Appendix B](../paper2/MATHEMATICAL_CROSSWALK.md#appendix-b), [section 30](../paper2/MATHEMATICAL_CROSSWALK.md#c30) and [Appendix O](../paper2/MATHEMATICAL_CROSSWALK.md#appendix-o).

| Passage | Change found in the earlier text | Meaning for a reader today |
| --- | --- | --- |
| B04, v0.9 → v0.9.1 | The displayed domain changes from the basin $B_0$ to every $y$ in $B$. The prose adds $\eta\le1$. | [Finite persistence](../../PermanssonLean/Regime/Persistence.lean) uses $0\le\eta\le1$. [IsQuasiRegime](../../PermanssonLean/Regime/QuasiStationary.lean) checks that gate. The earlier paper’s terminology also excludes Exact GR, so check that exclusion separately. |
| B05–B06, v0.9.1 → v0.9.2 | Full paths include time zero. Distinct point starts can already distinguish their laws. The new note on Theorem 7.3 separates the deterministic Lean example from the paper example. | Initial differences alone say nothing about later divergence. The [three protocols](EDITION_CHANGES.md#one-fair-bit-three-protocols) compare different properties, including interventions with opposite signed effects. |
| B06.2, v1.1 | The new defective-row example compares the probabilities of visiting a bad history before and after intervention. | A row invisible to the baseline can matter under treatment. Both protocol laws enter the [local error bound](../../PermanssonResearch/ConstitutiveQuasi/LocalizedPrefixError.lean). |
| C06.1 and C07.1, v1.1 | Two histories under one prior have the same current readout but different completion flags. In a separate two-stage game each committed model succeeds with probability $9/100$, while choosing the unfavorable row at each stage gives $1/100$. | Retain [remembered actions](../../PermanssonResearch/ReverseSolver/ReachableCompletionBeliefFixture.lean) and specify [when nature can choose](../../PermanssonResearch/ReverseSolver/CommittedVsRectangularPathFixture.lean). |
| C11 and D04.4, v1.1 → v1.1.1 | Collapse each bottom class to an absorbing label before forming the transient block. The risk exercise now distinguishes risk after one transition from risk after two. | The [absorption calculation](../../PermanssonResearch/ReverseSolver/FiniteAbsorptionDirichlet.lean) concerns entry into a class. A bound for step one still needs a new argument at step two. |
| D-A.2, E01.1 and E04.4, v1.1 → v1.1.1 | An independent checker can share input parsers and types but must reconstruct the result or check its certificate without reusing the producing algorithm. The importer creates its own output directory. | Use a fresh path. A [domain inventory](../../apps/permansson/application-successor/docs/DOMAIN_IMPORTS.md) establishes which evidence was read. It leaves causal identification open. |
| Appendix H, entries 06 and 07, v1.1 → v1.1.1 | The types require nonnegative $\eta$ and $q$. The lower bound $q^n$ requires a starting point inside $B$ and a one-step bound everywhere in $B$. | See [oneStepRetention_pow_lowerBound](../../PermanssonLean/Regime/Persistence.lean). A single successful start cannot supply the uniform premise. |

## PRIOR-050.2

### Where did each section go?

The [section table](guide-sections.csv) follows **335 headings** in the current Markdown back through the 9 December preview, the six named reference editions and the drafts. Each cell gives inclusive line numbers from a heading up to the next heading of any level, ignoring headings inside fenced code. Blank means the heading had yet to appear. The first column uses the current wording. Renamed headings are matched by text and position, including the two occurrences of “How to use this volume”. The change column describes each of the 134 revisions to existing blocks, including spacing and source-link changes. A heading’s introduction appears in its first populated column.

- **Drafts to v0.5.** The five files contain 186 heading blocks. Of these, 182 match exactly and four acquire a page break. Their opening scope and source notes move under new volume headings. The stand-alone Volume D body also occurs verbatim in its draft before the appendices. The v0.2–v0.4 PDF compilations preserve in order the extracted page text of the individual volumes through C, D and E.
- **v0.5 to v1.1.1.** The 192 blocks in v0.5 grow to 321. Appendix G is the November declaration table. **Volume G** is the later integration text. The proofread change record contains 42 replacements and an appended K.1 note. Applying them to the archived v1.1 Markdown reproduced the entire v1.1.1 file byte for byte.
- **v1.1.1 to December.** Both December files contain the full November body exactly once after stripping the November YAML header and surrounding whitespace. The retained 463,561 bytes have SHA-256 `d84f0ca61a4bff780a6119eb4dc956e6e48b72b03c7983211762acf2341499dc`. All 321 headings survive. The preview inserts four opening headings and nine for Volume G including its title. The release adds installation and usage guidance as one more heading. The [editorial changes](../../paper2/v2.1.0/EDITORIAL_CHANGES.md) explain the substantive revisions.

For chapter-level source navigation, join the guide or case ID to [the target audit](guide-targets.csv). The [current chapter map](../UNIFIED_INTEGRATION.md#read-the-new-chapters) covers G01–G08. The table excludes pre-heading title and status material, which the chronology summarizes separately. A surviving heading does not guarantee every earlier sentence survived.

### Source links

The [chapter map](../reference/CHAPTER_SOURCE_CROSSWALK.md) and [case map](../reference/CASE_SOURCE_CROSSWALK.md) use relative paths. For an original citation open the [November tree](https://github.com/HMarcusWH/PermanssonLean/tree/c5a36cd6189e2a249d5f4bc11f31698917dc8b10). For the integrated release use [the December merge](https://github.com/HMarcusWH/PermanssonLean/tree/399623db9407083eb9edebc9df31f9c349efe479). [Latest on main](https://github.com/HMarcusWH/PermanssonLean/tree/main) can move after these checks.

| Map | References | Distinct paths | Same Git blob | Changed | Missing |
| --- | ---: | ---: | ---: | ---: | ---: |
| Chapter | 287 | 224 | 192 | 32 | 0 |
| Case | 291 | 166 | 166 | 0 | 0 |

The 578 references beginning with `../../` give 390 map/path pairs. The maps share 29 files, leaving 361 distinct files. The [CSV](guide-targets.csv) records line numbers, both Git blob IDs and the effect of each of the 32 changes. The 51 references to changed files all occur in the chapter map.

- **Three inventory or code changes.** The research root adds 152 direct research imports, from 710 to 862. The application manifest grows from 643 to 860 rows. The inventory script adds digest checks and handles line endings. Module counts do not measure verified claims.
- **Seven navigation changes and six command changes.** Seven profile pages add navigation. Six bridge pages replace internal module commands with `lean-emit` and `lean-recheck` for exit, flow, LP, menu, occupation and perturbation. These commands produce and compare source. Compilation needs separate evidence.
- **Sixteen other documentation changes.** Check the dated release and evidence fields. For example, A03’s release link now opens the native 0.3.0 procedure. The [earlier file](https://github.com/HMarcusWH/PermanssonLean/blob/c5a36cd6189e2a249d5f4bc11f31698917dc8b10/apps/permansson/application-successor/docs/RELEASE_ACCEPTANCE.md) described 0.2.0. D07 readers must distinguish a raw receipt from a checker result and a scientific report. An LP certificate need not include the status fields of a finite-kernel receipt.

In a clone with both commits, read one historical file and compare the two revisions without changing branches.

```bash
path=apps/permansson/application-successor/docs/RELEASE_ACCEPTANCE.md
git show "c5a36cd6189e2a249d5f4bc11f31698917dc8b10:$path"
git diff c5a36cd6189e2a249d5f4bc11f31698917dc8b10 399623db9407083eb9edebc9df31f9c349efe479 -- "$path"
```

If Git cannot resolve the earlier object, use the historical file link above. The original guide baseline is [89ac97cb](https://github.com/HMarcusWH/PermanssonLean/tree/89ac97cb8bcaad0c47c421209dd2e103db6d60ee). Its v1.1 additions use [23e6a57b](https://github.com/HMarcusWH/PermanssonLean/tree/23e6a57b381363cf20751a18337ca927cd393a6c), which has the same Git tree as the November inventory commit `c5a36cd6`. The latter contains the cited sources. The guide files themselves arrived later.

## PRIOR-050.3

### Which conclusions are warranted?

| Evidence | Established in its stated scope | Still requires evidence |
| --- | --- | --- |
| v1.0 Appendix I | The recorded installed 0.2.0 experiment passed 25 primary numeric checks and three C10/C11 requests. It emitted and rechecked 21 candidates. Four examples exceeded reflection limits. | The walkthrough alone leaves compiler acceptance open. For native 0.3.0 use [its own release evidence](../../release/unified-v2.1.0/README.md). |
| v1.1 Appendices J–K | Internal review connected 56 entries to 105 clauses. The source routes reproduce all 166 catalog identifiers. | The original 45 decisions remain **15 pending and 30 partial scope**. The later 11 have source present and review pending. [Independent case review](../operations/HISTORICAL_CASE_REVIEW_V2.md) is separate. |
| December corrections | In D06.4, $\eta$ is a failure tolerance. The [checker](../../apps/permansson/application-successor/src/permansson_app/receipts/cq1.py) checks survival of at least $1-\eta$ and separately requires a strictly positive margin. G03 distinguishes one refinement round from stabilization. G04’s formal receiver assumes scores in $[0,1]$. | Signed scores need the separate paper argument. G05 distinguishes an endpoint from uninterrupted survival. G06 requires the complete legal policy tree. An empty set of legal policies and an attained value of zero are distinct outcomes. |

### What was compared

The [November source ZIP](../../paper2/v2.0.1/Permansson_Regimes_v2_0_1_Source_and_Concordance_2026-11-20.zip) lists 130 occurrences under `mathematical_reference_guide_editions` in `coverage/inventory/earlier_source_occurrences.json`. The 98 original-file occurrences reduce to 37 different byte sequences, all matched by SHA-256. The other 32 occurrences describe 26 retrieved text representations. Their hashes cannot identify original documents. The [edition register](guide-editions.csv) also includes nine supporting or later files outside those 37 identities. “Author archive” marks copies unavailable in this repository.

Eight pairs of PDFs have different bytes but matching page counts, extracted text, links and rendered pages. This includes the two v0.9 files (71 pages each), v0.9.2 (84), v1.0 (86), drafts C and E and compilations through C, D and E. The v1.0 canonical digest starts with `717223f7`. The earlier evidence bundle contains the PDF whose digest starts with `7665dcd9`. For each of 431 page pairs the check compared PyMuPDF 1.26.6 text, link destinations and rectangles, and RGB samples at 72 dpi. The register hashes concatenated page text in UTF-8 with a form feed after every page, and concatenated RGB samples separately.

**Review still open.** This dated comparison supplies section locations, selected clause differences and source checks for the three [recorded requirements](../operations/PUBLICATION_SEMANTIC_REVIEW_V2.md). It does not settle every earlier sentence, omitted explanation or proof obligation. An independent reviewer still needs to compare remaining qualifications with [sections 29–31 and Appendices O–P](../paper2/MATHEMATICAL_CROSSWALK.md), assess each proposed correspondence and record the disposition. The November ledger remains unchanged.
