# Source register

[Research archive](README.md) · [Edition changes](EDITION_CHANGES.md) · [Guide history](GUIDE_HISTORY.md) · [Documentation inventory](INVENTORY.md) · [Reproduce the checks](#reproduce-the-checks)

**Which file should I cite?** For the 15 December 2026 edition, use Marcus Hermansson, *Permansson Regimes: Structure, Intervention, and Computation Beyond Equilibrium*, v2.1.0, author preprint ([PDF](../../paper2/v2.1.0/Permansson_Regimes_v2.1.0.pdf), [BibTeX](../../paper2/v2.1.0/CITATION.bib)). Cite the [technical reference](../reference/v2.1.0/Permansson_Reference_v2.1.0.pdf) separately as *Permansson — Mathematical and Executable Reference Guide*, v2.1.0, volumes A–G, same author and date. Add the statement, chapter or printed page you used.

For an earlier claim, cite the edition you actually consulted. The [file register](source-files.tsv) gives full SHA-256 digests, PDF page counts, Git paths, commits and commit dates. Tables here show 12-character digest prefixes. All dates are in 2026. A dash in the register means the field is unavailable or inapplicable. The access field distinguishes files in the merged edition (`checkout`), superseded PDFs (`history`) and copies checked outside Git (`supplied`). The commit identifies a revision containing the recorded bytes. The edition date comes from the work itself.

## Early papers

Marcus Hermansson’s *Equilibrium-Generated Regimes and Constitutive Regime Formation: A Post-Equilibrium Classification of Dynamic Games* and its accompanying documents have separate identities. The [working paper](../../paper/supporting/foundational/EGR_Core_Paper.pdf) entered Git on 24 September at `3c566ad5`. The other four documents were available for this comparison as author copies. No public downloads were verified for them.

| Work | Date and role | PDF pages | SHA-256 |
| --- | --- | ---: | --- |
| Equilibrium-Generated Regimes v1.2.2 | 1 Aug, working paper | 29 | `48019f81488e` |
| Strategic Analysis Brief — Equilibrium-Generated Regimes and Opponent-Mediated Dynamics | Undated brief | 2 | `06aa38514358` |
| Technical Proof Supplement v1.2.2 | 1 Aug, proofs | 20 | `e53776857a60` |
| Formal Proof Audit and Claim Ledger v1.2.2 | 1 Aug, author audit | 4 | `5ebba4e1b99e` |
| Academic Circulation Note | Undated summary | 1 | `2ef474ee6f0f` |

The supplementary ZIP `9b8172d355c3` holds the proof documents under `01_Proof/` and the note under `02_Circulation/`. The source has a second archive layer at `03_Source/Equilibrium_Generated_Regimes_Overleaf_v1.2.2.zip`. For example, its `main.tex` has digest `a83fa5cf4a42`. The [earlier-paper comparison](EDITION_CHANGES.md#before-the-generalization) explains the role of a selected equilibrium.

The next five working papers share the title *Permansson Regimes: A General Framework for Strategic Dynamics Beyond Equilibrium* and author Marcus Hermansson. The version matters even on the same day.

| Revision | Date | PDF pages | SHA-256 | Copy and comparison |
| --- | --- | ---: | --- | --- |
| v0.1.0 | 22 Aug | 17 | `e2ffe6972155` | [First generalization](EDITION_CHANGES.md#prior-012), author copy inside the MIDR export |
| v0.1.3 | 22 Aug | 20 | `b1eb0775457d` | [Revised examples](EDITION_CHANGES.md#prior-013), author copy |
| v0.1.6 | 23 Aug | 22 | `c9173e7dca3f` | [Fixed relevance](EDITION_CHANGES.md#prior-014), author copy |
| v0.1.7 | 21 Sep | 29 | `f0d3872c780f` | [Proofreading comparison](EDITION_CHANGES.md#prior-015), author copy |
| v0.1.8 | 23 Sep | 30 | `24f7dd43c899` | [Editorial-clean PDF](../../paper/Permansson_Regimes_Strategic_Dynamics_Beyond_Equilibrium_v0.1.8_SUBMISSION_FINAL_EDITORIAL_CLEAN_2026-09-23.pdf), uploaded 24 Sep at `bd31c5fa` |

Two November entries for v0.1.0 point to the same member of the MIDR v1.0 export `cbf9842affb7`. Its exact member name is
`MIDR_v1_0_release/source_material/user/Permansson_Regimes_Strategic_Dynamics_Beyond_Equilibrium_v0.1.0.pdf`.
The accompanying MIDR report `3afc398ac8fe` is a different work. Versions v0.1.0 through v0.1.7 in the table have no verified public PDF location. Cite them as author copies and include the digest. The numbering gaps alone establish no further editions.

The frozen v0.1.7 test ZIP `7ab578c928a2` and the [later portable suite](../../verification/destructive/suite/V0_1_7_SKETCH_SPEC.md) share the sketch specification. Their reports differ. The [release record](../releases/v0.1.8.json) identifies the test archives and the [v0.1.8 TeX](../../paper/Permansson_Regimes_Strategic_Dynamics_Beyond_Equilibrium_v0.1.8_SUBMISSION_FINAL_2026-09-23.tex) (`8235f6140bca`, 23 Sep, `78f20993`). Use the [root citation](../../CITATION.cff) for the original formalization companion.

## Public editions

Use the linked documents for exact titles. The [bibliography](../../paper2/v2.1.0/references.bib) credits Marcus Hermansson for the papers and guide and the Permansson Project for project records. The November guide credits his research. The closure draft names him as author. The build specification says “Prepared for Marcus Hermansson.”

| Date | File and status | SHA-256 | Related source |
| --- | --- | --- | --- |
| 17 Oct | [Research companion v0.2.0](../../release/v0.2.0/output/pdf/Permansson_Research_Companion_v0.2.0.pdf), 21 pages, accepted repository companion | `408daaddf3ce` | [Research kit](../../release/Permansson_v0.2.0_research-kit.zip) · [acceptance evidence](../../release/v0.2.0/acceptance-evidence.json) |
| 18 Oct | [Mathematical closures](../../research/paper_closures/spec/MATHEMATICAL_BUILD_SPEC.pdf), 51-page build specification | `59f7b8374c70` | [Selected contracts and sources](../../research/paper_closures/spec/README.md) |
| 25 Oct | [Mathematical Closures in the Permansson Strategic–World Framework](../../research_papers/mathematical_closure/main.tex), implementation draft | `f764e40c9e00` | Entry file of the [13-file source draft](../../research_papers/mathematical_closure/README.md). Publication and acceptance remain open. |
| 20 Nov | [Reference guide v1.1.1](../reference/Permansson_Mathematical_Reference_Guide_v1.1.1.pdf), 126 pages, proofread technical reference | `432606157349` | [Volumes A–F](../reference/Permansson_Mathematical_Reference_Guide_v1.1.1.md), uploaded at `862e4793` |
| 20 Nov | [Manuscript v2.0.1](../../paper2/v2.0.1/Permansson_Regimes_v2_0_1_Reviewed_Manuscript_2026-11-20.pdf), 218 pages, reviewed draft | `56a6ea1538e0` | [BibTeX](../../paper2/v2.0.1/CITATION.bib) · [source ZIP](../../paper2/v2.0.1/Permansson_Regimes_v2_0_1_Source_and_Concordance_2026-11-20.zip) |
| 20 Nov | [Review and revision record](../../paper2/v2.0.1/Permansson_Regimes_v2_0_1_Review_Report_2026-11-20.pdf), eight pages, internal review of 2.0 | `df19f6656e1a` | [58 findings](../../paper2/v2.0.1/indices/review_findings.json) |
| 9 Dec | [Manuscript preview](../../paper2/next-edition-candidate/Permansson_Unified_Integration_Manuscript_Candidate_2026-12-09.pdf), 243 pages in the preserved copy | `9cd2aeafc633` | [Candidate TeX](../../paper2/next-edition-candidate/main.tex) |
| 9 Dec | [Reference preview](../reference/next-edition-candidate/Permansson_Unified_Integration_Reference_Candidate_2026-12-09.pdf), 205 pages in the preserved copy | `40ed89c48087` | [Candidate guide source](../reference/next-edition-candidate/README.md) |
| 15 Dec | [Paper v2.1.0](../../paper2/v2.1.0/Permansson_Regimes_v2.1.0.pdf), 244-page author preprint | `07b7f72a5166` | [TeX](../../paper2/v2.1.0/main.tex) · [source companion](../../paper2/v2.1.0/Permansson_Publication_v2.1.0_Source_Companion.zip) |
| 15 Dec | [Reference v2.1.0](../reference/v2.1.0/Permansson_Reference_v2.1.0.pdf), 205 pages, technical guide | `b0bc46323f8a` | [Volumes A–G](../reference/v2.1.0/README.md) |

**October.** The [companion](../../release/v0.2.0/README.md) identifies export source `5822cdff`. The PDF entered Git at `a582514a`, the kit at `cdbe7ed5` and the acceptance merge at `d8a4ffb5`. The [software release with version 0.2.0](https://github.com/HMarcusWH/PermanssonLean/releases/tag/permansson-app-v0.2.0) belongs to a different sequence, followed by [application 0.3.0](https://github.com/HMarcusWH/PermanssonLean/releases/tag/permansson-app-v0.3.0). Both the [Lake package](../../lakefile.toml) and the [draft reporting standard](../../application/APPLICATION_STANDARD.md) use 0.1.0.

**November.** The [v2.0.1 manifest](../../paper2/v2.0.1/PUBLICATION_MANIFEST.json) distinguishes the mathematical source `c5a36cd6`, documentation snapshot `f0dee1c1` and first upload of the three publication files `5160a32e`. All three commits are dated 20 November.

**Addenda.** Cite the Permansson Project, addendum title, candidate status and exact revision. [Approximate equilibrium and regime transport](../../paper2/addenda/approximate-equilibrium-v0.1.0/README.md) has its own [v0.1.0 citation](../../paper2/addenda/approximate-equilibrium-v0.1.0/CITATION.bib) dated 25 November. Git first records [generalized dynamics](../../paper2/addenda/generalized-dynamics-candidate/README.md) on 9 December and both [state-dependent holding times](../../paper2/addenda/extended-clock-candidate/README.md) and [countable admissible control](../../paper2/addenda/countable-control-candidate/README.md) on 10 December. All four links open the revisions recorded on 13 December at `5465c2d0`.

**December.** The preview retained its 9 December date through several [corrections](../paper2/CANDIDATE_CORRECTIONS.md). Use the file register for all five manuscript and four guide PDF hashes. The 13 December copies replace the first 233-page manuscript and 203-page guide at `e1c728db`. For v2.1.0, [editorial changes](../../paper2/v2.1.0/EDITORIAL_CHANGES.md) followed mathematical baseline `80a093c8`. Cite the corrected PDFs from `a5cfdfed`, merged at [`399623db`](https://github.com/HMarcusWH/PermanssonLean/tree/399623db9407083eb9edebc9df31f9c349efe479). The initial PDFs at `63b19668` have identical page counts and different hashes. The [publication manifest](../../release/unified-v2.1.0/PUBLICATION_MANIFEST.json) identifies the five repository assets. A separate paper release was unverified on 15 December. The preprint makes no claim of independent scholarly acceptance.

## Supporting work

Marcus Hermansson’s five specialized working papers entered Git together on 24 September at `00df57f8`. Their [separate hypotheses](../../paper/supporting/specialized_theory/README.md) matter when reading Appendix E of v0.1.8 or [Chapter 26](../../paper2/v2.1.0/sections/C26.tex) of v2.1.0.

| Date | Working paper | SHA-256 |
| --- | --- | --- |
| 25 Aug | [Explicit Gram witnesses v1.2](../../paper/supporting/specialized_theory/Explicit_Gram_Witnesses_Off_Critical_Pair_Blocks_2026-08-25_v1_2_PROOFREAD.pdf) | `c6c56d41cb4a` |
| 30 Aug | [Scalar-defect reduction v0.1](../../paper/supporting/specialized_theory/Scalar_Defect_Reduction_Finite_Weil_CCM_Dictionaries_2026-08-30_v0_1_PROOFREAD.pdf) | `b859a396294e` |
| 3 Sep | [Persistent finite detection v0.2](../../paper/supporting/specialized_theory/Persistent_Finite_Detection_Off_Critical_Zeros_Weil_CCM_2026-09-03_v0_2.pdf) | `9719f0e020dc` |
| 8 Sep | [First-bad cubic rigidity v0.2](../../paper/supporting/specialized_theory/First_Bad_Cubic_Rigidity_Weil_CCM_2026-09-08_v0_2.pdf) | `fe18d9cca3a0` |
| 10 Sep | [Zero-shift source rigidity v0.3](../../paper/supporting/specialized_theory/Zero_Shift_Source_Rigidity_Weil_CCM_2026-09-10_v0_3.pdf) | `97e9bb826b42` |

The following author and project copies support [Appendix B](../../paper2/v2.1.0/appendices/B_lineage.tex) and [Chapter 28](../../paper2/v2.1.0/sections/C28.tex). Use the [edition bibliography](../../paper2/v2.1.0/references.bib) for attribution. No public distribution of these specific files was verified. The comparisons establish which materials were available. Evaluating a model or a historical interpretation requires further evidence.

| Source and date | Role | SHA-256 |
| --- | --- | --- |
| Hermansson, *The Art of War According to Marcus*, 7 Aug | Conceptual essay | `277cf552cd80` |
| Hermansson, Hormuz v1.1.1, 12 Aug | Empirical working paper | `db44e487c02c` |
| Hermansson, Russia–Ukraine v0.2.1, 13 Aug | Empirical paper and v0.4.1 companion | `d25225963a16`, `d18b7edb283b` |
| Project, Cross-Conflict Geometry v0.1, 13 Aug | Comparative methods and data | `535221ccbc2c` |
| Hermansson, *The Geometry of War*, undated | Research programme | `9df2a153fdbe` |
| Project, GSCRD Master Guide, 16 Aug | Model history and operating guide | `2c605cc25d76` |
| Project, MIDR v1.0.0, discovery cutoff 22 Aug | Dependency model, report and export | `3afc398ac8fe`, `cbf9842affb7` |
| Project, January Iran counterfactual v0.1.1, 22 Aug | Model calculations | `e1371d139dff` |
| Project, Brown–MacKay v0.4, undated | Finite pricing grid and audit bundle | `13d4de9624c7` |
| Hermansson, *Breaking the Persistence Loop* v0.2, 3 Oct | Working paper and companion | `e943eeb89cff`, `f0db059a0077` |

The PR #113 build specification dated 22 October and application upgrade report dated 29 October describe intended work. The register identifies those inputs separately from the [later implementation chronology](../research/README.md).

## November inventory

The [v2.0.1 source ZIP](../../paper2/v2.0.1/Permansson_Regimes_v2_0_1_Source_and_Concordance_2026-11-20.zip) (`d66d9ac3a8e8`) includes a frozen inventory under `Permansson_Regimes_v2_0_1/coverage/inventory/`. Its **1,158 occurrences** reduce to **683 distinct hashes** after grouping 475 aliases. The archive describes each earlier document. An entry alone does not provide a copy of that document.

- **Git** counts 280 originals whose complete SHA-256 matched a public Git blob. The December tree at `399623db` accounts for 221. Checking the November mathematical snapshot adds 58. The documentation snapshot adds the historical [reference README](https://github.com/HMarcusWH/PermanssonLean/blob/f0dee1c11a20f96c9a11b380e942b9252e6ebe44/docs/reference/README.md).
- **Supplied** counts 189 additional originals matched against project copies and guide archives during review. A file also found in Git counts only under Git. These include 130 matches from the original project materials and 59 more from the guide and review files. The register omits private storage locations.
- **Unlocated** counts 111 original hashes without matching bytes in those materials. These include 110 workflow files and a 19 November guide reconciliation (`5ad1419f17ca`). Together these three columns account for **580 original file identities**.
- **Text** counts 103 retrieved representations. These have a digest of the retrieved text only. For example, the EGR text `b8284a2689da` cannot verify the original PDF `48019f81488e`.

The occurrence column uses the family attached to each source location. The remaining columns count each digest under its canonical family. Five digests appear across family boundaries. For example, the January counterfactual also occurs inside the October companion.

| Inventory family | Occurrences | Distinct | Git | Supplied | Unlocated | Text |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `EGR_core_v1.2.2` | 12 | 2 | 1 | 0 | 0 | 1 |
| `EGR_strategic_brief` | 4 | 2 | 0 | 1 | 0 | 1 |
| `EGR_supplement` | 112 | 14 | 0 | 14 | 0 | 0 |
| `source_status_and_workflow` | 494 | 427 | 234 | 26 | 110 | 57 |
| `Russia_Ukraine_lineage` | 32 | 16 | 0 | 13 | 0 | 3 |
| `Hormuz_empirical_lineage` | 166 | 39 | 0 | 38 | 0 | 1 |
| `cross_conflict_geometry` | 12 | 6 | 0 | 6 | 0 | 0 |
| `geometry_research_programme` | 2 | 2 | 0 | 1 | 0 | 1 |
| `Brown_MacKay_finite_grid` | 8 | 4 | 0 | 4 | 0 | 0 |
| `GSCRD_master_history` | 2 | 2 | 0 | 1 | 0 | 1 |
| `original_paper_v0.1.3` | 2 | 2 | 0 | 1 | 0 | 1 |
| `MIDR_lineage` | 30 | 15 | 0 | 14 | 0 | 1 |
| `original_paper_v0.1.0` | 2 | 1 | 0 | 1 | 0 | 0 |
| `historical_domain_framing` | 3 | 3 | 0 | 1 | 0 | 2 |
| `Iran_January_counterfactual` | 2 | 2 | 0 | 1 | 0 | 1 |
| `original_paper_v0.1.6` | 2 | 2 | 0 | 1 | 0 | 1 |
| `original_paper_v0.1.7` | 2 | 2 | 0 | 1 | 0 | 1 |
| `original_paper_v0.1.8` | 8 | 3 | 2 | 0 | 0 | 1 |
| `Breaking_Persistence_lineage` | 56 | 26 | 0 | 25 | 0 | 1 |
| `PR113_release_workorders` | 25 | 21 | 17 | 3 | 0 | 1 |
| `application_upgrade_and_build` | 5 | 5 | 0 | 2 | 1 | 2 |
| `specialized_Weil_CCM` | 10 | 5 | 5 | 0 | 0 | 0 |
| `accepted_research_companion_v0.2.0` | 11 | 6 | 6 | 0 | 0 | 0 |
| `mathematical_closure_13_file_draft` | 26 | 13 | 13 | 0 | 0 | 0 |
| `mathematical_reference_guide_editions` | 130 | 63 | 2 | 35 | 0 | 26 |
| **Total** | **1,158** | **683** | **280** | **189** | **111** | **103** |

The [guide file comparison](guide-editions.csv) identifies all 37 original guide records. For example, two v0.9 PDFs share a filename and 71 pages but have digests `be3465f2a668` and `50870ed7cf6c`. The [guide history](GUIDE_HISTORY.md) compares their text and page renderings and the corresponding pairs for v0.9.2 and v1.0. A match in a rendering test leaves the distinct file identities intact.

## Reproduce the checks

From the repository root with Python 3.10 or later, run the [read-only checker](check_sources.py). It uses the standard library, reads the existing ZIP in memory and needs no private files.

```sh
python3 -B docs/archive/check_sources.py
python3 -B docs/archive/check_sources.py --find e2ffe6972155
```

The first command verifies 34 checkout files and compares `earlier_source_occurrences.json` with `earlier_paper_coverage.json` and `earlier_paper_coverage_summary.json`. Expect 25 families, 1,158 occurrences and 683 distinct records. The second reports the two MIDR occurrences of the first working paper. Search by SHA-256 prefix, exact title, family, `DOC-` content ID or `SRC-` occurrence ID. Each occurrence lists its canonical ID or alias target, family, ancestor digests and nested member names in outer-to-inner order. The separator `!/` marks an archive boundary.

To recover public locations, use a full Git clone and add `--history`. This checks the 43 public file revisions in the register, including nine superseded PDFs, and looks up the 280 public matches by content. It also checks each family row above. For example, the following prints the pinned link to the EGR paper and its aliases.

```sh
python3 -B docs/archive/check_sources.py --history --find 48019f81488e
```

The supplied counts come from the recorded file and container hashes and guide comparisons. The checker cannot independently replay private-file comparisons without those bytes. If a revision is missing, use a full clone. For a digest mismatch, compare the affected file with its pinned revision before citing it. The [claim register](CLAIMS.md) and [remaining review](EDITION_CHANGES.md#remaining-review) address mathematical correspondence separately.
