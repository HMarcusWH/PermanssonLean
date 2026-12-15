# Permansson Regimes v2.1.0

**Marcus Hermansson. _Permansson Regimes: Structure, Intervention, and Computation Beyond Equilibrium_. Unified integration edition, version 2.1.0, 15 December 2026. Author preprint.**

This edition brings the complete 31-chapter v2.0.1 manuscript and its 16 technical appendices together with six integration chapters, a compatibility appendix and the updated 54-chapter reference guide. It presents the mathematics and the native application release scope in one versioned publication. Journal acceptance and independent scholarly certification are not asserted.

## Read and reproduce

| Artifact | Purpose |
| --- | --- |
| [Complete manuscript](Permansson_Regimes_v2.1.0.pdf) | The 37-chapter author preprint, including its integral appendices and editorial notes |
| [Complete reference guide](../../docs/reference/v2.1.0/Permansson_Reference_v2.1.0.pdf) | The retained 46-chapter reference and eight updated integration chapters |
| [Editable reference](../../docs/reference/v2.1.0/README.md) | Current installation and evidence guidance followed by the preserved historical body |
| [Source companion](Permansson_Publication_v2.1.0_Source_Companion.zip) | TeX, bibliography, guide Markdown, build tools, computations, indexes and actual reproduction records |
| [Publication manifest](publication_manifest.json) | Exact document bytes, build inputs, audits, numerical checks and evidence limits |
| [SHA-256 checksums](SHA256SUMS) | Identities of the PDFs, source companion and publication manifest |
| [Editorial changes](EDITORIAL_CHANGES.md) | The precise changes from the December candidate and the inherited material that remains unchanged |
| [Statement index](indices/statement_index.json) | All 165 numbered items, with exact text and hashes |
| [Source crosswalk](indices/source_crosswalk.json) | Printed source routes, module hashes and historical preservation checks |
| [BibTeX](CITATION.bib) | Edition-specific author-preprint citation |

## What the edition changes

Chapters 32-37 cover finite-law correspondence, observation histories, state-prefix properties, common-clock intervals, complete belief-policy laws, identified sets, real affine outer bounds and application evidence. The source notes distinguish the exact hypotheses of the Lean declarations from a broader finite paper argument. Proposition C35's complete-policy guarantee now explicitly states the observe-first rational model, nonempty action carrier and exact admissibility menus.

The 47 inherited chapter and appendix files and their 147 numbered items remain byte-identical to the reviewed v2.0.1 archive. The reference keeps the complete v1.1.1 body unchanged, including its historical command examples and execution records. New front matter identifies the associated native application release **0.3.0**, the `permansson-native` interface and the distinction between current scope and earlier 0.2.0 observations. The interfaces comprise 20 unified profiles, 30 profile/mode pairs and 47 literal examples alongside the retained 26-profile numerical interface; these are overlapping counts.

The original [v2.0.1 edition](../v2.0.1/README.md), [December candidate](../next-edition-candidate/README.md) and [v1.1.1 reference](../../docs/reference/Permansson_Mathematical_Reference_Guide_v1.1.1.md) retain their original identities. Their own statements about review and deployment remain historical.

## Reproduction from a full checkout

Use the pinned repository source for any source or theorem audit. The mathematical implementation linked from the integration chapters is the actual merged baseline `80a093c892fbaca2f6f4e3fbd479c52ea95af561`; the edition's crosswalk records file hashes. The publication's final delivery commit is recorded separately by Git and release metadata, avoiding a document that claims to contain its own future commit hash.

First check the generated literal indexes without rewriting them:

```bash
python3 paper2/v2.1.0/build_index.py
```

Then reproduce both PDFs twice in new output directories:

```bash
python3 paper2/v2.1.0/build_publication.py --output /tmp/permansson-publication-v2.1.0
```

This requires Pandoc, latexmk, pdfLaTeX, XeLaTeX, Latin Modern and DejaVu fonts. The builder fixes `SOURCE_DATE_EPOCH=1797336000`, checks source stability during each attempt and compares the two actual PDF digests. It exits unsuccessfully if the PDF bytes differ. The resulting build receipt names commands, source inputs and output identities. Reproduction establishes equality in the recorded environment; it does not assert byte equality across every TeX version or operating system.

A minimal TeX installation may contain the engines and packages but lack generated format/map indexes. The included helper reconstructs local support solely from installed sources and fonts, without changing the system configuration:

```bash
python3 paper2/v2.1.0/bootstrap_tex_support.py --output /tmp/permansson-tex-support-v2.1.0
python3 paper2/v2.1.0/build_publication.py \
  --output /tmp/permansson-publication-v2.1.0-supported \
  --tex-support-dir /tmp/permansson-tex-support-v2.1.0
```

The source companion retains this directory layout, so the PDF builder also works from its extracted root. Full source-catalog revalidation additionally requires the full repository, the historical manuscript archive and the indexed Lean files. The companion alone is a document source package, not the complete formal library or a compiler cache.

The four scripts in `computations/` reproduce their exact arithmetic examples. Run copies in a fresh temporary directory because three scripts write their result files. Their preserved executions appear in [the numerical record](validation/numerical_results.json). These calculations do not execute Lean or identify empirical models.

## Maintaining this edition

Change editable source first. If mathematical or guide inputs change, run `build_index.py --write`, then rebuild and inspect the resulting documents. `audit_pdf.py` renders every page, checks font embedding, physical-page overflow and internal-link validity. It records external URL syntax without claiming to have verified every remote page. A visual review records exactly which generated images were inspected.

```bash
python3 paper2/v2.1.0/audit_pdf.py \
  paper2/v2.1.0/Permansson_Regimes_v2.1.0.pdf \
  --output /tmp/permansson-manuscript-v2.1.0-audit
python3 paper2/v2.1.0/update_manifest.py
python3 paper2/v2.1.0/package_publication.py --check
```

`update_manifest.py` is read-only unless explicitly passed `--write`. It rejects stale document inputs, mismatched build/audit identities and inconsistent review records. `package_publication.py --check` checks the existing source companion and checksum set; `--write` is the explicit maintenance operation after all relevant evidence has been refreshed. A GitHub release is a separate delivery action. These scripts do not create an approval, execute the application or claim an independent review.

## Evidence and remaining work

The literal index contains 165 items: 51 theorems, 51 propositions, 16 lemmas, six corollaries, 17 definitions, 21 examples, two counterexamples and one construction. This count does not mean that each item has an independently certified equivalence to a Lean declaration. The source crosswalk has 551 printed routes and 928 core/research module entries; those are inventories with explicit source identities.

The [historical case ledger](../../docs/paper2/RESIDUAL_STATUS.md) retains 15 `PENDING`, 30 `PARTIAL_SCOPE` and 11 `SOURCE_PRESENT_REVIEW_PENDING` dispositions. The existing literature ledger retains nine targeted statement comparisons and 422 open rows. Publication does not transform these rows into acceptance decisions. The new [editorial change record](EDITORIAL_CHANGES.md) is a source/prose review of stated scope, not an independent scholarly sign-off.

The native application release has its own supported platform, installed-artifact checks and exact release assets. Experimental aggregate external-provider admission, the full interoperability portfolio and independent historical certification remain separate work. The publication documents their limits while allowing the completed native scope to be used and reviewed.
