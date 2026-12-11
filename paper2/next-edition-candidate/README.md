# Permansson unified integration edition candidate

This complete review manuscript retains the 31 chapters and 16 technical appendices of version 2.0.1 and integrates six new chapters plus the compatibility appendix. The source includes all 147 historical numbered items and 16 new definitions, propositions, examples or counterexamples. These item counts are not counts of new theorems. The original published directory remains unchanged.

The full reference guide is in `docs/reference/next-edition-candidate/README.md`: 46 retained chapters plus G01-G08. Historical execution and review paragraphs in the retained body keep their original dated meanings. No new source or platform is promoted by inclusion in the manuscript.

## Reproduction

From the repository root:

```bash
python3 -m verification.research.novelty_catalog_v2 --write
python3 -m verification.research.next_edition_concordance --write
python3 -m unittest verification.research.test_historical_case_dossier_v2 verification.research.test_novelty_catalog_integrity_v2 verification.research.test_next_edition_concordance -v
python3 paper2/next-edition-candidate/computations/unified_exact.py
```

On an installed TeX distribution, build this directory with `latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex`. The candidate validation uses two clean output directories and a fixed `SOURCE_DATE_EPOCH`. The build report names the actual toolchain, exact PDF digests and any rendering limitation. The old three exact computation scripts remain available under `computations/` and are rerun in a separate temporary directory.

To reproduce both complete PDFs twice from the repository root, use:

```bash
python3 paper2/next-edition-candidate/build_publication.py --output /tmp/permansson-publication-replay
```

The build requires Pandoc, latexmk, pdfLaTeX, XeLaTeX, Latin Modern and DejaVu fonts. Every attempt uses a new directory and checks that its source inputs stayed unchanged. The guide's Lua filter only makes literal code and path characters breakable for layout; it preserves the retained Markdown. On a host lacking TeX format/map indexes, the optional `--tex-support-dir` points to separately bootstrapped local formats and a font map. The actual build receipt records whether such support was used. `audit_pdf.py` renders every page using PyMuPDF and Pillow, checks embedded fonts, page boundaries and link destinations, and records page hashes. It deliberately does not manufacture visual or mathematical review.

The source crosswalk identifies every manuscript source route and all source modules by digest. It does not certify semantic equivalence, current kernel execution or independent acceptance. Those are separate records in the unified integration evidence. Refresh generated catalogs after a source change and before final qualification.

## Review boundaries

The manuscript explains actual finite-law correspondence, checked history refinement, state-prefix properties and their marked-record limit, full-domain common-clock interval margins, complete belief-policy laws, finite compatible-model bounds, and the optional affine real-polytope scope. Native external execution remains disabled on a platform lacking the required aggregate enforcement. Original case status, provider rights, publication authority and scholarly novelty are not inferred from parser or build success.
## Frozen candidate artifacts and evidence

The complete rendered manuscript and guide are included beside their sources. `research/post_v201/unified_integration/publication_candidate.v2.json` binds both PDFs, the exact source inputs, two clean builds per document, preserved originals, generated catalogs, page/font/link checks, layout inspection scope, and four neutral numerical replays. The `validation/` directory retains the build receipts, compressed logs, page hashes, numerical outputs and focused-test log.

After a source-only correction outside the rendered document inputs, regenerate both catalogs with the commands above, then refresh and validate their publication bindings:

```bash
python3 paper2/next-edition-candidate/update_manifest.py --write
python3 paper2/next-edition-candidate/update_manifest.py
```

This command rejects a changed rendered input or mismatched PDF. A document-body change requires new clean builds and page inspection. The recorded byte identity applies to the actual build environment; it does not assert identical bytes on every TeX version or operating system. All publication and independent-acceptance flags remain false.
