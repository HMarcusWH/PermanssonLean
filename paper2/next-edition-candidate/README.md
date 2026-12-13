# Permansson unified integration edition candidate

[Manuscript PDF](Permansson_Unified_Integration_Manuscript_Candidate_2026-12-09.pdf) · [Reference PDF](../../docs/reference/next-edition-candidate/Permansson_Unified_Integration_Reference_Candidate_2026-12-09.pdf) · [Chapter and example map](../../docs/UNIFIED_INTEGRATION.md) · [Editorial corrections](../../docs/paper2/CANDIDATE_CORRECTIONS.md) · [Semantic review](../../docs/operations/PUBLICATION_SEMANTIC_REVIEW_V2.md) · [Replay handoff](../../docs/operations/UNIFIED_INTEGRATION_HANDOFF.md) · [Reviewed v2.0.1](../README.md)

This review candidate retains the 31 chapters and 16 technical appendices of
v2.0.1 and adds six chapters and a [compatibility appendix](appendices/compatibility.tex).
The [statement index](indices/statement_index.json) records **165 numbered items**.
The 147 retained items are joined by 11 propositions, four examples, two
definitions and one counterexample. The [source crosswalk](indices/source_crosswalk.json)
records the 18 additions separately. The reviewed edition remains unchanged.

The [full reference](../../docs/reference/next-edition-candidate/README.md)
retains 46 chapters and adds [G01–G08](../../docs/reference/next-edition-candidate/unified_volume.md).
Execution and review records from the original chapters apply to their dated
sources. Read the [publication manifest](../../research/post_v201/unified_integration/publication_candidate.v2.json)
for the candidate's PDF hashes and outstanding decisions.

## Follow a claim into evidence

Read the chapter or guide example, then its pinned primary source and the [candidate crosswalk](indices/source_crosswalk.json). The crosswalk binds source identity; it does not report current kernel execution. Compare the [semantic-review supplement](../../docs/operations/PUBLICATION_SEMANTIC_REVIEW_V2.md) and [correction index](../../docs/paper2/CANDIDATE_CORRECTIONS.md) before treating a paper statement as the literal type of a cited declaration. C33/G04 distinguish normalized formal scores from the finite signed-score paper argument; the guide's opening notes correct the retained D06.4 parameter description.

Use the [application example guide](../../apps/permansson/application-successor/docs/UNIFIED_INTEGRATION_V2.md) for executable requests, the [source and replay order](../../docs/operations/UNIFIED_INTEGRATION_HANDOFF.md#source-identities-and-replay-order) for a new committed replay, and the [edition-scoped residual map](../../docs/paper2/RESIDUAL_STATUS.md) for remaining mathematical and historical review obligations. The [December documentation review](../../docs/DOCUMENTATION_REVIEW_2026-12-13.md) records the documentation audit separately from the detached execution evidence.

## Reproduction

From a full checkout, run these read-only checks from the repository root
with Python 3.13 and OpenSSL available. Maintainers refreshing the generated
catalogs after source changes should follow the [source refresh procedure](../../docs/operations/UNIFIED_INTEGRATION_HANDOFF.md#refresh-and-freeze-the-source).

```bash
python3 -m verification.research.novelty_catalog_v2
python3 -m verification.research.next_edition_concordance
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

## Rendered candidate artifacts and evidence

The complete rendered manuscript and guide are included beside their sources. `research/post_v201/unified_integration/publication_candidate.v2.json` binds both PDFs, the exact source inputs, two clean builds per document, preserved originals, generated catalogs, page/font/link checks, layout inspection scope, and four neutral numerical replays. The `validation/` directory retains the build receipts, compressed logs, page hashes, numerical outputs and focused-test log.

After a source-only correction outside the rendered document inputs, regenerate both catalogs using the linked source refresh procedure, then refresh and validate their publication bindings:

```bash
python3 paper2/next-edition-candidate/update_manifest.py --write
python3 paper2/next-edition-candidate/update_manifest.py
```

This command rejects a changed rendered input or mismatched PDF. A document-body change requires new clean builds and page inspection. Finish rendered-source changes, regenerate catalogs, build and inspect the PDFs, and refresh publication bindings before freezing the source commit for the detached replay. A later source change invalidates the relevant exact-source replay and must be rechecked. The recorded byte identity applies to the actual build environment; it does not assert identical bytes on every TeX version or operating system. All publication and independent-acceptance flags remain false.
