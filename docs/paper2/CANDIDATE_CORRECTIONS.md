# Candidate editorial corrections and source-scope notes

[Publication candidate](../../paper2/next-edition-candidate/README.md) · [Candidate guide](../reference/next-edition-candidate/README.md) · [Semantic review](../operations/PUBLICATION_SEMANTIC_REVIEW_V2.md) · [Reviewed v2.0.1 corrections](COMPATIBILITY_AND_CORRECTIONS.md)

This index covers the editorial notes written around the retained v2.0.1 manuscript and v1.1.1 guide in the December candidate. It is separate from the reviewed edition's 58-item correction register. The original guide, the 31 inherited chapter files and the 16 inherited appendix files retain their exact bytes. The candidate assembly, its new chapters and its opening guide notes carry the clarifications below.

The candidate retains **147 numbered items** and adds **18**, for **165** in its [statement index](../../paper2/next-edition-candidate/indices/statement_index.json). A source-scope clarification can change surrounding prose without changing a numbered statement. Source correspondence, paper arguments, executed proofs and independent acceptance remain separate records.

## Notes already written around the retained manuscript

The [candidate assembly source](../../paper2/next-edition-candidate/main.tex) contains these notes at the indicated locations. Its opening reading index links to their actual PDF pages; the labels below are stable TeX destinations.

| Retained location | Editorial clarification | Candidate destination |
|---|---|---|
| C04, finite persistence and quasi-regime | The historical quasi-regime term also excludes Exact GR; `IsQuasiRegime` alone records finite persistence. The two-cycle illustrates why the distinction matters. | `corr:quasi` |
| C06, threshold game | The comparison uses total material scale, with a stated value at zero; a constant scale would change the rate. | `corr:scale` |
| C10, zero-error switch | Almost-sure occupation convergence and in-probability convergence have different conclusions even when entry and retention are almost sure. | `corr:zero-error` |
| C18, finite beliefs | A finite model may have real weights. Exact application receipts require rational rows separately. | `corr:belief-weights` |
| C21, stationary control | Rational enumeration requires rational controlled rows; a finite policy set by itself only supplies attainment. | `corr:control-arithmetic` |
| C22, commitment example | Condition in chronological order when later parameters depend on earlier survival; retain the finite game's rational data hypotheses. | `corr:commitment` |
| C24, legal fibres | Choosing a least legal action requires a linear order, beyond nonempty legal menus. | `corr:legal-choice` |
| C27, deterministic two-cycle | Equal diagonal observations do not identify whether the strategy reads the strategic or world coordinate after intervention. | `corr:two-cycle` |
| C27, Bernoulli factorization | The retained one-step action-zero variant and the earlier action-one long-run protocol have different properties and opposite signed effects. | `corr:bernoulli` |
| C28, Brown–MacKay calculation | The exact trigger pair and gap belong to the stated grid and response convention. | `corr:bm-grid` |
| Appendix D, response calculation | Supply the specific eventual-retention path property in addition to the baseline model and region. | `corr:response-property` |
| Appendix E, quantization | Both quantized laws use one finite image; their supports need not be equal. | `corr:quantizer` |
| Appendix G, output transport | Each target score must be measurable on its own output space; path-score measurability alone is insufficient. | `corr:measurability` |
| Appendix H, cell assignment | Require measurable assignment into the finite index set, including when centers repeat. | `corr:cells` |

### C27 is already explained in the candidate

The note immediately following C27 supplies the historical finite-average and limsup calculation. In model B, the earlier action-one protocol moves the property from one half to one, with signed change `+1/2`. The retained action-zero one-step variant moves it from one half to zero, with signed change `-1/2`. Both give absolute effect zero in A and one half in B. The deterministic formal witness uses a separate survival property. The [candidate guide's opening notes](../reference/next-edition-candidate/README.md#editorial-notes-for-the-retained-reference) and [semantic-review supplement](../operations/PUBLICATION_SEMANTIC_REVIEW_V2.md) keep these routes distinct. No new rewrite of the inherited C27 body is required.

## C33 and G04: normalized formal scores and a finite signed-score argument

[Candidate C33](../../paper2/next-edition-candidate/sections/C33.tex) states the finite-prefix atom identity and its finite rational-score consequence. The cited [`actual_value` and `actual_effect` source](https://github.com/HMarcusWH/PermanssonLean/blob/77e990cdd780df9a717ce207e7ad2ea90fe3c610/PermanssonResearch/Composition/FiniteMarkedPathPortV2.lean) requires explicit `0 ≤ f` and `f ≤ 1` hypotheses. Its R6 receiving port therefore remains a normalized `[0,1]` interface.

The arbitrary finite signed-score consequence is a paper argument: express the score as a finite linear combination of singleton indicators, apply the atom formula, and use integrability and linearity of the finite sum. C33's source note and [G04](../reference/next-edition-candidate/unified_volume.md#g04-equilibrium-approximations-and-actual-finite-path-properties) now state that distinction. They do not claim a broader Lean declaration or expand the receiver contract. The numbered proposition is unchanged; the [semantic-review record](../operations/PUBLICATION_SEMANTIC_REVIEW_V2.md) binds the actual revised prose inputs.

## D06.4: eta is a failure tolerance

The preserved guide calls `eta` a “positive margin parameter” in D06.4. The [CQ1 contract](../../apps/permansson/application-successor/docs/NUMERIC_CQ1.md), [engine](https://github.com/HMarcusWH/PermanssonLean/blob/77e990cdd780df9a717ce207e7ad2ea90fe3c610/apps/permansson/application-successor/src/permansson_app/engines/cq1.py) and [independent checker](https://github.com/HMarcusWH/PermanssonLean/blob/77e990cdd780df9a717ce207e7ad2ea90fe3c610/apps/permansson/application-successor/src/permansson_app/receipts/cq1.py) give it a different role: `eta` is the finite-persistence failure tolerance in `[0,1]`, used in `min_survival >= 1 - eta`. The computed uniform absolute comparison margin `kappa` is checked separately for strict positivity.

Read this correction with the [preserved reference wrapper](../reference/README.md#editorial-note-for-d064) and the [candidate guide's opening notes](../reference/next-edition-candidate/README.md#editorial-notes-for-the-retained-reference). The original body remains unchanged, and the correction introduces no executable contract change.

## Evidence and maintenance

Candidate source citations identify implementation files at commit `77e990cdd780df9a717ce207e7ad2ea90fe3c610`; the generated [manuscript crosswalk](../../paper2/next-edition-candidate/indices/source_crosswalk.json) and [guide catalog](../reference/next-edition-candidate/source_catalog.json) bind exact candidate file bytes. A catalog entry is source identity, not current compiler execution. The [semantic-review supplement](../operations/PUBLICATION_SEMANTIC_REVIEW_V2.md), [publication evidence](../../research/post_v201/unified_integration/publication_candidate.v2.json) and [replay handoff](../operations/UNIFIED_INTEGRATION_HANDOFF.md) govern those distinct checks and their order.

Edits to rendered inputs require new clean builds, PDF audits and actual layout inspection before publication bindings are refreshed. Original case dispositions, novelty-comparison states and publication approval change only through their own evidence processes; this index changes none of them.
