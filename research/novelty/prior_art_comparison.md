# Primary-source comparison for the unified candidate

This is a statement-level comparison record with explicit open entries. It contains no accepted priority claims. The catalog preserves 147 numbered manuscript items (including 51 theorems, 40 propositions, 16 lemmas, 6 corollaries, 15 definitions, 17 examples, one counterexample and one construction), 24 formal-core interpretations, the separate 56 case/claim entries, 18 new manuscript items in their own namespace, and 186 candidate source declarations. The 18 additions comprise 11 propositions, four examples, two definitions and one counterexample. Source declarations are lexical entries until a separately authenticated kernel type receipt is attached.

## Comparisons actually supported by inspected primary passages

| Comparison | Primary passage | Common structure | Boundary in this candidate |
|---|---|---|---|
| Intervention-preserving representation | Rubenstein et al., *Causal Consistency of Structural Equation Models*, Definition 3, Lemma 5, Theorem 6; Beckers and Halpern, *Abstracting Causal Models*, Definitions 3.5/3.7/3.13/3.15 | Distributions for all admitted interventions commute with the representation map. | Permansson additionally fixes canonical path-law transport, property, comparison domain, regime and grounding gates. The SCM and kernel model categories differ. No exact equivalence or novelty verdict is asserted. |
| Belief reduction and control | Feinberg, Kasyanov and Zgurovsky, arXiv1401.2168v2 retrieved author draft, Section 3, Theorems 3.1/3.6/3.7 and 2022 author draft, Theorems 6.1/6.2 | Conditional belief state and the reduced fully observed decision problem under kernel and cost assumptions. | Chapter 18 permits real transition and observation weights on finite spaces. The application receipts require rational input rows and check chronological laws and complete policy-tree legality. Weak or semi-uniform Feller results have different continuity and compactness premises. The exact alpha-envelope still needs its separate classical comparison. |
| Explicit assumption/guarantee contracts | Benveniste et al., *Contracts for System Design*, Section 2.1, equation (2.1) | Each guarantee retains the assumptions under which it is owed; composition must make those assumptions explicit. | The candidate adds request/receipt/proof-execution identities and arithmetic checker bindings. The architecture comparison does not certify those implementations. |

The raw primary PDFs are not redistributed. Their URLs and retrieved byte digests are recorded in [the literature register](literature_register.v2.json). The exact literal statement, classification and comparison source set for every entry appear in [the theorem crosswalk](theorem_crosswalk.v2.json). Nine retained entries receive these targeted comparisons. Other rows state an explicit outstanding statement-specific comparison; counts are not used to conceal that work.

## Historical reconciliations

The catalogue retains five earlier-edition comparison gaps and three incomplete guide reconciliations as eight open rows, with precise source families and clause references. The separate completion-interval wording clarification remains preserved rather than treated as a general distance theorem. Availability of v0.1.3, v0.1.6 or v0.1.7 files does not establish an exhaustive comparison of their complete hypotheses, examples and exclusions. These outstanding semantic reviews are not replaced by parser success.

### Chapter 27 uses a variant of the stochastic witness

The [earlier Theorem 7.3](../../paper/Permansson_Regimes_Strategic_Dynamics_Beyond_Equilibrium_v0.1.8_SUBMISSION_FINAL_2026-09-23.tex)
sets the action to 1 and takes the limsup of time-averaged expected world coordinates.
The [retained example in §27.2](../../paper2/next-edition-candidate/sections/C27.tex)
sets the action to 0 and measures the probability of world 1 after the first transition.

| Protocol | Baseline in B | Treated value in B | Absolute change in A | Absolute change in B |
| --- | ---: | ---: | ---: | ---: |
| Theorem 7.3 | 1/2 | 1 | 0 | 1/2 |
| Chapter 27 variant | 1/2 | 0 | 0 | 1/2 |

In A the world ignores the action. In B it copies the action, so the two
protocols move the outcome in opposite directions. Each establishes the
existence of a separation with the same absolute gap. A literal reproduction
must preserve both the intervention and the property map. Include this
clarification with the retained chapter at editorial review. The historical
texts and independent review dispositions remain unchanged.

## Update procedure

Run `python3 -B -m verification.research.novelty_catalog_v2 --write` after source and editorial changes but **before committing and freezing the candidate**. Then run its integrity tests and the next-edition concordance checks, review the generated changes, and commit the complete selection. Follow the [refresh and freeze order](../../docs/operations/UNIFIED_INTEGRATION_HANDOFF.md#refresh-and-freeze-the-source). Once a head is frozen, retain observations externally; another tracked catalogue or document change requires a new head and freeze. Any source, literal statement, primary-source identity or comparison change invalidates the corresponding bindings. New targeted comparisons require reading the complete relevant primary text and recording precise assumption/conclusion differences. Independent scholarly review remains separate.
