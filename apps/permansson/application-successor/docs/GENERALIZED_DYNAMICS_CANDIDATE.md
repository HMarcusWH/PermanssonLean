# Generalized dynamics candidate

This is the earlier generalized request/receipt API. For the December
catalogue and complete receiving routes, start with the
[V2 source or development-wheel setup](UNIFIED_INTEGRATION_V2.md#set-up-the-selected-source-or-installed-candidate)
and [47-case runner](UNIFIED_INTEGRATION_V2.md#list-or-replay-the-packaged-examples).
The November 0.2.0 release wheel predates these modules. The generalized and
V2 envelopes have distinct formats; select the matching API.

Run a versioned request with `python -m permansson_app.generalized_candidate REQUEST OUTPUT`. To verify an existing receipt, supply `--verify RECEIPT` and a fresh output path. The module uses the installed package and the same Linux single-worker limits as the fixed benchmark candidate. The existing released registry has separate entry points.

| Capability | Mode | Result |
|---|---|---|
| `equilibrium_transport` | `exact` | Original-unit best-response regret and a finite prefix margin lower bound over all declared comparison starts |
| `history_quotient` | `exact` | Marked continuation-law signatures and a checked stable labeled partition |
| `ct_uniformization` | `interval` | Rational enclosures for the stated series or conditional budget expression. An interval crossing the threshold is unresolved |
| `identified_model_set` | `exact` or `conditional` | Effect bounds over every compatible model and start. Count evidence carries the sampling and timing assumptions in its result |
| `theorem_evidence` | `evidence_only` | Match a registered theorem name to its exact UTF-8 module source. The result identifies the source reference and its assumptions |

`EquilibriumTransportReceipt` interprets rational action, physical and update rows as kernels and translates half-L1 checks into primitive error bounds. The R6 receiving theorem uses two separately checked transport legs. In the exact runtime profile the game is a common two-player bimatrix game across states, each action is feasible, and a strategic intervention can replace the action law. The structural world may differ between the reference and approximation. Both action lists and the corresponding product law are checked in row-player then column-player order.

The worker confirms the numerical receipt. Receiving Lean compilation, proof origin, subject identification, independent review and publication have separate evidence requirements. Each receipt reports its mode and nine evidence dimensions. The candidate grants no production activation.

For a runnable example after installing the selected research source or its
exact development wheel, copy the resource to a fresh working directory with
`python -c 'from importlib.resources import files; print(files("permansson_app").joinpath("data/generalized_r6.v1.json").read_text())' > request.json`.
The same package directory contains `generalized_ct_endpoint.v1.json` and
`generalized_history.v1.json`. Record the source commit/tree or installed
artifact hash; package metadata alone does not identify the selected source.

To replay a selected receiving proof, run `python -m permansson_app.proof.generalized REQUEST RECEIPT Instance.lean`. From the matching research checkout, run `lake build PermanssonResearch` followed by `lake env lean /absolute/path/to/Instance.lean`. The R6 declaration bounds the original margin, the binary deterministic one-tick history profile verifies each marked probability, and the R7 endpoint declaration encloses a finite marginal score. The source generator checks the entire numerical receipt before emitting a declaration. The killed-path profile reifies a typed point-start world and the through-time event. The conditional two-leg margin profile records the original signed gap and requires actual comparison laws matching both budgets before it transfers a lower bound. Larger history profiles and identified sets use their stated evidence routes.

The local research receiver compiles the reconstructed source and audits the exact declarations. Run `python verification/research/next_integration_replay.py REQUEST RECEIPT EXECUTION.json --head COMMIT --tree TREE` from the pinned clean checkout. The command records the Git tree, dependency revisions, compiler version, receipt bytes, generated source, log digests and transitive axiom lists. Independently authenticated proof origin uses the existing signed-evidence receiver.

An evidence-only request carries `{"declaration": "...", "source_text": "..."}` as its subject. The packaged resource `data/generalized_theorems.v1.json` identifies the module to read for each supported declaration. A source reference can be verified without a compiler. An instance proof requires the separate receiving command.

Return to the [guide index](README.md), or follow the
[current replay handoff](https://github.com/HMarcusWH/PermanssonLean/blob/main/docs/operations/UNIFIED_INTEGRATION_HANDOFF.md)
for source and installed qualification beyond this individual API.
