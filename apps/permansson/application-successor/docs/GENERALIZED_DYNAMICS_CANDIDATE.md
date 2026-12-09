# Generalized dynamics candidate

Run a versioned request with `python -m permansson_app.generalized_candidate REQUEST OUTPUT`. To verify an existing receipt, supply `--verify RECEIPT` and a fresh output path. The module uses the installed package and the same Linux single-worker limits as the fixed benchmark candidate. The existing released registry has separate entry points.

| Capability | Mode | Result |
|---|---|---|
| `equilibrium_transport` | `exact` | Original-unit best-response regret and a finite prefix margin lower bound over all declared comparison starts |
| `history_quotient` | `exact` | Marked continuation-law signatures and a checked stable labeled partition |
| `ct_uniformization` | `interval` | Rational enclosures for the stated series or conditional budget expression. An interval crossing the threshold is unresolved |
| `identified_model_set` | `exact` or `conditional` | Effect bounds over every compatible model and start. Count evidence carries the sampling and timing assumptions in its result |

`EquilibriumTransportReceipt` interprets rational action, physical and update rows as kernels and translates half-L1 checks into primitive error bounds. The R6 receiving theorem uses two separately checked transport legs. In the exact runtime profile the game is a common two-player bimatrix game across states, each action is feasible, and a strategic intervention can replace the action law. The structural world may differ between the reference and approximation. Both action lists and the corresponding product law are checked in row-player then column-player order.

The worker confirms the numerical receipt. Receiving Lean compilation, proof origin, subject identification, independent review and publication have separate evidence requirements. Each receipt reports its mode and nine evidence dimensions. The candidate grants no production activation.

For a runnable example after installing the wheel, copy the resource with `python -c 'from importlib.resources import files; print(files("permansson_app").joinpath("data/generalized_r6.v1.json").read_text())' > request.json`. The same directory contains `generalized_ct_endpoint.v1.json` and `generalized_history.v1.json`.

To replay a selected receiving proof, run `python -m permansson_app.proof.generalized REQUEST RECEIPT Instance.lean`. From the matching research checkout, run `lake build PermanssonResearch` followed by `lake env lean /absolute/path/to/Instance.lean`. The R6 declaration bounds the original margin, the binary deterministic one-tick history profile verifies each marked probability, and the R7 endpoint declaration encloses a finite marginal score. The source generator checks the entire numerical receipt before emitting a declaration. Other history profiles, killed paths, conditional budgets and identified sets have their own stated evidence scopes.
