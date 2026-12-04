# A-01b: literal R1/R2 finite-provider composition

Base: actual merged PR #143 `70569629d99427e3dab4c7d737dbb02d37603e0d`. Master plan v1.2 §8 A-01. The predecessor pre-merge gate qualified 2,428 regressions, 23 declarations, five semantic negatives, 747 imports, 95 source records, six workflows and nine jobs. Actual post-merge observations are separate in the manifest.

## Actual reused providers and boundaries

* R1: `FiniteWorldInput`, `inducedMatrix`, `jointIndex`, checked ordered atom equality. All four source/matrix roles are distinct. A submitted stochastic matrix is not accepted merely because its dimensions match.
* Retention: `checkSurvivalTable`, complete table through the actual horizon, `baseline_value` of the realized model, including time zero. Retention for R is not the CQ-1 property for Q.
* CQ-1: `checkCQ1` and `checked_finite_constitutive_certificate`, same literal R, basin, complete B1, Q, point starts, eta, kappa and horizon; actual source held-fixed proofs remain separate from the constructed realized model.
* R2: `checkTransport`, `checked_transported_certificate`, separately measured baseline and intervention TV envelopes; require exact preceding CQ-1 check and same subject. No generic TV/W1 conversion and no claim of external causal identification.
* The four formal stages use the previously compiled `pipeline_sound` with actual external proof witnesses and local receipt checks. The numeric graph has seven nodes (four kernel roles, retention, CQ-1 and transport); its first four nodes are grouped as the formal matrix-binding stage.

## Independent staged implementation

The consumer calls the existing independent receipt checkers against reconstructed literal inputs, independently checks matrix-linked survival and comparison entries, and compares the embedded transport CQ-1 receipt byte-for-byte in the existing canonical representation to the already verified predecessor. Its source pin is a reference; no origin authentication follows. A failed local certificate, mismatched subject or incomplete dependency returns no whole-pipeline PASS. The exact ordered graph, 6 joint states, 3 actions, horizon 0..6, canonical rational inputs and 64-bit common denominator bound are a conservative staged subset, not a change to the released numeric scopes. Input/receipt sizes, structural depth and a shared deterministic work counter are bounded; this does not establish OS resource isolation.

The three-state hand-authored Lean fixture and exact numeric fixture give a baseline margin 1, two TV budgets 1/10, propagated persistence error 1/10, and transported finite margin 4/5. A second neutral four-joint-state fixture exercises the actual source emitter: it reuses `input_definition` from the existing provider (at most two entries per primitive dimension and explicitly recorded normalized infeasible extensions), reflects the literal supplied matrix entries and survival table entries and proves the complete composition on that source. Emitter horizon 1..6; emitted source remains NOT_EXECUTED until a pinned compiler run actually succeeds. The test driver reconstructs request and candidate receipt bytes, verifies them, generates source, records exact SHA-256 identities, compiles all declarations, and separately rejects a different matrix of identical dimensions while preserving the positive generated source.

## Qualification

Seven new Lean modules, 34 new static theorem targets and six reused targets, seven static negatives, ten generated declaration targets, one generated negative, 34 numeric test methods and two compiler-driver methods. Fresh CI is required; no local Lean/Python execution or full P0 census is asserted. The complete released successor application tree, old registry, old composition foundation and all protected workflows remain unchanged. The staged JSON schemas describe shape; runtime checkers enforce literal mathematical semantics. No new active profile or public CLI, no operational domain application, no installed-release qualification, no independent acceptance or authenticated proof receipt. A-01c R3–R5 and whole-run isolation remain pending; R6/R7 and A-09 retain their gates.
