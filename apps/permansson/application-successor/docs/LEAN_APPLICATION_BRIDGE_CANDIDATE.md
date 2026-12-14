# Lean ApplicationBridge — finite α/P/U and observation-first receipt (candidate)

[Guide index](README.md) · [Capability table](CAPABILITY_SCOPES.md) · [Evidence fields](EVIDENCE_AND_RECEIPTS.md)

**Status:** Developed in PR #115; not an accepted scientific/Lean receipt
and not a release claim. This page describes the first two bridge modules
(`FiniteWorldInput`, `BeliefReceipt`) and the numeric-family candidate CLI. All 24
bridge families and their live replays are listed in
[`ACCEPTANCE_STATUS.md`](ACCEPTANCE_STATUS.md) and
[`CAPABILITY_SCOPES.md`](CAPABILITY_SCOPES.md). Application candidate metadata keeps
`lean_status=NOT_EXECUTED` and numeric scientific reports keep
`scientific_claims_verified=false`, because
these numeric-family commands do not run or authenticate the compiler. The
[V2 guide](UNIFIED_INTEGRATION_V2.md#receiving-modules) describes the separate
December receiving interfaces.

## Mathematical scope

- `PermanssonResearch/ApplicationBridge/FiniteWorldInput.lean` represents
  finite rational α(a|s,x), P(x'|s,x,a), U(s'|s,x,a,x') with independent
  positivity and row-sum certificates and the state-specific feasibility
  predicate. It proves nonnegativity and normalization of the full induced
  joint row and creates a genuine Markov kernel with matching one-step atoms.
- All three primitive rows are formally total. On **infeasible actions**, any
  P/U entries are normalized completion rows rather than source-identified
  transition data. α must have zero mass on those actions. A downstream
  observed-policy certificate must prove common-menu feasibility at all
  positive-posterior hidden states; arbitrary completed rows are not legal
  controls.
- `PermanssonResearch/ApplicationBridge/BeliefReceipt.lean` uses the actual
  successor chronology: **current-state observation → observation-dependent
  control → P world transition → U strategic update**. It proves observation
  normalization, Bayes cancellation including zero-probability branches,
  posterior-forward-value equality and normalized controlled successors. The
  controller is represented as `Fin no → Fin na`; no hidden joint state is
  passed into its action selector. `LegalObservedChoice` additionally requires
  common feasibility on all reachable positive-posterior states.
- The existing `ReverseSolver.Belief` library uses the *different* chronology
  action → transition → observation. No unproved equivalence between these
  models is introduced. `BeliefTreeReceipt.lean` instead constructs an
  explicit Research model with a one-step time shift (identity transition at
  time 0, reflected α/P/U rows afterwards) and states its theorems for that
  model's chronological law; see [BELIEF_LEAN_BRIDGE.md](BELIEF_LEAN_BRIDGE.md).

## Proof boundaries

These are **universal Lean-level algebraic theorems conditioned on typed,
proved source premises**, not evidence that a supplied JSON request has been
faithfully parsed and compiled. They do not establish a general multistage
policy-tree optimality theorem, complete intervention admissibility, the
original-regime predicates, global PR/GR constitution, empirical identification,
independent mathematical CERT or an authorized application release.

During the original PR #115 development of these first two bridge modules,
the frozen `PermanssonLean/` implementation, previously accepted artifacts,
paper version, then-active 25 workflow definitions and Lean toolchain pin
were unchanged. Those Lean additions were under a new `PermanssonResearch`
submodule and its explicit root imports. The current 26-workflow inventory,
including the separately added application release workflow, is described in
the [owner-engineering archive successor contract v2](https://github.com/HMarcusWH/PermanssonLean/blob/09c4341c22dfb22c750bfb02d4eaa4486782b77d/docs/operations/ARCHIVE_SUCCESSOR_CONTRACT_V2.md).
The pinned toolchain is Lean
v4.34.0 with mathlib v4.34.0 (see `lean-toolchain` and `lakefile.toml`).

<a id="one-cli-for-every-family"></a>

## One CLI for the numeric bridge families

`permansson-app lean-emit` and `permansson-app lean-recheck` dispatch to the
emitter and the byte/semantic recheck of each family
(`proof/lean_candidates.py`): `finite-world` (model only), `lp`, every family
of `proof/control_source_check.FAMILIES`, and `exit`, which also takes
`--region`. Neither command runs Lean, and both keep
`lean_status=NOT_EXECUTED`.

```bash
permansson-app lean-emit --family private-stage request.json receipt.json --output cand
permansson-app lean-recheck --family private-stage request.json receipt.json --candidate cand
lake env lean cand/ReifiedPrivateStage.lean   # from the repository root, pinned toolchain
```

## Evidence status

Done for bounded instances:

1. `lake build PermanssonResearch` builds every bridge module at the PR
   head. Exact-head Research Lean CI also runs the research axiom audit and
   the no-placeholder and root-import gates. Local Python tests are not a
   substitute.
2. Externally supplied rational inputs are reified **as Lean constants**:
   α/P/U rows, observation matrices, priors, legal action supports, policies,
   payoff tables and certificates. `lean-recheck` binds the candidate bytes to
   the original request and receipt bytes.
3. Instance-specific theorems are emitted and replayed with a transitive
   axiom audit (`verification/research/test_application_*_live_lean.py`).
4. Single-line semantic mutations must fail at the family's targeted proof
   obligation: a reflected-input structure proof or an instance theorem,
   under the [documented diagnostic requirements](NATIVE_PROOF_REPLAY.md#what-a-passing-compile-shows).

The numeric-family commands do not produce authenticated compiler receipts
that would allow an individual output to report `lean_status=VERIFIED`.
Independent review of the bridges remains separate. These commands do not
promote their output; later selected evidence consumers have their own
[documented subject and authority contracts](EVIDENCE_AND_RECEIPTS.md#v2-request-receipt-and-example-summary).

The archive-reproducibility repair (pull request #116, owner-engineering
archive successor contract v1) was a separate trust-profile matter; current
policy v2 includes the later release workflow. Neither that policy nor a
bridge replay supplies independent review. No workflow changes or bypasses
are part of this bridge.

## Research-only equilibrium receipt bridge

The research source tree additionally contains `EquilibriumReceipt`, introduced
in PR #132 for exact rational approximate-equilibrium verification. Its Lean
correspondence results connect checked bimatrix profiles to real mixed-deviation
bounds and checked finite discounted-game receipts to continuation-regret and
Bellman-residual guarantees. The module also contains the two-player X1
correspondence and explicit player-orientation checks.

In the original 26-profile numeric CLI this remains a research bridge, rather
than an additional registered capability or replay family. Its generated Lean
replay tests belong to the approximate-equilibrium research suite. The later
V2 benchmark has its own registered bounded scope.

PR #132 brought the research bridge directory to 25 modules. At the audited
merged #162 source (`77e990cdd780df9a717ce207e7ad2ea90fe3c610`) it contains
**29 modules**: the four later additions are `EquilibriumTransportReceipt`,
`HistoryQuotientReceiptV2`, `BeliefLawReceiptV2` and `IdentifiedSetReceiptV2`.
Their [current receiving contracts](UNIFIED_INTEGRATION_V2.md#receiving-modules)
are distinct from the original 24 numeric bridge families and 26 registered
exact numeric profiles. The published application release retains its scope.
Research compilation and receipt replay do not by themselves establish
authenticated application-output certification, independent mathematical
acceptance, empirical identification, or a new application release.
