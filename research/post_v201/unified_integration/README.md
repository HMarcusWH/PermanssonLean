# Unified integration candidate

This directory implements the December 9, 2026 integration work orders. The
original build plan and machine-readable work orders are preserved verbatim in
`plan.v2.md` and `workorders.v2.json`. Their SHA-256 values are respectively
`ed76f10f9073840a1133a5bc4303f043bec3ae75a77ed80cfb1d41c108307102` and
`6db3a947a65659140fd33bcb63c772eaf668209bcd7119d409ba3ab1c4beb031`.

The immutable integration baseline is commit
`5d15113348be61000e2bf764a3eaf1fd88c10099` (the merged #155 qualification
candidate). #154 and #155 remain historical qualification scopes. Their runners
must be executed at their own anchors; this candidate does not widen or weaken
them in place.

## Executable boundaries

- The opt-in application entry point is
  `python -m permansson_app.successor_candidate_v2 REQUEST OUTPUT [--verify RECEIPT]`.
  Its package resource `successor_candidate_registry.v2.json` enumerates exact
  profile/mode pairs. Unknown selectors, extra activation fields and arbitrary
  executable graphs are refused.
- The worker applies resource limits before request input, prevents new tasks
  and image replacement, binds literal and semantic request digests, and
  publishes an output atomically only after the independent check succeeds.
- Installed native R1–R5 and X1/AE routes use fixed digest-checked source
  capsules. They do not import a caller's research checkout. The complete belief
  route also reuses the original source implementation and preserves absent
  policy/blind values.
- Finite history and model-family receiving sources contain the actual finite
  rows and assertions. Source emission and a successful numeric check never
  assert a Lean execution. Compiler records bind the compiler executable,
  source environment, request, receipt, theorem types and exact attempt.
- External process-tree execution is disabled unless an admitted aggregate
  enforcement backend exists. Accounting tests, source availability and a
  matching executable digest are insufficient to enable it.

## Evidence and release

Source observations are recorded separately from execution. The provider
census preserves 110 historical source pointers and 43 environment/rights
records and reconstructs all five complete current trees. It does not replace
historical OPICA or Gram replay pins or grant redistribution rights.

The 45 original and 11 later case targets retain all 259 distinct declaration
requirements and all 154 original method candidates. Engineering coverage,
full compiled type exports and independent signed case decisions have separate
statuses. No file in this directory supplies a fictitious reviewer decision.

The installed qualification runner stages a distinct prerelease version in an
isolated build tree. Existing `0.2.0` metadata and all active workflows remain
unchanged. The proposed release policy and candidate workflow are inactive
documents under `docs/operations/`; they cannot activate themselves.

Completion requires detached, exact-source qualification records. Local tests,
generated proof sources and the presence of candidate files alone do not
authorize release or establish scholarly novelty.
