# Post-v2.0.1 M-02 / E-05 exact Gram degeneracy

Master plan 2026-11-26 revision 1.2, work order M-02, historical `original_45/E-05` / APP-E05. Base is the actual merged PR #134 commit `5fe4529925cc5f28e4efd0022c0414befa96ed06`, tree `5f3e3ae6aa372a4dcb72fa59c2af4311ba9f8bd9`. The recursive Git tree contains 2,407 entries, 717 research modules and 26 active workflows. The previously tested X-01 tree equals that merge tree; postmerge qualification is tracked separately. Full local checkout census and complete compiled provider census remain outstanding. Targeted named-provider inspection and module-path comparison found no existing dedicated GramDegeneracy module.

## Literal mathematical scope

The existing definitions are D = ||x||²||y||² − ⟨x,y⟩² and w = ||x||² y − ⟨x,y⟩x. The existing `norm_gramWitness_sq`, `signedGram_witness_value`, `norm_unitGramWitness`, perturbation and masking theorems are preserved. The additive public module derives w=0, signed evaluation=0, totalized normalized vector=0 and nonunit norm at D=0. Necessity of positive gap for strict negativity is stated under nonnegative gap, with the stronger observation that c>0 is not needed for necessity. Its converse uses the original positive-c theorem. These are witness-specific statements, not an unrestricted operator-sign theorem.

The Euclidean fixture uses the actual `ev`, `norm_sq_ev`, `inner_ev`, `checkGram`, and `checked_gram` providers. The nonzero parallel fixture x=(1,2), y=(2,4) has gap 0, witness 0 and totalized normalized norm 0. Zero-left and zero-right fixtures are additional controls. The original positive-gap receipt must reject the parallel input. Do not divide by zero or widen that released checker.

The distinct nonparallel fixture x=(1,2), y=(3,-1), c=2 has D=49, w=(14,-7), ||w||²=245 and signed evaluation −4802. The rank-one quadratic background b⟨y,v⟩² is nonnegative for b≥0. Keeping the same witness fixed, b=1,2,4 gives combined values −2401, 0, +4802, respectively. At b=4 the added evaluation is 9604. This verifies the actual witness evaluation, not global sign of every direction. The existing masking theorem and application bridge are unchanged.

The independent Python control explicitly builds signed and background matrices and multiplies them by the witness using exact rational arithmetic; it does not calculate the signed energy merely from −cD². All these are new source-consistent fixtures, not a reconstruction of archived review inputs.

## Execution and evidence

Research discovery builds the new module via the root, checks the concrete Euclidean fixture, audits 36 explicitly named compiled declarations, and appends four isolated false theorems (zero-gap strict negativity, zero-gap unit norm, strict negativity at the exact threshold, and masked-form negativity) to the same successfully compiled positive source. Each must produce a single closed False goal in the exact probe path and theorem span under the M-01 classifier. Stuck reduction, resource, import and unrelated errors cannot satisfy the criterion. It retains raw logs and generated probes outside the checkout and emits a source-bound candidate observation in CI. The observed execution context is not itself detached independent acceptance.

Local independent arithmetic: 5 tests in normal and optimized Python; source-layout isolation: 1 test in each mode. Git blob identities of both files match the locally tested files. No local Lean executable or genuine full Git checkout is available, so neither the new mathematical proofs nor full integration is claimed compiled locally. Full pinned compiler, actual provider/type/axiom records and integrated CI remain required. Prior PR #134's premerge log confirmed all four retained E-05-related test methods passed; the new tests do not replace them.

## Nonclaims and crosswalk

The frozen acceptance map remains PARTIAL_SCOPE; A-10 independent decision, source-specific analytic/empirical operator identification, publication and application qualification remain separate. This PR only supplies the mathematical zero-gap and masking boundary requested in the master plan and residual ledger. No source-specific identification, proof of general instability, new application profile, change of dependency pin, workflow policy or Rust implementation is introduced. Preserve original v2.0.1 reproduction bytes and prior E-05 proofs/tests.
