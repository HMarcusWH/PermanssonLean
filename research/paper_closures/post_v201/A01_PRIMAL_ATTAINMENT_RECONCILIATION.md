# A-01 abstract KR — M-08b candidate

Base: actual merged PR #141 `f02681cccd5ba4431fb9c5cfc5bef112c3c903e0`, tree `fc9b6a97af8d6a7e4f24bf7a5e4cc2d6adf43182`. The prior five-revision history, original A3-K01 selected equality criterion and its independent PARTIAL_SCOPE disposition remain immutable. M-08a/c passed PR CI; merged-main status is recorded as an observation in the manifest, not inferred from source identity. New source has not yet been compiled. No acceptance or publication is claimed.

## B1–B6

* FixedMarginalCompactness: probability-measure fixed marginal family, actual coercion into and out of the existing IntegrableCoupling, nonemptiness, closedness via continuous marginals, union-bound tightness and Prokhorov compactness. No compact carrier or whole-probability-space compactness assumption.
* OptimalCouplingAttainment: bounded continuous distance truncations, dominated convergence to the actual integrable cost, supremum of truncations, lower semicontinuity on the fixed family, compact minimization, exact comparison to the unchanged couplingW1 infimum.
* JointKRAttainment: apply the existing general dual potential and complementary equality to the actual new primal witness. The theorem explicitly requires complete second-countable Borel metric space and first moments. It does not impose bounded potentials.
* OptimalCouplingAttainmentFixture: use the actual pinned geometricMeasure and successor pushforward. Both marginals have positive atoms on their infinite supports. Successor graph cost is one; the independent product is a valid coupling and is strictly nonoptimal by positive noncomplementary atom (2,1). Equal-law diagonal costs zero. Two distinct actual two-atom plans have cost two. The existing finite KR and divergent-moment controls are preserved. Whole-space compactness on Nat is refuted via the converse tightness theorem.

The independently checked exact series gives independent cost 5/3: for independent geometric X,Y, P(X-Y >= k) = (2/3) 2^(-k) for k >= 0; E[(X-Y-1)_+] = 1/3; |X-Y-1| = (Y+1-X)+2(X-Y-1)_+. The exact 5/3 is arithmetic corroboration, not a compiled scalar integral identity in this candidate; the actual Lean statement proves strict nonoptimality. For the escaping sequence (1-1/n)delta_0+(1/n)delta_n, any bounded continuous test differs from its value at zero by at most twice its supnorm divided by n, but the first moment stays one. This is an analytical/independent arithmetic control, not a new formal convergence theorem. Neither statement is substituted for the actual lower-semicontinuity proof.

## Qualification

Eight exact arithmetic methods passed in normal and optimized Python. Their Git blobs match the executed bytes. 55 named declaration targets, 11 isolated semantic negative controls, actual original coupling types, source identities and existing strict diagnostics are required. No local Lean/Lake or genuine full checkout is available; local Git DNS failed. New source remains a draft candidate until exact pinned Lean and integrated CI succeed. Previous 70 declarations and ten negatives are preserved. Existing workflows and dependency pins unchanged. No application profile activation, independent acceptance, authenticated historical receipt, full P0 or manuscript release.

The full next PR may be staged while the merged-main gate is running, but it cannot be qualified or merged without that gate.
