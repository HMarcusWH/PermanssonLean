# M-08a/c — first-moment KR dual attainment and conditional abstract equality

Status: source candidate, not compiler-qualified. Baseline: merged PR #140 at b21022251ec981267ad7f36dfcf19f2296633b30. M-06 and M-07 both have successful six-workflow merged-main qualifications. Preserve the historical original A-01 PARTIAL_SCOPE and independent review boundary.

## Actual retained interfaces

The original bounded IsKRTest, W1DualLE, couplingCosts and couplingW1 remain unchanged. The existing FirstMomentKantorovichDuality proves the infimum/supremum equality under separability, Borel structure and finite first moments. M-07 proves the finite primal and dual attaining pair and atomwise equality. Its source, arithmetic fixture, audit driver and evidence manifest are unchanged. The abstract residual requires a general named dual potential and complementary equality in the actual source interface; finite attainment alone does not establish that.

## M-08a: new source argument

The normalized potentials are the actual functions f : Y -> R with f(y0)=0 and |f(x)-f(y)|<=dist x y. Their coordinate bound |f(y)|<=dist y y0 gives integrability separately under each probability law with finite first moment. The set is a closed subset of a compact product of real intervals, using pinned Mathlib isCompact_pi_infinite. The finite profile and signed objective agree definitionally with M-07.

Use actual FirstMomentQuantization finite indices and centers; the approximate integral is a finite sum of the actual pushforward singleton masses times potential evaluations. It is continuous in the pointwise product topology. For each normalized potential the absolute approximation error is bounded by the same integral of nearest-center distance. The existing error convergence gives continuity on the compact normalized class, not on all functions. Compactness yields a maximizer. Bounded growing truncations and dominated convergence prove its signed objective cannot exceed the original couplingW1. Conversely normalize and orient every original bounded test, then use the existing reverse KR theorem. This establishes exact signed attainment, without assuming the existence of an optimal coupling or a bounded maximizer.

## M-08c: conditional actual coupling equality

For an actual IntegrableCoupling, integrability of both coordinate pullbacks follows from its literal marginal maps. The integral of nonnegative slack d(x,y)-(f(x)-f(y)) equals actual cost minus signed dual. Optimal cost and attaining potential give zero integral and almost-everywhere equality; conversely complementary equality gives primal and dual optimality by the actual infimum and dual bound. The conditional joint theorem requires a genuine supplied optimal coupling. General Polish primal existence (M-08b) remains open, to be implemented with tightness, weak convergence, marginal preservation and lower semicontinuity. Do not silently infer existence from equality of infimum and supremum.

## Literal infinite fixtures

Use Nat with its genuine induced metric dist(n,0)=n, delta0 and the actual pinned geometricMeasure at p=1/2. Every target singleton has strictly positive mass; the exact first moment is one by the pinned weighted geometric series theorem. The actual graph-map coupling n -> (0,n) has exact original marginals and cost one. The potential -n attains one; reversed sign fails. Any original bounded potential attaining the signed or absolute value would, after normalization and orientation, saturate every positive graph atom, forcing f(0)-f(n)=n for all n, contradicting its finite uniform bound. Growing bounded clips converge and remain strictly below one. Equal laws admit distinct normalized maximizers. A separate exponential pushforward of the same probability weights to 2^n has no finite first moment, so the first-moment premise is substantive. The geometric fixture on Nat rather than R preserves the specified literal support, metric and probabilities without a second embedding layer.

Eight independent exact-rational Python tests passed in both normal and optimized mode; 1,089 quantization comparisons, exact prefix masses and first-moment tails, clipped values, orientation, bound obstruction, equal laws and divergent weighted exponential moment. Both source blobs match locally executed bytes. These tests are arithmetic corroboration, not proofs of the universal Lean statements.

## Qualification

Use existing research discovery and strict closed-False diagnostic verifier; 70 named declaration targets (65 new theorem declarations and five reused providers), ten isolated negatives, 30 source records, 737 research modules and 2,396 expected integrated tests. Pin exact provider blobs, driver blob, toolchain and Mathlib. Preserve all prior evidence and the original default build, and require exact additive current root. No active workflow or application changes. Local Lean/Lake and genuine source checkout unavailable; no current compiler or integrated qualification claimed. Fresh exact-head CI and genuine merged-main qualification are required before continuing to M-08b. Independent historical acceptance, P0 census and publication are distinct.
