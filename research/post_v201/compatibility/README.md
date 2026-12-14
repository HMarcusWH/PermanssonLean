# Receiving-side finite compatibility pilot

For the unified candidate, start with the [compatibility policy](COMPATIBILITY_POLICY_V2.md),
[operational driver](OPERATIONAL_DRIVER_V2.md) and [receiving proof checks](RECEIVING_EXECUTION_V2.md).
The finite pilot below illustrates the count-law conversion in isolation.
The [integration map](../../../docs/UNIFIED_INTEGRATION.md) connects these
checks to the application and pending provider decisions.

## Current and historical routes

| Purpose | Document | Evidence boundary |
| --- | --- | --- |
| Select and replay the current thirteen candidate tuples | [Policy v2](COMPATIBILITY_POLICY_V2.md), [operational driver v2](OPERATIONAL_DRIVER_V2.md) | Source selection, controls, fresh adapter execution and stage reports; no automatic activation |
| Compile receiving correspondences and exact subjects | [Receiving execution v2](RECEIVING_EXECUTION_V2.md), [candidate receivers](CANDIDATE_EVIDENCE_RECEIVERS.md) | A generic correspondence and a particular numeric instance have distinct subjects |
| Collect aggregate host observations and review | [Backend review](../../../docs/operations/XCOMP_BACKEND_REVIEW_V2.md) | Real kernel reports plus a separately supplied independent decision; production admission remains closed |
| Read the earlier provider protocols | [Provider replay](PROVIDER_REPLAY.md), [provider assurance](PROVIDER_ASSURANCE.md), [native Encabulator](NATIVE_ENCABULATOR.md) | Their exact historical source/toolchain pins and scoped receipts are retained |
| Inspect a saved native observation | [December 9 Encabulator Node record](observations/encabulator_node_2026_12_09/README.md) | Dated recorded execution, not evidence for a new head or host |
| Connect the mathematics and broader project | [Composition index](../composition/README.md), [research index](../../../docs/research/README.md) | Current navigation around versioned source and evidence |

## Finite pilot

This research package reads exact finite objects, checks a conversion against a consumer's expected subject, and independently checks a count receipt. A zero-total raw measure yields an absent probability. Native representations retain distinct hashes even when the represented law agrees.

Run the pilot from the repository root with Python 3.11 or newer.

```sh
pilot=research.post_v201.compatibility
fixture=research/post_v201/compatibility/repeated_counts.v1.json
python -m "$pilot" count "$fixture" "$fixture" > /tmp/count-receipt.json
python -m "$pilot" verify-count "$fixture" "$fixture" /tmp/count-receipt.json
python -m "$pilot" exchange Permansson.App.TypedRationalJCS.v1 Encabulator2.ExactIndentedUTF8.v1 "$fixture" "$fixture"
python -m "$pilot" snapshot F /path/to/FFBBP
python -m unittest verification.research.test_xcomp_foundations
lake build PermanssonResearch.Compatibility.FFBBPFiniteLaw
```

The example reuses the checked-in golden subject. For independent verification, the second input must come from the receiver's requested object. The example has atom rows `(a,1),(a,2),(b,3),(c,0)`. It yields raw mass `(3,3,0)`, total `6` and probability `(1/2,1/2,0)`.

## Coverage and reuse

| Obligation | Source owner and pinned references | Receiving implementation and boundary |
| --- | --- | --- |
| Permansson canonical bytes | PermanssonLean, P10 | The independent research encoder is tested against the existing app encoder. The receiver's reduced-rational schema is applied before semantic hashing. |
| Encabulator wire | Riemann-Encabulator-2, E211 and E225 | Reconstructs the documented finite subset in Python. UTF-8 with two-space indentation, code-point key ordering and a terminal LF. Native verifier execution and Rust refinement require separate replay. |
| Native arithmetic | Riemann-Encabulator, E103–105 | Source and environment inventory only. This pilot does not select a v1 executable or substitute v2 results for v1. |
| Historical provider selection | zeta-23-lean, Z02 and Z03 | Indexes the historical OPICA Permansson pin separately from later main and adapter references. Existing selected provider and toolchain stay in their original repository. |
| Finite counts, conditioning, channels, variation | FFBBP, F04–06 and F20 | Independently authored labeled counts and positive-total conversion. Existing Permansson `ActionTrace.Row` supplies probability rows, mapping and composition. The receiving proof uses its own toolchain and axioms. |
| Semantic binding and evidence | PermanssonLean, P08, P09 and P38; Riemann-Encabulator-2, E209, E221–223 | Records the consumer's actual goal, exact subject, used antecedents, verifier, rules, dependency closure, resource profile, raw replay log and result identities. The receiver compares these to separately observed execution. |

The finite exchange supports a matrix, signed rewards, an interval, a typed Boolean, raw count and rational measures, subprobability, and probability. Unit and time labels participate in identity. The source digest covers raw native bytes, the target digest covers re-encoded bytes, and the semantic digest covers the versioned validated source subject. Explicit axis permutations require complete label bijections and inverse round-trip verification. Count rows preserve multiplicities and order. The API rejects unsupported kinds, unsupplied fields, noncanonical rational spellings, nonfinite values, unpaired surrogates and unsafe metadata integers. A Boolean is supported only on the Permansson wire. The interval decoder checks its endpoints, and matrix dimensions include zero-row cases.

The count checker reconstructs each label's count directly from the source rows. The producer accumulates a table. Both check the entire label domain. `Probability.as_counts` uses a common denominator. Its reverse conversion preserves represented probability and may change the raw rows. Conditioning on a zero-mass finite event returns absence. The channel operator checks every row using its own positive denominator. The TV operator takes half the L1 sum over the same complete labeled domain.

## Evidence and source scope

`bind_receipt(policy, observation, candidate)` checks five separate modes. Native numeric, closed proof and conditional proof modes use their native goals. Source Lean and receiving Lean modes require the observed elaborated type, universe parameters and transitive axioms. The strict FFBBP source policy requires the empty axiom set. The receiver must obtain the observation from independently controlled replay. Conditional receipts retain their used antecedents. `check_discharges` checks a separate receiver-verified local proof of each goal. The research API neither authenticates actors nor grants execution, approval or release authority. The existing application federation checker can verify detached bytes against a separately trusted manifest. Origin authentication and human review require independent evidence. No external math implementation, executable, lock dependency, or compiled proof is incorporated into the repository.

`source_inventory.v1.json` fixes ten historical snapshots from the v1.3.1 audit. It records 110 source pointers, including their original scope descriptions, and 43 environment, configuration and rights records. To reproduce the census, supply a local Git object database containing the selected commit and blobs to the snapshot command. It checks the exact tree, each path's Git blob, and SHA-256 of the actual bytes. Snapshot roles are historical observations. Dependency lock files provide source identity; native environments, package archives, build closures and current release qualification require separate evidence.

The Z, E1 and E2 snapshot roots include an Apache-2.0 license file. The P and F snapshot roots have no recorded root license. The pilot references public identifiers and independently implements finite mathematics. External redistribution, deployment and provider activation have separate scope and rights decisions. Foreign theorem transfer requires replay in the source environment, exact premise and type correspondence, and a receiving proof.
