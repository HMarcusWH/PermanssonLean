# Exact LP and arithmetic provider replay

Run from the PermanssonLean repository root on Linux with Python 3.12 or 3.13, Git, Node 22 or later and Rust 1.85.1. The first build needs the registry crates identified by the two Cargo locks, either cached or accessible through Cargo. Supply Git repositories containing the indicated objects. The qualification command creates and removes a private build directory under `--build`.

```sh
git clone https://github.com/HMarcusWH/Riemann-Encabulator.git ../encabulator-v1
git clone https://github.com/HMarcusWH/Riemann-Encabulator-2.git ../encabulator-v2
export RUSTUP_TOOLCHAIN=1.85.1
PYTHONPATH=apps/permansson/application-successor/src:. python -m research.post_v201.compatibility.encabulator_native qualify \
  --v1 ../encabulator-v1 --v2 ../encabulator-v2 --build /tmp/permansson-native
python -m unittest verification.research.test_external_lp_native
lake build PermanssonResearch.Compatibility.ExternalLPFixtures
```

The runner materializes v1 commit `1b8d6de69ccd97002cb3cc40a3371183bd6850ec` and v2 commit `488b503371d1d573824d6c4b9493afd468dec7fa` from Git objects. Its JSON output records the trees, build locks, executable identities, and observed results. The command exits unsuccessfully if any required control fails. Each run compiles fresh binaries. The receiver controls the local build environment.

| Entry point on the prepared providers | Operation and receiving check |
| --- | --- |
| `product(profile, left, right)` | Nonempty rectangular matrices, up to 24 per dimension. The v1 profile uses native i64 matrix multiplication, v2 wide uses public i128 checked arithmetic, and v2 metered uses 512-bit and 32,000-work limits. Python recomputes every entry with `Fraction`. Profile `i128-to-i64` invokes the native checked narrowing operation. |
| `lp(original, witness=None)` | The app parser recovers ordered shifted rows. The Node search or supplied-witness constructor produces an equality-form certificate. The independent Python checks validate the slacks, dual and gap or strict Farkas separator. The app checker replays the original-coordinate receipt. A checked unbounded ray has a separate native result. |
| `replay(kind, proof, goal, policy)` | The source SDK invokes the built Rust verifier against independent canonical goal and policy bytes. It pins the rule registry and verifier source identities. A separate Fraction implementation replays the same bytes. |
| `observe_proof(kind, proof, goal, policy)` | Fresh replay supplies the goal, proof, native output, reference replay output, environment and exact used antecedents to the receiving evidence binder. A sequent with used assumptions retains conditional status. |

Control fixtures exercise both directions of the original objective, changed bounds with equal optimum, reordered labels, dropped constraints, tied fractional points, strict Farkas sign and the post-normalization dimension cap. The live native run also exercises overflow, narrowing, metered limits, row/column order, a signed two-dimensional Gram block, independently substituted goals and registries, aggregate conditional work, unused antecedents, and an embedded closed proof. The receiver's Lean theorems apply to finite rational data and explicitly distinguish the affine shift, equality-form slack columns, dual sign and original objective offset.
