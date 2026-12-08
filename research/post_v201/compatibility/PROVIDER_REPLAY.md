# Selected native proof replay

Run each operation from the receiving Permansson checkout on Linux x86-64. Supply a clean checkout at each recorded commit, the official extracted Lean release directory and a new evidence directory outside all checkouts. The runner constructs its own import path from the selected lock. Network access is needed during provisioning only.

| Operation | Source checkout | Separate host | Lean | Result |
| --- | --- | --- | --- | --- |
| `ffbbp` | FFBBP `47d7075eb5704debb8f5a458abae20e431763ee4` | — | 4.35.0 | Five generic finite-law contracts and one concrete finite-law proposition, with empty transitive axiom sets |
| `opica` | Permansson `17c315f7df7abf457eb94d393bd526d46da6f6f4` | zeta-23-lean `f6471f0e2027e2aaaca1315e0768826ee01e5840` | 4.34.0 | Historical policy adapter for three selected APIs, verified with the original independent verifier |
| `signed-gram` | zeta-23-lean `24895bed922d8a24ed8937c1cac56547260d4ddf` | Riemann-Encabulator-2 `488b503371d1d573824d6c4b9493afd468dec7fa` | 4.33.0-rc2 | Original generated negative-quadratic-form fixture, concrete kernel acceptance and generic signed-Gram checker |
| `portable-linear` | Same Zeta environment checkout | Same Encabulator-2 source checkout | 4.33.0-rc2 | Generic optimal and Farkas consequences of the typed predicates, with accepting and rejecting kernel evaluations |

For FFBBP, build `lake build +Mathlib.Data.Nat.Basic:olean` in the exact checkout. Its freshly built Mathlib objects and the official sysroot are checked against the receiving inventory. For the other environments hydrate pinned package objects with Mathlib's `lake exe cache get` in the source checkout. Each checkout needs a materialized copy of the packages in its committed `lake-manifest.json`. The historical OPICA provider uses the original host's 4.34 verifier and the provider's full transitive closure. Node is also required for the signed-Gram recipe.

Example invocations use variables for the local checkout and toolchain paths. `EVIDENCE` is an existing directory. Each command creates the named child.

```sh
python -m verification.research.xcomp.provider_replay ffbbp \
  --source "$FFBBP" --toolchain "$LEAN435" --output "$EVIDENCE/ffbbp"
python -m verification.research.xcomp.provider_replay opica \
  --source "$HISTORICAL_PERMANSSON" --host "$ZETA_HOST" --toolchain "$LEAN434" --output "$EVIDENCE/opica"
python -m verification.research.xcomp.provider_replay signed-gram \
  --source "$ZETA_RECIPE" --host "$ENCABULATOR2" --toolchain "$LEAN433" --output "$EVIDENCE/gram"
python -m verification.research.xcomp.provider_replay portable-linear \
  --source "$ZETA_RECIPE" --host "$ENCABULATOR2" --toolchain "$LEAN433" --output "$EVIDENCE/linear"
lake build +PermanssonResearch.Compatibility.FFBBPSelectedCounts:olean
lake env lean verification/research/xcomp/ReceiverCountAudit.lean
python -m unittest verification.research.test_xcomp_provider_replay
```

Each successful operation writes `result.json` after inspecting the toolchain, source and packages a second time. Command records refer to raw standard output and error files. Examining an existing file cannot award native replay. The FFBBP probe and the receiving theorem compile the exact same `CountFixture.lean` bytes into separate fresh-world objects. On its two-element domain the input has an atom repeated at weight one and two, an explicit zero-weight atom, and total weight six. Normalization gives probability one half for true, positive conditioning gives one, and empty conditioning has zero mass. Successive unequal-normalizer channels give five eighths and thirteen twenty-fourths. Event total variation against the comparison row is one quarter. The receiving theorem identifies this last value with event total variation of the actual measures.

The FFBBP source snapshot in the v1.3.1 census remains reproducible. Its later #40 upstream records describe 1,075 named empty-axiom reports over its broader source, 126 Python methods and 208 native jobs. This pilot records only its selected exports. FFBBP's publication scope leaves the project-wide license undecided. Replays use operator-provided sources and package only the newly authored consumer. OPICA's model optimality remains unestablished. RH and Step 4 remain open. The signed-Gram case concerns a component. Typed PortableLinear conclusions require acceptance of their mathematical predicates. Equivalence to any deployed Rust wire decoder and permission to release are separate obligations.

The [pre-merge observation record](provider_replay_reference.v1.json) contains five external operations plus the receiving count theorem. It records proof and goal identities as digests. The two toolchains were run sequentially for the successful signed-Gram result. Two earlier concurrent runs exceeded the original 240-second Zeta compilation deadline. The passing run preserved that deadline.
