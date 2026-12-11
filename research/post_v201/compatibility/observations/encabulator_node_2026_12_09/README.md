# Pinned Encabulator Node observation — 9 December 2026

This directory records an actual local run against
`HMarcusWH/Riemann-Encabulator-2` commit
`488b503371d1d573824d6c4b9493afd468dec7fa`, tree
`24cbf774bccb938875b2f7c09977b2480762d5e1`. The selected Node v24.22.3
and Python executables matched the historical binary pins. The observer
archived the exact provider commit into a fresh external directory and checked
its complete file hashes before and after execution. Provider source is not
included in this observation directory.

Five positive cases ran through the real Node planner or witness constructor,
the real Node proof verifier, the independent provider-source Python verifier,
and the receiving application's original-coordinate numerical checks:

| Case | Observed result |
| --- | --- |
| Original maximization with lower-bound shift | Optimum 2 |
| Original minimization with lower-bound shift | Optimum −1 |
| Strict Farkas witness | Infeasibility verified |
| Improving unbounded ray | Separate unbounded result; no frozen legacy receipt |
| Masked signed Gram witness | Original witness `[0,1,0]`, quadratic value −2 |

Two actual native rejections covered expanded LP dimension 26 above the Node
cap 24, and substitution of a different exact Gram goal. The run made twelve
Node and five Python commands. `observation.json` retains their raw argument
vectors, return codes, output hashes, timings and portable argument vectors.
Each portable vector uses `<PROVIDER>`, `<RECEIVER>`, `<EVIDENCE>`, `<NODE>` and
`<PYTHON>` roles; it does not depend on the old machine paths to explain or
repeat the command. The sibling stdout/stderr, input, goal and generated proof
files retain the actual bytes. `source_inventory.json` records provider file
hashes; the observation binds the observer and loaded receiving-checker files.

The receiving checkout was locally modified during this historical observation;
its reported HEAD is not an assertion that the observed working files were a
clean candidate at that commit. The report therefore retains both that dirty
state and explicit receiving-file hashes.

## Reproduce the selected observation

Provision the exact provider Git objects and historical Node/Python binaries,
then run from the receiving checkout with a new directory outside the source:

```bash
python -m verification.research.xcomp.node_observe_v2 \
  --provider-root /absolute/path/to/Riemann-Encabulator-2 \
  --node /absolute/path/to/node \
  --output /absolute/path/to/new-observation
```

The executable observer is
`verification/research/xcomp/node_observe_v2.py`. It checks source, binary and
result identities and fails on unexpected native success or rejection. It does
not download runtimes or execute an arbitrary provider command.

This observation does not execute the Rust matrix engines, Rust proof verifier,
validated-real exponential implementation, historical signed-Gram Lean consumer
or a receiving Lean proof. It does not qualify aggregate process containment,
admit the public request-time provider launcher, qualify a complete XCOMP tuple,
authenticate hosted execution, supply independent review or authorize release.
