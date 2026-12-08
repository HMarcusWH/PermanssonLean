# Provider assurance candidate

The versioned registry in `provider_assurance.v1.json` selects ten receiver scenarios and five separately provisioned native replays. Each receiver entry identifies its mathematical subject, test methods, platform, resource limits, dependencies, and authority. A qualification run binds executed tests to the candidate Git tree and the SHA-256 of these registry bytes.

## Reproduce the receiver qualification

From a clean Linux x86-64 checkout with CPython 3.12 or 3.13, the repository’s Lean 4.34.0 toolchain and locked Lake dependencies, run:

```sh
python -B -m verification.research.assurance_qualification > /tmp/receiver-qualification.json
```

A subset can be selected by repeating `--scenario`. The report lists omitted scenarios. Tests with missing methods, skips, expected failures, failed proofs or a changed checkout fail the run. Research Lean runs this command's qualification function during its existing pull request and main-push test discovery. The report includes the exact event, head, base, synthetic commit and tree where applicable. To compare a prior pull-request report against a fresh run on an identical tree, supply `--compare-pr REPORT --expected-head SHA`. A supplied archived report retains operator-supplied provenance.

## Run the benchmark candidates

The module runs from the packaged application or from its `src` directory on `PYTHONPATH`. Supply the receiver checkout separately. The worker copies and checks each required source and data file against the package’s fixed digests before importing the research implementation. A changed or incomplete checkout fails. The output directory must exist, and the output filename must be new.

```sh
export PYTHONPATH="$PWD/apps/permansson/application-successor/src"
printf '%s\n' '{"format":"Permansson.Research.FixedBenchmark.v1","kind":"x1"}' > /tmp/x1-input.json
python -m permansson_app.benchmark_candidate /tmp/x1-input.json /tmp/x1-result.json --checkout .
python -m permansson_app.benchmark_candidate /tmp/x1-input.json /tmp/x1-rechecked.json --checkout . --verify /tmp/x1-result.json
```

X1 recomputes the E and L baseline, action, update and joint kernels and the four time slices of terminal repletion. Each intervention report contains signed and absolute effects, the infimum and all attaining starts across the nine replete states. The baseline occupation calculation partitions all eighteen states into transient states and closed communicating classes, solves each invariant law and verifies every balance equation. The two descriptor targets are `5/12` and `44984685451641390245/355006278148174557117`.

For AE-01, provide a bounded research request of kind `regret`, `kite`, `discounted` or `transport` to the same command. Example inputs are in `verification/research/approx_equilibrium/fixtures.json`. An independent arithmetic implementation reconstructs the result. Each invocation uses one Linux worker with CPU, address-space, wall-clock and combined output limits. `PERMANSSON_RUN_BUDGET` can lower those limits. Receipt verification binds the original request bytes, complete results and producer sources. The numeric procedures report constructed-model calculations. Executed Lean proofs and signed origin receipts have separate authorities.

## Reproduce the native provider observations

Provision the pinned provider checkouts and toolchains described in [PROVIDER_REPLAY.md](PROVIDER_REPLAY.md) and [NATIVE_ENCABULATOR.md](NATIVE_ENCABULATOR.md). The evidence directory must be new and outside the checkouts. Each command compiles or runs the actual selected provider and retains the raw result alongside the receiver-tree-bound digest.

```sh
python -m verification.research.assurance_provider_run encabulator-native /tmp/encabulator-evidence --v1 "$E1" --v2 "$E2"
python -m verification.research.assurance_provider_run ffbbp /tmp/ffbbp-evidence --source "$FFBBP40" --toolchain "$LEAN435"
python -m verification.research.assurance_provider_run signed-gram /tmp/gram-evidence --source "$ZE" --host "$E2" --toolchain "$LEAN433"
python -m verification.research.assurance_provider_run portable-linear /tmp/linear-evidence --source "$ZE" --host "$E2" --toolchain "$LEAN433"
python -m verification.research.assurance_provider_run opica /tmp/opica-evidence --source "$ZP" --host "$Z" --toolchain "$LEAN434"
```

The FFBBP source role for this replay is the merge of #40. The earlier F and FH roles remain historical records. The later documentary census and the six selected executable checks measure different scopes. Distribution of FFBBP materials and independent mathematical acceptance each require their own authority. The research runner loads provider resources from operator-provisioned checkouts.

See [CANDIDATE_EVIDENCE_RECEIVERS.md](CANDIDATE_EVIDENCE_RECEIVERS.md) for the scoped first-moment proof consumer, Ed25519 policy, revocation and single-use receiver challenges.
