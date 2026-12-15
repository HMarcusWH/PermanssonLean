# Packaged examples and their limits

[Guide index](README.md) · [Numeric profiles](CAPABILITY_SCOPES.md) · [Compiler replay](NATIVE_PROOF_REPLAY.md)

## Choose the example collection

| Collection | Runner | Scope |
| --- | --- | --- |
| Released numeric interface and separate C10/C11 examples | `scripts/end_to_end.py` | 25 primary numeric fixtures plus three native requests; `lp-check` also consumes the extracted LP proposal certificate |
| Native 0.3.0 V2 catalogue | `python -B -m permansson_app.successor_examples_v2` | 47 cases across 20 profiles and 30 profile/mode pairs |

Use the [V2 setup and list/case/all instructions](UNIFIED_INTEGRATION_V2.md#list-or-replay-the-packaged-examples)
for the second collection. Its request, receipt, checked receipt and optional
Lean files have their own output contract. Its example summary records
`lean_execution=NOT_EXECUTED`, `installed_qualification=false` and
`release_authorized=false`; failed attempts may leave diagnostics. Installed
release qualification has a separate [four-route procedure](RELEASE_ACCEPTANCE.md)
that checks all 47 cases through the installed `permansson-native` command.

The numeric fixtures described below live in
`src/permansson_app/data/examples/`. They validate against their request schemas
and have profile-specific independent checks. Eligible reflected instances have
separate live compiler replays; the four larger examples listed below remain
numeric-only in the walkthrough. The models are small synthetic examples,
not empirical data.

<a id="examples-added-for-the-newest-profiles"></a>

## Examples added for the 0.2.0 profiles

| Example | Command | What it shows |
| --- | --- | --- |
| `private_stage.v1.json` | `finite-private-stage` | a 3×2 payoff table: private randomization over *calm*/*boost* is worth 1, the best pure control (*hold*) only 1/2; nature's certificate is (3/5, 2/5) |
| `adaptive.v1.json` | `finite-adaptive-grammar` | two row-local α patches, each admitted alone: adapting the block to the strategic state survives two steps with 9/16, the best frozen block only 3/8, without assuming the unadmitted joint block |
| `risk_infeasibility.v1.json` | `one-step-risk-infeasibility` | from *safe* (mass 3/4) the least achievable next-step risk is 7/16, so a cap of 1/4 is infeasible for every randomized policy |
| `cq1_transport.v1.json` | `finite-cq1-transport` | a CQ-1 certificate (margin 8/25) transported to an approximate pair at row distance 1/50: transported margin 301/1250; the pair's own margin 729/2500 respects it |

The earlier examples are described in each profile's `NUMERIC_*.md`
document, including [`NUMERIC_FOUNDATIONS.md`](NUMERIC_FOUNDATIONS.md).

`scripts/end_to_end.py` runs the numeric/native fixture collection. Four primary examples exceed
their family's Lean reflection bound and are reported as numeric-only:
`finite_safety.v1.json`, `finite_perturbation.v1.json`, `residence.v1.json`
and `robust_nature.v1.json`. Those bridges are exercised by in-bound
fixtures in their live replays.

<a id="limits-that-apply-everywhere"></a>

## Limits for the released numeric profiles

These are the limits of the 26-profile numeric contract. Consult the
[V2 execution boundary](UNIFIED_INTEGRATION_V2.md#execution-boundary) for the
candidate worker, and the [native pipeline](NATIVE_PIPELINE_CANDIDATE.md) for
the distinct external-provider boundary.

- **Bounded and exact.** Dimensions, horizons and rational bit sizes are
  capped per profile (see each registry `scope` and
  [`CAPABILITY_SCOPES.md`](CAPABILITY_SCOPES.md)). Lean reflection often has
  a smaller horizon cap than the numeric profile.
- **Two rational bounds.** Request inputs are capped at 256 bits per
  numerator and denominator. Computed values grow with the horizon and the
  dimensions. Wherever a computed value is read back (by an engine, a
  checker or a Lean emitter), it must be in reduced canonical form and is
  capped by a separate result bound of 14000 bits. Several engines also cap
  their intermediate values at 8192 bits. A value beyond a bound is refused
  with an error, never truncated or rounded.
- **Two file-size limits.** Requests are read up to 128 KiB. Generated JSON
  (receipts, candidate metadata, native outputs and LP certificates) is read
  back up to 32 MiB, the whole-run output budget per file, so anything a
  budgeted run writes can be checked, emitted and rechecked.
- **One whole-run budget.** Every exact profile command runs in a child
  process under one budget for parsing, computation, the independent check
  and the outputs (`permansson_app.budget`). The limits are:

  | Limit | Default |
  | --- | --- |
  | Wall clock (the process group is killed) | 300 s |
  | CPU | 240 s |
  | Address space | 2 GiB |
  | Output, per file and in total | 32 MiB |
  | Captured stdout and stderr | 1 MiB |

  The child starts under the 2 GiB default and lowers its own address-space
  limit to the configured value once the interpreter and the application's
  code are loaded, before it reads the request. The limit is on total address
  space, so all request work stays within it, and a low limit cannot break
  interpreter startup in ways that would not report as memory exhaustion. A
  memory budget at or below the loaded program's own address space (about
  32 MiB) cannot be honoured and is refused with `BUDGET_MEMORY` before the
  request is read.

  The public command always runs the budgeted parent. It starts the child
  through an internal entry point and hands it its private staging directory
  and limits. Setting internal environment variables cannot switch the public
  command into child mode, and the child applies the CPU, address-space,
  file-size, total-output and wall-clock limits to itself. An internal entry
  point started directly refuses any staging directory that is not a private
  one the parent could have issued.

  Exhaustion fails with `BUDGET_TIMEOUT`, `BUDGET_CPU`, `BUDGET_MEMORY`,
  `BUDGET_OUTPUT` or `BUDGET_STREAM` and exit status 2. The outputs are
  written to private staging and published only after success, so an
  exhausted run leaves no output directory or receipt.
  `PERMANSSON_RUN_BUDGET` (a JSON object) may lower these limits but never
  raise them. The packaged examples use under 1 s of CPU, 30 MiB of memory
  and 11 KB of output. `lean-emit` and `lean-recheck` are development tools
  outside the release scope and are not budgeted. Native C10/C11 `run` has
  its own bounded runner.
- **Linux only for this release.** The budget relies on Linux process limits.
  Other platforms are refused with `PLATFORM_UNQUALIFIED`. Python 3.12 and
  3.13 are qualified on Linux.
- **Declared models only.** Inputs are taken as given; nothing is estimated
  or identified from observations.
- **Finite statements.** Finite-horizon survival, one-step occupancy,
  one-stage games and finite constitutive certificates are not Exact GR/PR,
  QSD or long-run statements unless a document says otherwise.
- **No silent widening.** Planned items that are not implemented are listed
  as such in `IMPLEMENTATION_MANIFEST.json` and in
  [`ROADMAP.md`](ROADMAP.md).
