# Native finite composition

This checkout-only profile evaluates a selected observation policy and two physical residence events on the same finite model used by the approximate quotient calculation. It accepts a receiver-supplied R4 request, one of its four coarse model roles, an observe-first belief request, and a residence target and horizon. Both branches of the calculation use exact rationals.

## Run the example

From the repository root on Linux with Python 3.11 or later, the application-successor dependencies, util-linux and libseccomp installed, use a new output filename.

```sh
python -m verification.research.composition.native_example > /tmp/native-request.json
python -m verification.research.composition.native_run /tmp/native-request.json /tmp/native-result.json
```

The example checks fourteen upstream R1–R4 nodes. It then checks the source model, complete policy tree, optimal and blind values, terminal state probabilities, and the selected tree's first-entry and retryable residence probabilities. The fixture starts in the target state. The selected policy keeps it there with probability one. The sparse-menu, tied-optimum and hidden retry fixtures exercise the cases where the outputs differ.

The receipt embeds the upstream and belief receipts. Its two final edges identify the selected coarse role and the actual selected policy receipt. A receiver can call `verification.research.composition.native_graph.verify(request_bytes, receipt_bytes, SharedWork())` to check another producer's output against its own request. Set `PYTHONPATH=apps/permansson/application-successor/src:.` when importing the research modules directly. The command's entry point sets these import paths itself.

## Interpreting results

- R1–R4 retain their existing verified matrix, CQ-1, transport, property and quotient dependencies. R5 takes the selected model's controlled P/U tables, menus and label order. The quotient does not supply a controller or a residence bound.
- The belief application admits 1–3 physical transitions and its existing bounded state, action and observation alphabets. The mathematical horizon-zero case is exercised in Lean. A valid optimum of zero is encoded as `"0"`. If every observed policy is infeasible, the policy, optimum, gain and residence result are null. An observed optimum may exist with a null blind value and gain.
- The hidden monitor counts the initial physical state once. The initial observation consumes no physical transition. Each later action advances P and then U. Residence of duration `d` counts `d+1` consecutive target states whose start is at or before the deadline.
- Each residence probability evaluates the particular selected optimal tree for the requested terminal reward. Equal reward on two different terminal distributions does not allow substituting one law or one policy for another.

## Work limits and outputs

The Linux worker reserves structural work before expanding observation or physical path branches. Proposal and checking draw from one shared counter, including the existing R1–R4 charges. The operator may lower the ceiling with `--work-limit`. `PERMANSSON_RUN_BUDGET` may lower the existing wall, CPU, address space, output and stream ceilings. The worker runs under those OS limits from interpreter startup. Before it reads the request it installs a filter prohibiting new tasks and process-image replacement. All captured output shares a single byte ceiling. The supervisor links the staged file to the requested name only after successful verification. The command prints a run report containing the request and receipt digests, shared work units, applied limits, elapsed time, CPU consumption, peak resident bytes, and staged stream bytes. A retry targeting an existing file preserves the original output.

## Qualify and replay

```sh
lake build PermanssonResearch
python -B -m verification.research.composition.native_qualification > /tmp/native-qualification.json
```

Run from a clean checkout. The checked-in scope freezes the mandatory test IDs, declaration names and predecessor source bindings. The report records the checked Git tree, full commit, run context and suite result. The standard Research Lean workflow also builds the research library, audits its axiom closure, and discovers these tests alongside the legacy regressions.

For an actual merged-main replay, check out the merge on main and add `--candidate-report PR_QUALIFICATION.json --qualified-head FULL_PR_HEAD_SHA` to the qualification command. The comparison accepts an identical Git tree despite different commit IDs. A changed tree requires fresh qualification of that tree. A successful replay on a local checkout records local context. The Research Lean regression job prints the successful report with the prefix `NATIVE_FINITE_QUALIFICATION`. A genuine main-push event records the main commit and tree. Supply the report from the prior successful PR run as the comparison input.

The external count-law pilot has its own receiver and verification commands under [compatibility](../compatibility/README.md). The native graph and wire adapter are research entry points. Release activation and independent review have separate records.
