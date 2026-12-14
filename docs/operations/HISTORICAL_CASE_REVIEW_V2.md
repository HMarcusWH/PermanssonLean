# Historical case review intake

Use `verification.research.historical_case_review_intake_v2` on the clean merged checkout. The receiver prepares deterministic packets for named cases, then rebuilds each packet before checking signed role decisions. The signed scope names the **post-merge push**. The packet also carries the independently fetched PR context and the hashes of the receiver's local execution records.

This command covers the Research Lean job for each event. The other required checks, installed distributions, provider admission and publication decisions are separate. No invocation rewrites the historical dossier or issues a case acceptance.

## Select the actual merged source

PR [#162](https://github.com/HMarcusWH/PermanssonLean/pull/162) is already merged:
its PR head is `ac3bd899b018a4acb260a764d53213828c83c1ed`, real merge is
`77e990cdd780df9a717ce207e7ad2ea90fe3c610`, tree is
`282c13b4d31642a91fdb8d84c4a943af2896a02f`, and first parent is
`b7627384f840f6a922423b8e8c1a69a7062c9566`. Use those identities only for that
PR's intake, together with its actual independently fetched event evidence.
For a later documentation PR, replace the PR number and every associated
source/run identity as one selection after its real merge. A pre-merge head H,
a synthetic merge and a real merge are different subjects.

The commands below prepare packets and assess decisions supplied by real
reviewers. They do not generate those reviewers' decisions or retroactively
change the dated case dossier. Return to the [operator handoff](UNIFIED_INTEGRATION_HANDOFF.md#source-identities-and-replay-order)
for the local technical replay sequence.

## Prepare the receiver inputs

1. Check out the actual two-parent merge on main. Verify the release platform and compiler independently. Retain the freeze in `$EVIDENCE/freeze`, complete all-phase replay including both method records and the control report in `$EVIDENCE/run`, and the historical double export in `$EVIDENCE/hist` as described in the [integration handoff](UNIFIED_INTEGRATION_HANDOFF.md).
2. Use a receiver-controlled identity with read access to the repository, checks, PR, Actions runs and artifacts. Provide its read-only credential to the process via `GITHUB_TOKEN`. The command downloads both `legacy-research-source-context` archives, checks GitHub's digests, job timing, run attempts and check IDs, and compares the event contexts and ordered parents. Use the receiver while both archives and the synthetic commit are available. Missing or expired provenance blocks intake.
3. Create a receiver-owned selection file outside the checkout. Pin its exact SHA-256 independently of the submitter. Keep the selection stable throughout review. Due to the explicit non-author check, include the PR author and **all** source authors and known aliases. Use lowercase identities recognized by the owner. GitHub cannot establish undisclosed conflicts.
4. Choose a nonempty set of roles and named reviewers for each case. Available roles are `engineering`, `mathematical`, `scholarly` and `empirical`. Every listed reviewer must approve their assigned role. A selected subset cannot stand for the full 56. The owner must include the necessary expertise for each claim.

### Selection layout

The example below names PR #162. Replace every placeholder with independently
verified values; the zero run/attempt/check IDs are deliberately non-executable
placeholders. Use actual check-run IDs from the corresponding job's
`check_run_url`. For another PR replace `pull_request` and all source/run values
together, rather than carrying #162's identifiers into a new intake.

```json
{
  "format": "Permansson.HistoricalReviewSelection.v2",
  "repository": "HMarcusWH/PermanssonLean",
  "pull_request": 162,
  "head_sha": "<40 lowercase hex digits of PR head>",
  "source_commit": "<40 lowercase hex digits of actual merge>",
  "source_tree": "<40 lowercase hex digits shared by synthetic and real merge>",
  "pr_run": {"run_id": 0, "run_attempt": 0, "check_run_id": 0},
  "push_run": {"run_id": 0, "run_attempt": 0, "check_run_id": 0},
  "source_author_ids": ["example-author"],
  "assignments": {
    "original_45/D-08": {"mathematical": ["example-reader"], "engineering": ["example-engineer"]},
    "later_11/D8": {"mathematical": ["example-reader"]}
  },
  "qualification_sha256": "<receiver SHA-256 of run/qualification.json>",
  "historical_sha256": "<receiver SHA-256 of hist/report.json>"
}
```

The receiver pins local replay files from its own verification process. GitHub authenticates the two event artifacts. It does not vouch for local execution. The receiver verifies the full research method list, the raw research log and execution record, and both historical export logs against the selected probe, declarations and compiled closure. A successful method still needs a reviewer to decide whether its assertions cover the stated criterion.

## Prepare and assess

Use the same installed, reviewed Python environment for both commands with OpenSSL available. Keep every output new and outside the repository. Set `SELECTION_SHA` and `POLICY_SHA` from independent receiver configuration.

```bash
review=("$PY" -B -m verification.research.historical_case_review_intake_v2)
inputs=(--selection "$SELECTION" --selection-sha256 "$SELECTION_SHA" --evidence "$EVIDENCE")
"${review[@]}" prepare "${inputs[@]}" --output "$OUT/packets.json"
```

Each entry in `packets` includes the original criterion, objections and exclusions, source and method references, actual type displays and transitive axioms, evidence hashes, assigned reviewers, and signed scope fields. The historical row remains a baseline. Current observations are separate. The subject digest covers the complete subject encoded as sorted compact UTF-8 JSON without a trailing newline. Each reviewer compares the literal criterion and limitations to the evidence, then signs a [detached decision](../../research/post_v201/unified_integration/review_decision_schema.v2.json) over that packet's exact `scope` using the established Ed25519 canonical statement format.

Supply the current, separately pinned `Permansson.HistoricalReviewPolicy.v2` snapshot as defined by [verify_detached_review](../../verification/research/historical_case_dossier_v2.py). It names independently assessed keys, audiences, roles, case keys, latest review IDs, revocations and expiry. The policy snapshot lasts at most 24 hours. Decisions last at most 31 days and must still be current. The receiver clock is used. Never copy trust material from a submitted envelope.

```bash
envelopes=()
for record in "$REVIEW_DIR"/*.json
do
  envelopes+=(--envelope "$record")
done
"${review[@]}" assess "${inputs[@]}" --policy "$POLICY" --policy-sha256 "$POLICY_SHA" \
  "${envelopes[@]}" --output "$OUT/intake.json"
```

A missing, stale, revoked, invalid, conflicting, duplicate, withdrawn or changes-requested decision blocks completion. Retain the reason, reviewer slot and envelope digest. Reassess using a new output path after corrections. A changed source, selection, artifact or reviewer assignment changes the reviewed subject and requires new signatures.

A zero exit from assessment means all assigned slots have current matching approvals. The result remains `OWNER_DECISION_REQUIRED`. A blocked assessment returns 2. Malformed inputs, failed provenance or interrupted execution can stop the command before writing any record. Only a completed command with a valid result has review value. Neither outcome grants historical acceptance or release.
