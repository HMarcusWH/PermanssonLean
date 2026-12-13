# Aggregate backend review for XCOMP candidates

[Operations index](README.md) · [Compatibility policy](../../research/post_v201/compatibility/COMPATIBILITY_POLICY_V2.md) ·
[Operational driver](../../research/post_v201/compatibility/OPERATIONAL_DRIVER_V2.md) · [Replay sequence](UNIFIED_INTEGRATION_HANDOFF.md#source-identities-and-replay-order)

The eight aggregate routes each require current, independent backend review at S2.
The public application remains single-worker. The operator can still collect
qualification observations when the review is absent, and S2 stays blocked.
The five other routes have no dependency on the review store.

## Collect and review

1. Use the exact clean receiver checkout and the same Linux host, boot,
   namespaces, Python, worker UID and delegation as the candidate run. Use a
   separate output directory outside the checkout. Follow the
   [static supervisor](../../apps/permansson/application-successor/docs/STATIC_SUPERVISOR_CANDIDATE.md)
   and [registered pipeline](../../apps/permansson/application-successor/docs/NATIVE_PIPELINE_CANDIDATE.md)
   instructions. Run both explicit kernel suites. The dynamic runtime parent
   must match the provider provision. Each worker GID must equal its tested UID.
2. Retain all 12 static results, the supplemental stopped-supervisor result
   and all 18 dynamic observations. The real runs include an
   `execution_context` that is checked before and after the run. Older,
   preflight-only, failed or incomplete reports cannot qualify. Independently
   check the build provenance for both fixtures, timing, counters, cleanup,
   worker identities, actual installation and every provider runtime pin.
   The receiver also checks the dynamic records for the specific I05.D01–D05
   discriminators. Default test discovery supplies no kernel evidence.
3. Have the receiving administrator place the reports as `static.json` and
   `runtime.json` in the fixed receiver store
   `/etc/permansson/xcomp-aggregate-v2/`. All ancestors and files must be
   owned by root, with no group or other write access. Links are refused.
   Keep this trusted store independent of provider inputs and the checkout.
4. Run the [operational policy preparation](../../research/post_v201/compatibility/OPERATIONAL_DRIVER_V2.md)
   with the intended frozen plan, exact provider roots and selected tuples.
   The candidate selection records `candidate_backend_review.scope` when
   the reports and native provisions match, even before approval. The scope
   includes the backend identifier, repository, commit, tree, exact aggregate
   tuple list, observed host, plan binding, source roots and both raw report
   digests. The interval tuple depends on the exp-v2 native provision.
5. The owner and independent engineering reviewer must separately check
   this scope against the real observations, source, deployment and intended
   adapters. The owner supplies a trusted policy snapshot and the reviewer
   supplies a signed statement. Each must be current for the whole run.
   The operating system trust boundary includes the administrator, reviewer
   registry, complete list of source authors and receiver clock. A detached
   signature authenticates the decision. It cannot prove the reviewer actually
   witnessed the kernel events.
6. Start a new accepting run with fresh output and the same exact inputs.
   The frozen review and the end-of-run recheck must match. Only
   `REVIEWED_CANDIDATE_BACKEND_ONLY` satisfies this particular condition.
   Each tuple still needs its own freshly bound native, independent,
   receiving and historical evidence as applicable. S4–S6 are separate.

## Exact receiver files

The store contains two additional single-link regular files. Use UTF-8 JSON,
unique keys and integer UTC epoch seconds. Every policy and statement interval
is at most 86,400 seconds. File limits are 512 KiB per report and 16 KiB per
policy or review. Unknown fields in the policy or signed statement are rejected.

- `policy.json` contains exactly `format` (`Permansson.XComp.BackendPolicy.v2`),
  `public_key` (raw Ed25519, lowercase hex), `key_id`, `reviewer_id`,
  `source_author_ids`, `independence_reviewed`, `key_revoked`,
  `latest_review_id`, `revoked_review_ids`, `scope_sha256`, `issued_at` and
  `expires_at`. Compute the scope hash over the exact selection scope using
  `verification.research.xcomp.qualify_v2.digest`. The owner must assess
  independence and maintain the latest decision and revocations.
- `review.json` contains exactly `statement` and `signature`. The signature is
  lowercase hexadecimal Ed25519 over the statement serialized using
  `permansson_app.identity.canonical_bytes`. The statement contains exactly
  `format` (`Permansson.XComp.BackendReview.v2`), `key_id`, `reviewer_id`,
  `review_id`, `scope`, `decision` (`APPROVE_CANDIDATE_ONLY`), `issued_at`
  and `expires_at`. The scope must equal the full reviewed object.

A changed host, boot, source, runtime provision, tuple set, plan, reviewer,
policy, signature or evidence invalidates the prior decision. After a merge
repeat the collection and review against the actual merged source. The
platform observation continues to report no production admission.
