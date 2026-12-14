# XCOMP candidate compatibility policy v2

The v2 acceptance catalogue covers the ten XC-T slices in the unified workorders
as thirteen exact tuples. T07 has separate i64, i128, i128-to-i64 and metered
profiles. These are candidate tuples. The production registry and its 26 exact
numeric profiles plus separate C10/C11 contract remain unchanged.

## Frozen scope and actual observations

`verification/research/xcomp/qualify_v2.py` validates every original mandatory
control against its actual unittest method, includes additional mandatory
controls, and expands every selected tuple to its complete slice dependency
closure. The receiver pins the mapping of all 73 control IDs to methods, paths
and execution kinds, along with the reverse requirements that bring the total
to 74 methods. It freezes the catalogue, exact receiver HEAD/tree, working-file and
index bytes, dependency locks, platform, expected authority policies and method
inventory before executing controls. Hidden index flags, duplicate JSON keys,
missing methods, changed source, dropped controls and stale attempt results do
not qualify. Candidate mode requires a committed clean receiver. Controls-only
mode can inspect an integration worktree, but never qualifies a candidate.

The runner records each actual method outcome. Failures, errors, skips, expected
failures, unexpected successes and omitted Lean execution remain distinct from
PASS. The Python controls mode deliberately records the live receiving Lean
controls as NOT_EXECUTED; it never substitutes a schema fixture or numeric
calculation for those compiler runs. Native provider execution, independent
numeric replay and exact receiving Lean evidence are separate tuple roles.

Trusted receiver execution code may pass `BoundEvidence` containing the
frozen selection digest, the exact tuple and role key, an in-memory
`authority_v2.Observation`, the policy frozen before execution and the candidate
receipt. The qualifier rejects observations from another attempt or role even
when their policies match. The installed authority binder rechecks goal and semantic
subject bytes, native result bytes, complete source and executable environment,
used premise bytes, exact Lean type/universes and observed axioms. The qualifier
has no receipt-JSON-to-Observation importer. A conditional native result retains
its conditional mode. A numeric observation cannot satisfy a receiving Lean
role. Synthetic observations in adversarial tests test this binding boundary;
they do not count as provider execution evidence.

## Source worlds and rights

The historical Z, ZP, ZE, ZG, E1, E2 and F roles are checked against the unchanged
v1 census. Later FFBBP native and history/identification source references remain
separate exact pins. The signed-Gram reverse consumer uses ZE; current main, ZG
or the same source-file contents cannot replace that complete source world.
Optional provisioned provider roots are checked against their exact Git commit
and tree. This object observation does not establish compiler execution.

The finite-law, history and identification candidates use independently written
receiving mathematics with explicit source references. They do not import new
FFBBP theorem scopes or relax FFBBP's empty-axiom requirement. No provider source
redistribution is selected. Availability of source objects, public access and
numeric agreement do not grant redistribution rights. A future selection that
vendors or distributes provider source requires a distinct source/rights scope.

## Stages and blocked capabilities

The report retains S0 source/scope, S1 schema/expected policy, S2 native or
numeric execution, S3 receiving correspondence/regression, S4 scope review and
activation, S5 merged-source and installed artifacts, and S6 release as separate
stages. Every stage retains its own missing obligations and earlier prerequisite
failures. A successful subset does not qualify the portfolio.

External runtime tuples require the actual aggregate backend to satisfy the
receiver's platform contract. Production admission remains closed. For the
eight aggregate candidate routes, the separate [backend review](../../../docs/operations/XCOMP_BACKEND_REVIEW_V2.md)
can satisfy the S2 candidate condition as `REVIEWED_CANDIDATE_BACKEND_ONLY`
when the exact host/source/provision, all 13 static and 18 dynamic observations,
and a current independently signed decision agree. The other five routes have
no dependency on that review store. This candidate condition grants neither
production admission nor S4–S6 acceptance. The cgroup
provisioning controller checks a genuine cgroup2 filesystem, protects a fresh
resource domain, sets kernel memory/swap/pid limits, samples cumulative counters
and verifies kill/quiescence. The candidate now implements the privileged
launcher, supervisor-death watchdog, fixed runtime closure and whole-pipeline
aggregate output boundary. Final receiver decoding and publication preparation
remain charged before the visible commit. These implementations require the
real-kernel adversarial qualification matrix and a separate backend admission.
Missing cgroup delegation, runtime provisioning or containment evidence therefore
remains an explicit blocker. Per-process limits and fixture tests do not
substitute for the required observations.

S4, S5 and S6 are separate external lifecycle obligations. This runner does not
mint authentic review, hosted origin, activation permission, installed-artifact
acceptance or release authorization from test success. It emits no production
registry changes. Existing receiving execution and assurance machinery may
produce the relevant observations in their own scopes; those decisions must
retain the same exact frozen identity.

## Invalidation and reverse consumers

Identity includes producer and receiver source worlds, complete compiler and
package closure, executable, lock, mapping, goal, semantic/native bytes,
premises, axioms, platform, resource profile and controls. `invalidate` computes
directly affected tuples, all transitive dependent slices and affected legacy
reverse consumers. Unknown impact invalidates every tuple. Reverse control
success does not replace the required historical native replay observation.

Run the local Python controls with a fresh evidence directory outside the
checkout:

```bash
python -m verification.research.xcomp.qualify_v2 \
  --mode python-controls --output /tmp/permansson-xcomp-candidate-run
```

The output contains the pre-run selection, actual control log and per-tuple
staged report. A nonzero exit caused by omitted live Lean controls is deliberate;
the report shows exactly which controls and execution roles remain outstanding.
An operator seeking candidate qualification must use a clean exact receiver,
the selected runtime/platform and trusted actual evidence producers. A report
alone is never an authorization token.
