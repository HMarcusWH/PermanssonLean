# Volume G - Unified integration, exact evidence, and receiving proofs

This volume extends the complete historical six-volume reference reproduced above. It explains the candidate interface and the new mathematical bridges. The dated historical execution records remain historical. Current source, numerical, compiler, provider, installed-artifact and review statuses are carried by the generated source catalog and unified status ledger; a chapter's existence grants none of them.

## G01. Selecting a source, mode, and authority

**Objective.** State exactly which object a result proves and who owns its interpretation.

**Definition.** A candidate request selects a versioned capability/mode/platform/provider tuple. The request, original model, semantic conversion, output witness, proof source where applicable, executable and dependency closure, and execution attempt belong to one evidence subject. A numerical receipt, an interval, a conditional theorem, source-replayed proof, receiving Lean proof and evidence-only reference have distinct meanings.

**Source correspondence.** The candidate entry point is `permansson_app.successor_candidate_v2`; its explicit registry is `data/successor_candidate_registry.v2.json`. Subject binding and receiving execution live under `proof/`; origin, provider and authority contracts live under `federation/`. Read their current exact source and tests before interpreting a reported mode. The production 26-profile registry and C10/C11 routes retain their previous contracts.

**Worked reading.** A supplier returns a signed result claiming that an LP is infeasible. A valid signature authenticates the statement's origin and scope. It does not show infeasibility. The receiver must independently check a valid strict Farkas witness for the original LP. If the supplier merely timed out, the correct outcome is a provider/resource failure. A failed search is not an infeasibility theorem.

**Claim boundary.** Neither a valid signature nor a source hash grants execution permission, scientific acceptance or active-release support. Caller-provided `approved` or `qualified` flags cannot alter receiver policy. Conditional antecedents survive composition until actually discharged.

## G02. Counts, probabilities, and killed mass

**Objective.** Keep raw observations separate from the probability measure they represent.

**Definition.** Given a complete distinct carrier and repeated entries `(label,mass)`, aggregate the masses by label and divide by a strictly positive total. The represented law is a normalized row. Preserve the raw entries and total separately. Counts require integers; rational masses are a different declared input kind.

**Source correspondence.** `Compatibility/FiniteLawCorrespondenceV2.lean`, the existing `FFBBPFiniteLaw.lean` and `FFBBPSelectedCounts.lean`, and the application's `federation/finite_law_v2.py`.

**Worked calculation.** Entries `(a,2),(a,1),(b,3)` aggregate to counts `(3,3)` and normalize to `(1/2,1/2)`. Entries `(a,1),(b,1)` represent the same row but have a different sample size. Dropping the repeated `a` entry changes the law to `(2/5,3/5)`. An all-zero input cannot be normalized.

**Rational inputs.** The source theorem takes natural counts. For each rational list, multiply every mass by one positive common denominator. Every atom total and the overall total acquire the same factor, so the normalized row is unchanged. For example, $(1/3,2/3)$ becomes $(1,2)$ with scale three. Preserve the original list, scale and provenance. This conversion supplies no evidence that three observations occurred.

For a probability row `(1/4,3/4)`, killing the second label produces `(1/4,0)` with total `1/4`. That total is survival mass. Renormalizing to `(1,0)` requires a separate conditioning operation and discards the survival probability.

The finite convention is `TV(p,q)=1/2 * sum(abs(p-q))`. A common stochastic channel contracts this distance. If the channel changes, add or independently control that change; equality of dimensions does not imply equality of channels.

**Claim boundary.** Same law is not same data. The finite receiver does not infer a sampling design, independence, structural correctness or permission to redistribute upstream source. Unsupported signed/noncommensurate objects do not become finite probabilities through a permissive parser.

## G03. Observations and complete history quotients

**Objective.** Check the joint law of what an observer can actually see.

**Definition.** A finite protocol declares a readout, intervention labels, restart support and, for each state and label, the joint row of emitted mark and successor. A stable partition must preserve the readout and every mark/next-block mass for every declared intervention.

**Source correspondence.** `ApplicationBridge/HistoryQuotientReceiptV2.lean` connects rational aggregation to the existing `HistorySemantics` protocol, verifies each partition refinement, identifies the final coarsest stable partition and transports finite marked scores. The application proof emitter uses the original complete input, including all labels and comparison histories.

**Worked calculation.** Fair mass on `(0,0),(1,1)` and fair mass on `(0,1),(1,0)` have equal marginals and disjoint joint support. Joint TV is one. A checker that compares only two fair marginals would miss the equality-event difference.

To verify a quotient, begin with the readout partition. In every refinement round compare the full vector of mark/next-block masses under all labels, splitting any class whose vector differs. Retain the checked chain until a fixed point. In a finite state set a strict split can occur only finitely often. A supplied final partition alone does not establish that it is the coarsest stable one.

**Checking an arbitrary stable refinement.** Give the finitely many readouts distinct natural-number codes. Each coarser block is a union of classes of the refinement. Summing their joint mark masses shows, round by round, that two starts together in the refinement stay together in the final checked partition. Apply `same_class_value` to the final code with the indicator of a single mark word and terminal readout. The expected indicator is that record's probability. Repeating this for every record recovers the finite law.

**Claim boundary.** A fixed-label restart signature and an arbitrary label-schedule transport theorem have different quantifiers. Preserve the actual theorem used. Equal baseline futures do not show equality under an omitted intervention. Richness, causal discovery and infinite-history identification require their own premises.

## G04. Equilibrium approximations and actual finite path properties

**Objective.** Connect a finite computed score to the correct process law.

**Definition.** For a start `y`, horizon `T` and state prefix `z0,...,zT`, its probability is the start indicator times the product of successive induced transition atoms. Exact finite summation of a rational prefix score therefore gives its canonical-law expectation. The receipt binds model, feasible actions, start, horizon and score carrier.

**Source correspondence.** `Composition/FiniteMarkedPathPortV2.lean` exposes `actual_value`, `actual_effect` and the receiving composition port. The file's scope allows marks that are functions of the declared state. Hidden realized action marks need an augmented model or their own law correspondence.

**Worked calculation.** One world state can have action `a` with certainty in one model and action `b` with certainty in another, while both always return to the same state. State-path TV is zero, but the first-action indicator separates the models with probability one. A state-path bound does not certify that action-marked event.

For two intervention legs, if baseline and intervention value errors are at most `eb` and `ej`, then the approximate absolute effect is at least the reference absolute effect minus `eb+ej`. This inequality must hold on the entire original comparison domain. With a one-step action discrepancy `1/10`, no other discrepancy, and horizon three, each leg's product bound is `271/1000`; a reference margin of one gives lower bound `229/500` after subtracting both errors.

**Claim boundary.** A regret value retains its payoff units. It is not automatically a TV bound, a regime predicate or an empirical guarantee. Equal reported objectives do not identify the path laws that produced them.

## G05. Common-clock intervals and uniform absolute margins

**Objective.** Distinguish endpoint values, through-time events, signed effects and absolute effects.

**Definition.** For rate `lambda>0` and stochastic skeleton `K`, the endpoint operator is the Poisson mixture `exp(-lambda*t) sum_n ((lambda*t)^n/n!) K^n`. Through-time survival uses the killed skeleton and includes time zero. Actual continuous-path correspondence is a separate premise from a scalar exponential enclosure.

**Source correspondence.** `ContinuousTime/KilledIntervalPort.lean` and `FullDomainIntervalPortV2.lean` bind the actual clock laws, signed score enclosures, explicit finite mixtures and complete comparison domain. `federation/exp_enclosure_v2.py` has a separate provider route whose execution and platform qualification must be established by its actual receipt.

**Worked calculation.** A symmetric two-state chain at rate `a` retains its starting state at time `t` with probability `(1+exp(-2*a*t))/2`; it survives in that state throughout `[0,t]` with probability `exp(-a*t)`. Exit followed by return explains the difference.

Given a signed interval `[l,u]`, the absolute lower bound is `-u` if `u<0`, `l` if `l>0`, otherwise zero. The upper bound is `max(abs(l),abs(u))`. For effect intervals `[-3/5,-2/5]` and `[1/3,1/2]`, the uniform absolute lower bound is `1/3`, although the direction differs by start. An interval crossing zero gives no strict positive certificate. A strict threshold needs a lower endpoint strictly beyond that threshold.

The optional `ContinuousTime/ExtendedClock/` construction uses a measurable state-dependent dwell function with a strictly positive uniform lower bound and a finite upper bound. Its conditional holding law is the Dirac probability at that state's dwell. It constructs the actual physical path from a complete embedded sequence, derives nonexplosion, proves a measurable source-space through-time retention event, and identifies the first exit at the corresponding physical arrival. The source law on embedded sequences is declared separately; a causal or Markov interpretation of that source law needs its own justification.

If the dwell functions differ by at most epsilon at every state, the first `n+1` holding times give an arrival discrepancy at most `(n+1)*epsilon`. If one clock's arrivals are all earlier, its retention event is contained in the slower clock's retention event under the same embedded trajectory. The exact boundary includes an embedded arrival occurring at the horizon. A self-transition need not be a visible state jump. These are different-clock statements with their own premises.

**Claim boundary.** Rate limiting is not cumulative CPU accounting, and a time-step estimate does not establish a common-clock process theorem. The optional deterministic-holding construction is a separate mathematical slice; diffusion, general piecewise-deterministic dynamics and a general controlled semi-Markov solver remain outside it. Calendar occupation weights elapsed durations, not just tick counts.

## G06. Complete belief-policy laws

**Objective.** Verify feasibility and terminal law across the whole observable policy tree.

**Definition.** In transition-first filtering the chosen control precedes the hidden transition and the next observation. An initial sensor may create a separate observe-first step. A complete feasible policy has legal continuations on every reachable observation branch. Its value is option-valued: no complete policy differs from an attained value of zero.

**Source correspondence.** `ApplicationBridge/BeliefLawReceiptV2.lean` packages complete optimum, actual behavioral-policy bound, selected policy legality and attainment, and actual terminal law into `CompleteLawGuarantee`. It reuses `Composition/CompleteBlindValue.lean` and finite chronology correspondence.

**Horizon convention.** The finite receipt uses an initial sensor at the prior state. The first chronological index has a dummy action and no physical transition. Each initial observation selects a tree of depth $h$, so $h+1$ chronological indices contain $h$ physical transitions. At $h=0$ only the initial observation occurs. Check a nonempty action carrier, exact menus, the legal trees and the terminal probabilities of those same trees. The admissible trees can vary with belief support.

**Worked reading.** Suppose at least one decision remains. If the physical state can be either `s0` or `s1`, the observation is identical, and their legal action sets are disjoint, no blind action is legal on the supported belief. A randomized action cannot put total mass one on an empty intersection of legal menus. The policy is infeasible. If both states admit an action and the terminal reward is zero, a legal policy has value zero. A checker must preserve this distinction, including after future observations.

If a residence flag is hidden, augment the hidden state with that monitor before filtering. The same physical belief can correspond to different probabilities that the requirement is already complete. A policy based on physical belief alone then lacks sufficient information for the reward.

The optional `PartialObservation/AdvancedControl/` construction handles countably indexed actions with measurable feasible sections and a nonempty menu at every declared state. It constructs a measurable least positive-error selector and proves its pointwise legality. With bounded measurable scores it approximates the countable supremum to any positive epsilon. The separate kernel theorem joins the policy to its actual finite-horizon return and accumulates the approximation error across the horizon.

For scores `a/(a+1)`, the supremum is one and no finite action attains it. Positive-error selection still exists. A zero-error claim needs an attainment argument. Feasibility at a state of zero initial probability remains part of the declared pointwise policy contract. A measurable threshold transition can be discontinuous, so the countable result does not infer a weak-Feller property from the existence of a conditional distribution.

**Claim boundary.** Finite null-branch totalization does not establish a unique posterior at every point of a nonatomic observation space. General disintegration is relative to the observation marginal and is ordinarily almost everywhere. The countable positive-error theorem retains its actual kernel and bounded-reward premises and makes no general decentralized or continuous-time POMDP claim.

## G07. Identified sets, count coverage, and real outer domains

**Objective.** Report exactly what the compatible structural family entails.

**Definition.** In a finite enumerated family retain models whose literal observation or count predicates match the declared design. Compute signed minima/maxima and minimum absolute effect across every retained model and comparison start. Empty compatibility is an incompatibility outcome, not a vacuous positive margin. A compatible set is not a posterior distribution.

**Source correspondence.** `ApplicationBridge/IdentifiedSetReceiptV2.lean` binds observation rows and effects to actual finite models. `Identification/OuterSet/CertifiedBounds.lean` separately proves affine bounds on all real points in a rational polytope and transfers them to a nonempty included compatible set.

**Worked calculation.** Two observationally indistinguishable models have attainable signed effects $\{-1,+1\}$. Their smallest enclosing interval is $[-1,1]$. Only the two endpoints are attainable. Their minimum absolute effect is one and their direction is unresolved. The enclosing interval alone allows zero. Averaging the effects assumes a distribution over models that the compatible set does not supply.

For a real outer domain, translate `z=x-lower`. Independently verify all normalized constraints and primal/dual certificates for `c` and `-c`, then restore the objective offset. Weak duality bounds every real competitor; it is not merely a grid check. A compatible-set inclusion premise and its own member witness transfer the result. Nonemptiness of the larger polytope does not establish nonemptiness of the compatible set.

A simultaneous count-law coverage claim requires actual sampling laws, a prospectively registered design and the stated correction. The union bound does not require independence between exclusion events, but each marginal test law still needs justification. Raw counts alone do not provide it.

**Claim boundary.** A real affine outer bound does not supply nonlinear identification, empirical model membership, statistical coverage of the outer domain or an unrestricted solver.

## G08. Reproduction, review, and remaining gates

**Objective.** Reproduce candidate evidence without promoting a result beyond what ran.

**Definition.** Qualification is tied to exact source, dependencies, executable, interpreter, platform, request and run attempt. A full-source dossier, a compiler transcript, an installed artifact run, a hosted CI run and an independent reviewer decision remain distinct records.

**Source correspondence.** `verification/research/historical_case_dossier_v2.py` preserves 56 separately namespaced cases and the full 259-declaration target. `research/novelty/` holds literal statement and primary-literature inventories. The source catalog generated beside this guide binds the new chapters to actual source bytes. `research/post_v201/unified_integration/` holds effective status and package qualification.

`verification.research.historical_case_execution_v2` executes that exact target. It selects a clean source commit and tree and an explicitly pinned compiler, freshly compiles all 137 owning modules, and runs the full type/axiom probe twice against the measured compiled closure. Its detached report keeps local execution distinct from authenticated hosted provenance and reviewer decisions. A failed or interrupted command retains its failure and cannot become a completed export.

**Worked reproduction.** Run the preserved numerical example scripts and the new exact rational companion. Regenerate the literal catalogs after source freeze. Build the manuscript twice in clean output directories with a fixed document clock. Compare the PDF digests and inspect the rendered pages. For application qualification, separately install the exact wheel and sdist-derived wheel outside the checkout in actual Python 3.12 and 3.13 environments. An ambient `PYTHONPATH` success is not a standalone installed test.

The installed qualification runner persists bounded command logs while commands run, together with a separate per-test progress file. A progress file marked incomplete remains diagnostic evidence. Only a completed outcome inventory with every required method passing satisfies the suite contract.

The operational compatibility driver freezes actual provider checkouts, input bytes and policies, then executes only registered source, native, receiving and independent-check adapters. Preparation discovers future replay policies without qualifying a tuple. The accepting pass reruns the computations; incomplete required jobs leave the portfolio incomplete and produce a nonzero exit. Native conditional results retain the separate reference execution and exact used antecedents.

The provider candidate seals an exact finite runtime closure into a read-only private root and accounts for the receiver, guards and worker descendants in one enclosing resource domain. It additionally charges the host reader's CPU and conservative peak resident memory. Real kernel, cancellation and descendant-lifetime observations are still required before admission. The public external-provider gate remains closed until those requirements are satisfied.

Detached reviews are checked against a digest-pinned receiver-owned policy: current reviewer identity and role, case and source scope, run/attempt, expiry, revocation and supersession. Self-review cannot serve as independent acceptance. A mathematically relevant review must address the exact criterion and remaining historical objections.

**Claim boundary.** No original acceptance state is changed by this guide. Unavailable aggregate kernel enforcement leaves affected native tuples disabled. Primary-text discovery is not a completed comparison; unreviewed priority and publication are not inferred from compilation. A changed source dependency requires a new relevant execution record.
