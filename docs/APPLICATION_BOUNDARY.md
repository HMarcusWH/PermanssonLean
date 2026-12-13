# Application contract versus formal verification

[Documentation](README.md) · [Current candidate](UNIFIED_INTEGRATION.md) · [Verification lanes](../verification/research/README.md)

The [Application Standard](../application/README.md) is a separately versioned draft
serialization/validation layer for v0.1.8 Sections 10.5-10.7. Its
[rule crosswalk](../application/APPLICATION_STANDARD.md#1-authority-and-source-crosswalk)
separates source-derived requirements from implementation conventions.

The following table describes the original reporting contract and its surrounding
verification layers:

| Check | What it establishes | What it does not establish |
|---|---|---|
| Lean build/audit | Encoded theorem declarations on the pinned toolchain | Empirical premises or causal identification |
| Runs 17-30 | Executable falsification/regression checks | Deductive proof |
| Release/repository gates | Specified artifact and provenance synchronization | Scientific truth of application inputs |
| Application contract gate | Schema, hash, reference, declared-scope and consistency checks | Mathematical proof, authentic registration, source truth, support, identification or statistical coverage |

The formalization ledger through Proposition 8.1 is unchanged. No application
status field is promoted to a theorem, and no validator PASS promotes an application
to a certified PR. The paper's nine orthogonal certificate dimensions are retained.
A well-formed record may report INVALID or STRUCTURALLY_UNRESOLVED; robust pointwise
PR may retain direction ambiguity or an unresolved uniform gap.

The historical addition of this reporting contract left the original paper,
frozen formalization, citation and release evidence unchanged. Later research
and candidate implementations have their own scope:

| Current candidate layer | What to inspect |
|---|---|
| Numeric/interval receipt | Exact request, selected profile/mode, result and independently recomputed receipt |
| Receiving source | Generated Lean subject and theorem hypotheses; generation leaves compiler execution outstanding |
| Source qualification | Selected commit/tree, compiler, exact methods and all-phase observations |
| Installed qualification | Actual wheel/sdist bytes, interpreter routes and receiving executions |
| Provider review | Selected backend and host controls, plus its separate reviewed evidence |
| Historical case/publication decision | The applicable review record and its source/run/reviewer bindings |

Use the [walkthrough](APPLICATION_WALKTHROUGH.md) and
[canonical handoff](operations/UNIFIED_INTEGRATION_HANDOFF.md) for those checks.
The [historical roadmap](FUTURE_THEORY_ROADMAP.md) and
[later-source crosswalk](research/README.md) keep their mathematical scope distinct.
