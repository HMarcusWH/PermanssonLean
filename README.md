# PermanssonLean

**What keeps a pattern going, and does it depend on how people make decisions?**

Imagine a resource that alternates between depleted and replenished. A low-impact
action lets it recover. A high-impact action depletes it again. Over time, the
system spends half its time in each state. Now change the rule for choosing an
action while keeping the physical response fixed. Does the pattern survive?

A **Generated Regime (GR)** describes a persistent pattern in a process.
A **Permansson Regime (PR)** also depends on a specified strategic component.
Testing that dependence means choosing what to replace, what to hold fixed
and which outcome to compare. [Chapter 27](paper2/v2.1.0/sections/C27.tex)
and the [Lean proof](PermanssonLean/Examples/PeriodicExactGR.lean) show why
the alternating system qualifies as an exact GR. Strategic dependence needs
the additional intervention test.

[Paper PDF](paper2/v2.1.0/Permansson_Regimes_v2.1.0.pdf) · [Reference PDF](docs/reference/v2.1.0/Permansson_Reference_v2.1.0.pdf) · [BibTeX](paper2/v2.1.0/CITATION.bib) · [Research calculations in 0.4.1](apps/permansson/application-successor/docs/RESEARCH_040.md) · [Application releases](https://github.com/HMarcusWH/PermanssonLean/releases) · [Research archive](docs/archive/README.md)

## Start here

| I want to… | First step |
| --- | --- |
| Understand the theory | Read [the two-state proof](docs/PROOF_GUIDE.md#follow-a-core-proof), then [the paper and its definitions](paper2/README.md). |
| Try a calculation | [Run a short Python example](#try-an-exact-calculation) in a checkout. Only the standard library is needed. |
| Test a strategic intervention | [Run the 0.4.1 example](apps/permansson/application-successor/docs/RESEARCH_040.md#change-one-assumption), change the target from one half to one third and compare the two receipts. |
| Verify a saved result | [Install 0.4.1](apps/permansson/application-successor/README.md#install-the-published-release) on Linux x86_64 with CPython 3.12 or 3.13, then [change one input and verify the result](docs/APPLICATION_WALKTHROUGH.md#first-replay). |
| Check a mathematical claim | [Find the statement](docs/archive/CLAIMS.md), compare its assumptions with the [formalization map](docs/CURRENT_FORMALIZATION_MAP.md) and [build the relevant library](#build-the-lean-libraries). |
| Assess an empirical claim | [Trace the observations and assumptions](docs/research/EMPIRICAL_GUIDE.md) that connect a model to data. |
| Compare editions or cite a result | Open the [chronology](docs/archive/README.md), [edition comparisons](docs/archive/EDITION_CHANGES.md) or [citations](paper2/README.md#citation). |

**Upgrading from 0.4.0?** Version 0.4.1 corrects receipt validation.
[Recheck saved results](apps/permansson/application-successor/README.md#recheck-a-saved-result)
against the original inputs. The mathematical libraries and request formats are unchanged.

For reproduction, reporting or contributions, use the [documentation index](docs/README.md).

## Try an exact calculation

From the repository root with Python 3.12 or 3.13, run

```bash
python3 -B paper2/v2.1.0/computations/unified_exact.py
```

Look for `one_leg_loss` of `271/1000` and `two_leg_margin_lower` of `229/500`.
The original effect is 1. Approximation can change both the baseline and the
intervention by up to 271/1000 each. Subtract both errors and the guaranteed
margin is still positive, at **1 − 2 × 271/1000 = 229/500**.
[Trace the bound](docs/PROOF_GUIDE.md#r6-finite-state-histories) or
[inspect the assumptions in Chapter 33](paper2/v2.1.0/sections/C33.tex).

<a id="papers-provenance-and-verification"></a>
<a id="current-manuscript--author-preprint-v210"></a>
<a id="technical-reference-guide--v210"></a>

## Papers and research history

Marcus Hermansson’s *Permansson Regimes: Structure, Intervention, and Computation
Beyond Equilibrium* is available as an [author preprint, v2.1.0](paper2/v2.1.0/README.md).
The [technical reference](docs/reference/README.md) connects the mathematics
to calculations and source files. For the preprint use the [edition citation](paper2/v2.1.0/CITATION.bib).
GitHub’s [root citation](CITATION.cff) describes the original v0.1.8 formalization companion.

<a id="current-manuscript--reviewed-second-edition-v201"></a>
<a id="preserved-reviewed-manuscript-v201"></a>
<a id="current-reference-guide-and-module-crosswalk--v111"></a>
<a id="preserved-reference-guide-v111"></a>

| Milestone in 2026 | What changed |
| --- | --- |
| August · [Equilibrium-generated regimes](paper/supporting/foundational/README.md) | The first paper asks what persists under a selected equilibrium. |
| August–September · [General framework](paper/README.md) | The framework broadens to strategic processes. The [early drafts](docs/archive/EDITION_CHANGES.md) lead to the discrete core formalized for v0.1.8. |
| October · [Research companion v0.2.0](release/v0.2.0/README.md) | Later mathematical results have their own theorem map and assumptions. The [closure manuscript](research_papers/mathematical_closure/README.md) remains a draft. |
| November · [Reviewed draft v2.0.1](paper2/v2.0.1/README.md) | The 31 sections and 16 appendices bring the earlier strands together. The [46-chapter guide](docs/reference/Permansson_Mathematical_Reference_Guide_v1.1.1.pdf) has its own [history](docs/archive/GUIDE_HISTORY.md). |
| December · [Integrated edition v2.1.0](docs/UNIFIED_INTEGRATION.md#read-the-new-chapters) | Six chapters and eight guide chapters extend the discussion to histories, continuous time, control, identification and verification. |

[Browse all editions](docs/archive/README.md) · [Find original sources](docs/archive/SOURCES.md) · [Follow the Lean research history](docs/research/README.md)

## Repository architecture and version boundaries

| Component | Purpose |
| --- | --- |
| [PermanssonLean](PermanssonLean.lean) | Frozen discrete core of **Permansson Regimes: A General Framework for Strategic Dynamics Beyond Equilibrium v0.1.8** through Proposition 8.1. The Lake package version remains `0.1.0`. |
| [PermanssonResearch](PermanssonResearch.lean) | Later mathematics in a separate Lean library. Start with the [proof guide](docs/PROOF_GUIDE.md). |
| [Application 0.4.1](apps/permansson/application-successor/docs/RESEARCH_040.md) | Explore 44 checked research operations. Use `permansson-native --research-list` to find an operation and its paper references. [Release procedure](apps/permansson/application-successor/docs/RELEASE_ACCEPTANCE.md). |
| [Numeric and native interfaces](apps/permansson/application-successor/README.md) | `permansson-native` supplies 20 profiles, 30 profile/mode pairs and 47 examples. The [26 retained numerical profiles](apps/permansson/application-successor/docs/CAPABILITY_SCOPES.md) overlap that scope. |
| [Application Standard](application/README.md) | Draft v0.1.0 provides a reporting format and consistency checks for theory v0.1.8. |

## Build the Lean libraries

Use elan and the pinned [Lean 4.34.0 toolchain](lean-toolchain) and
[dependencies](lake-manifest.json). From the repository root, run

```bash
lake exe cache get
lake build
lake build PermanssonResearch
```

The default build covers the frozen core. The last line adds the research
library. [Choose a verification task](docs/VERIFYING_A_CHECKOUT.md) or see
[build instructions and checkpoints](docs/RESEARCH_BUILD.md).

## Two supported proof-replay applications

<a id="c10-frozen-six-state-strategic-intervention-replay-v010"></a>
<a id="c11-finite-rational-stationary-family-replay-v020"></a>

[C10](apps/permansson/closure-successor/README.md) compares interventions in a
fixed six-state model. [C11](apps/permansson/closure-successor-c11/README.md)
checks stationary families in finite rational chains. For worked commands and
the difference between numeric and Lean replay, see [finite examples](docs/README.md#finite-examples).

## Draft application-reporting standard

[Validate a report](docs/CURRENT_QUICKSTART.md#getting-started) or
[inspect the fixtures](application/examples/README.md). A structurally valid
report can still leave the scientific claim unresolved.

## Mathematical scope and open boundaries

A proof holds under its stated assumptions. A receipt records a computation
on a particular input. Deciding whether those assumptions describe an
observed system requires [separate evidence](docs/research/EMPIRICAL_GUIDE.md).
The [case decisions](docs/paper2/RESIDUAL_STATUS.md) and
[open comparisons](research/novelty/prior_art_comparison.md) retain their
own review criteria. This edition is an author preprint.

<a id="historical-verified-source-checkpoint"></a>

[October build checkpoint](docs/RESEARCH_BUILD.md#verified-integrated-checkpoint--19-october-2026) · [Application release checks](https://github.com/HMarcusWH/PermanssonLean/actions/workflows/application-release.yml) · [Contributing](docs/CURRENT_QUICKSTART.md#contributing)

**Acknowledgements**

The author gratefully acknowledges Luetin09, whose systems-level analysis of the Warhammer 40,000 fictional universe provided creative inspiration for the development of this framework.

The initial conceptual precursor, *The Octarius Equilibrium*, emerged from an analysis of Ork–Tyranid co-escalation and asymmetric endogenous self-limitation. This speculative exercise subsequently motivated the broader mathematical investigation of equilibrium-generated regimes and constitutive regime formation.

The acknowledgement concerns intellectual inspiration; responsibility for the mathematical formulation, derivations, and conclusions remains with the author.
