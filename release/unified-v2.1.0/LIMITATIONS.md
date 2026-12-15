# Scope and limitations

## Mathematics and evidence

The repository contains the closed original discrete formal core and a large
research library with theorem-specific hypotheses. A successful build checks
the declarations that were compiled. It does not establish that every sentence
in a manuscript is equivalent to a declaration, that a historical criterion
has been independently accepted, or that a mathematical model describes a
particular real-world system.

The 56 historical case dossiers retain their separate criteria and decisions.
The novelty comparison catalog records both completed targeted comparisons
and open work. Neither is silently converted into acceptance by this release.
See the [edition-scoped residual map](../../docs/paper2/RESIDUAL_STATUS.md).

## Native application

- `exact_numeric` concerns the declared finite or bounded input and the
  selected exact calculation.
- `interval_numeric` returns checked enclosures rather than exact values.
- `conditional_numeric` retains the stated premise, including the actual
  sampling-law assumption where the profile requires one.
- `receiving_source` generates source for a specified theorem instance;
  it is not itself a Lean execution report.
- `data_correspondence` checks the supplied representation or law relationship.
- `evidence_only` preserves the scoped evidence and provenance supplied.

The package does not provide an unrestricted optimizer, a general continuous
or countable-state solver, empirical causal identification from one trajectory,
or a universal event classifier. State-marked R6 properties use the declared
state marks. R7 uses its common-clock model and explicit initial conditions.
A composed graph preserves the weakest applicable numerical mode and the
hypotheses of its constituent guarantees.

## Platforms and execution

The native release matrix is Linux x86_64 and CPython 3.12/3.13. It requires
the process controls named in the release policy, including `prlimit`,
`libseccomp.so.2` and pidfds. It does not establish Windows, macOS, other
architectures or other Python versions as supported execution targets.

The selected native worker has its existing restrictions. This is separate
from admitting external process providers or establishing whole-run aggregate
containment on a different host. Those broader contracts remain open until
their actual evidence and required decisions exist.

## Publication and release

A manuscript build, visual inspection or author release is not independent
peer review or journal acceptance. A local package build is not an authenticated
hosted release. Each actual release record must name its source and downloaded
asset hashes. Earlier execution records keep their original commit and tree;
they are never relabelled as evidence for a new release commit.
