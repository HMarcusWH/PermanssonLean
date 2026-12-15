# Permansson unified release 2.1.0

This release joins the native application **0.3.0**, the author manuscript
**2.1.0**, and the mathematical and executable reference guide **2.1.0**.
The application and publication have separate version numbers and publication
records. Their shared source baseline is the actual merge of PR #164,
`80a093c892fbaca2f6f4e3fbd479c52ea95af561`.

## Start here

| Goal | Document or artifact |
| --- | --- |
| Install and run the application | [Current quickstart](../../docs/CURRENT_QUICKSTART.md) and [application README](../../apps/permansson/application-successor/README.md) |
| Read the manuscript | [Manuscript 2.1.0](../../paper2/v2.1.0/README.md) |
| Use the reference guide | [Reference guide 2.1.0](../../docs/reference/v2.1.0/README.md) |
| Understand the exact supported scope | [Capability inventory](CAPABILITY_SCOPE.json) and [limitations](LIMITATIONS.md) |
| Reproduce the release | [Reproduction and publication](REPRODUCTION.md) |
| See what changed | [Release notes](RELEASE_NOTES.md) and [change log](CHANGELOG.md) |
| Review the documentation sweep | [Documentation review](../../docs/DOCUMENTATION_REVIEW_2026-12-15.md) |

## Application scope

The release retains the 26 legacy exact finite numeric profiles and adds a
supported interface to the existing 20 native profiles, covering 30 allowed
profile/mode pairs and 47 literal examples. These interfaces overlap; their
counts must not be added as distinct mathematical capabilities.

`permansson-app` and `permansson-governance` retain their existing commands.
`permansson-native` exposes the versioned native request/receipt interface.
The six modes are `exact_numeric`, `interval_numeric`, `conditional_numeric`,
`receiving_source`, `data_correspondence` and `evidence_only`.

The platform contract is Linux x86_64 with CPython 3.12 or 3.13, the required
process controls and the pinned dependencies. Installed qualification checks
both the direct wheel and a wheel rebuilt from the source distribution on
both Python minors. The 47 examples must agree across all four routes.

The [native release policy](../../verification/application_successor/native_release_policy.v1.json)
defines software release acceptance. The old 0.2.0 release and the optional
full portfolio certificate keep their own contracts and original evidence.
The release workflow records `lean_status=NOT_EXECUTED`. Actual receiving-proof
compilation has its own detached observations; generated source alone never
changes that field to a compiler pass.

## Publication scope

The new manuscript incorporates the 37-chapter integrated edition, source
correspondence and explicit limitations. The reference guide brings together
its 54 chapters and current application instructions. The retained historical
bodies and the December candidate remain available at their original paths.
The new editions are author publications. Independent scholarly acceptance,
empirical identification and blanket novelty certification are not supplied
by compilation, tests or a release tag.

## Source records and published records

`APPLICATION_MANIFEST.json`, `PUBLICATION_MANIFEST.json` and
`CAPABILITY_SCOPE.json` describe the source and artifact bytes in this
checkout. They do not predict a future CI result, merge commit or upload ID.
`SHA256SUMS` binds the files it names without a self-referential commit hash.

The official application release is the successful owner-dispatched workflow
and its four downloaded assets: wheel, source distribution, `SHA256SUMS` and
`release-manifest.json`. Its tag is `permansson-app-v0.3.0`.
The paper/reference release uses `permansson-paper-v2.1.0` and separate assets.
A prepared source tree or local qualification record is not a published
GitHub release. Check the actual release URLs and workflow results.

- [Application release](https://github.com/HMarcusWH/PermanssonLean/releases/tag/permansson-app-v0.3.0)
- [Paper and reference release](https://github.com/HMarcusWH/PermanssonLean/releases/tag/permansson-paper-v2.1.0)

## Completion criterion

The release is complete when the applicable repository checks pass for the
final source, the installed matrix passes, the publication reproduces and
passes its layout/source checks, the PR is merged, and the published downloads
match their recorded source and hashes. Optional cross-provider admission,
aggregate containment, historical independent case decisions and the full
portfolio certificate remain separately scoped work.
