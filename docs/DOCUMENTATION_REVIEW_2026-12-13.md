# December documentation review

[Documentation](README.md) · [Current integration](UNIFIED_INTEGRATION.md) · [Research chronology](research/README.md) · [Replay handoff](operations/UNIFIED_INTEGRATION_HANDOFF.md)

## Audited source and coverage

The audit of 13 December 2026 used the [merged #162 source](https://github.com/HMarcusWH/PermanssonLean/commit/77e990cdd780df9a717ce207e7ad2ea90fe3c610),
tree `282c13b4d31642a91fdb8d84c4a943af2896a02f`. Its 3,392 tracked files included
530 documentation/publication candidates: 351 Markdown, 75 TeX, 88 text, 14 PDF,
one HTML and `CITATION.cff`. Eleven archives contained 107 documentation members,
classified as 56 tracked duplicates, 36 earlier-archive duplicates and 15 unique
variants.

Unique prose was read, duplicate bodies compared, generated records inventoried,
and source/PDF pairs examined in their declared roles. All 47 inherited
manuscript chapter/appendix bodies and the complete 4,138-line original guide
were covered. This was documentation/source-correspondence review; it did not
constitute a fresh independent proof certification or all-pages visual approval.

The baseline disposition ledger had 118 update recommendations, 364 historical
or evidence preservation decisions and 48 keep decisions. Preservation can call
for a current outer wrapper or navigation route without changing the payload.

## Baseline navigation findings

| Check on the audited #162 source | Observation |
|---|---|
| Markdown/HTML graph | 352 pages and 6,228 parsed links |
| Repository-relative paths and local headings | 2,928 existing targets and 2,145 resolving headings; no missing target or unresolved heading detected |
| Current source-line references | 104 within source bounds |
| Pinned GitHub object references | 783 objects present in the cloned history; checked historical fragments also resolved |
| Reachability from root and docs README | 110 pages outside those reading paths; 98 with no incoming document hyperlink |
| PDF annotations | 5,976, including 3,468 resolving named internal destinations |
| Candidate TeX | 57 inputs, 703 references, 75 citations and 628 labels; no missing target or duplicate label detected |

The graph excludes references carried only by JSON, source catalogues and
archives. Other external URLs were inventoried without a new availability claim.
These are baseline results, not an assertion that the number of links or pages
stays unchanged after this refresh.

## Changes and reader routes

- The [unified map](UNIFIED_INTEGRATION.md) names the #162 integration baseline
  while retaining #156 as its origin and 9 December as the candidate edition.
- The [walkthrough](APPLICATION_WALKTHROUGH.md#run-the-example-collection)
  exposes all 47 V2 examples and separates receipt reproduction, source generation,
  compiler execution and installed qualification.
- The [research chronology](research/README.md) connects historical OPEN/DRAFT
  language to later bounded providers, preserving the original hypotheses and
  case decisions.
- The [candidate correction index](paper2/CANDIDATE_CORRECTIONS.md) locates
  existing editorial notes and the new C33/G04 correspondence clarification,
  source-catalogue wording and CQ1 `eta` erratum.
- The [operations](operations/README.md), [verification](../verification/research/README.md),
  [novelty](../research/novelty/README.md), [composition](../research/post_v201/composition/README.md)
  and [observations](../research/post_v201/unified_integration/observations/README.md)
  indexes connect current commands to dated source and evidence.

Original releases, citation metadata, retained manuscript/guide bodies,
source-bound specifications, raw historical evidence and acceptance fields keep
their own identities. The mechanical 67-document preservation list is not the
complete set of immutable promises; the exact closure-spec package and C10
specification have additional bindings.

The [A2 successor identity check](../verification/research/pr113_a2_successor_identity_v2.py)
compares the entire historical tree with an exact inventory of permitted
changes. It covers prose as well as code. The [current quickstart](CURRENT_QUICKSTART.md),
[guide to the lane records](LANE_READING_GUIDE.md) and
[paper-closure reading guide](../research/paper_closures/READING_GUIDE.md)
carry the updates for 18 protected documents. When extending these guides,
keep the originals byte-identical and check the historical comparison before
starting a full replay.

## Reproduction and evidence identity

Finish tracked documentation, generated catalogues, candidate PDFs and manifest
changes before selecting a replay commit. The [canonical order](operations/UNIFIED_INTEGRATION_HANDOFF.md#source-identities-and-replay-order)
and [environment preparation](operations/UNIFIED_INTEGRATION_HANDOFF.md#prepare-the-replay-environment)
define the source, foundation, installed and historical-export lanes.

Final replay receipts belong outside every Git ancestor and identify the actual
selected head/tree, environment, commands, results and retained hashes. Attach
them through the PR and CI evidence records. Committing a new receipt changes
the source identity and requires a newly selected replay. The actual future
merge and its push workflows form a separate evidence subject.

A source catalogue is an identity/correspondence inventory. Literal concordance,
compiler observations, installed artifacts, independent case acceptance and
publication approval retain separate contracts. A generated report or zero
process exit alone does not establish that all required observations passed.
