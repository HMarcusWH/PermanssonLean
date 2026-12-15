# Documentation inventory

[Publication history](README.md) · [Source register](SOURCES.md) · [Original inventory](../DOCUMENTATION_INVENTORY.json) · [December review](../DOCUMENTATION_REVIEW_2026-12-15.md)

The [merged edition](https://github.com/HMarcusWH/PermanssonLean/tree/399623db9407083eb9edebc9df31f9c349efe479) contains **622 tracked documents**. Of the 546 paths in the earlier inventory, 507 retained the same Git blob and mode, 39 changed and none disappeared. The edition added 76 paths. Use the [comparison script](inventory.py) to look up any file and see what changed again on a later branch.

## What changed between the two snapshots

| Snapshot | Commit | Git tree |
| --- | --- | --- |
| Original inventory, PR #164 | `80a093c892fbaca2f6f4e3fbd479c52ea95af561` | `94f67e78cbb804ea4c49f3e10a30087898c18feb` |
| Merged edition, PR #165 | `399623db9407083eb9edebc9df31f9c349efe479` | `92080efc4b0613ff40da19eba8585bc2c3840c07` |

| Document role | Changed | Added |
| --- | ---: | ---: |
| Current reader guidance | 23 | 1 |
| Application guidance | 14 | 0 |
| Edition-specific guidance | 2 | 3 |
| Publication files and authoring sources | 0 | 64 |
| Release guidance | 0 | 5 |
| Dated records | 0 | 2 |
| Operational reference | 0 | 1 |

The 622 paths comprise 376 Markdown, 134 TeX, 88 plain text, 16 PDF, six BibTeX, one CFF and one HTML file. The original filter also includes `.docx`, `.rst` and `.rtf`. Neither snapshot has any of those three formats. A path counts once even when other paths contain identical bytes.

## Generate a file-by-file comparison

Run these commands from the repository root in a full Git clone with Python 3 and a POSIX shell. The script reads both pinned trees and checks the earlier path list, modes and Git blob IDs against the preserved inventory from PR #165. A missing object requires a clone containing both merges. The report goes outside the checkout so it cannot enter its own results.

```sh
review=$(mktemp -d)
python3 -B docs/archive/inventory.py --ref 399623db9407083eb9edebc9df31f9c349efe479 > "$review/edition.json"
python3 -B docs/archive/inventory.py --ref HEAD > "$review/branch.json"
python3 -B docs/archive/inventory.py --worktree > "$review/local.json"
printf 'Reports in %s\n' "$review"
```

For example, list the branch changes since PR #165, including additions and removals. Substitute `local.json` for `branch.json` to review edits before committing.

```sh
python3 - "$review/branch.json" <<'PY'
import json, sys
with open(sys.argv[1]) as source:
    report = json.load(source)
print(report["summary"]["pr165_to_selected"])
for group in ("documents", "archives", "supplemental_data"):
    for row in report[group]:
        change = row["pr165_to_selected"]
        if change not in ("unchanged", "absent"):
            print(change, row["path"])
PY
```

- **Read the snapshots.** Each row gives the path and its `pr164`, `pr165` and `selected` identities. A null identity means the path was absent. Compare `pr164_to_pr165` for the edition and `pr165_to_selected` for the later changes. A move counts as removal and addition. Summary counts omit zeroes. The edition report should show 622 unchanged in the second comparison.
- **Interpret the categories.** Original paths retain their PR #164 roles, including the 39 changed paths. The script assigns the 76 additions by location and file role. Later documents under `docs/archive/` have a separate archive category. The [empirical guide](../research/EMPIRICAL_GUIDE.md) joins current reader guidance. Other new paths are flagged for review. To judge a claim, inspect the actual change and its evidence.
- **Choose the comparison.** A commit gives reproducible Git identities. The working tree includes nonignored untracked files and uses on-disk bytes and modes, including unstaged edits. Line-ending conversion or checkout filters can change the local hashes. Use the committed report for attribution.

## Data and archives outside the count

The `supplemental_data` rows list CSV, TSV, JSON and JSON Lines files under `docs/`. They include the original inventory and, on branches carrying them, the claim and guide-target tables. Run `git ls-files -- docs/archive/` to find the tracked [source register](SOURCES.md), companion data and tools together. For released assets and their SHA-256 values use the [publication manifest](../../release/unified-v2.1.0/PUBLICATION_MANIFEST.json).

The `archives` rows identify all 12 tracked ZIPs at PR #165. The review checked the ZIP member lists and CRCs for 451 direct entries. Eight nested ZIPs match the corresponding standalone evidence files byte for byte.

| Container or group | ZIPs | Direct entries | Purpose |
| --- | ---: | ---: | --- |
| [November sources and concordance](../../paper2/v2.0.1/Permansson_Regimes_v2_0_1_Source_and_Concordance_2026-11-20.zip) | 1 | 142 | Manuscript, review, sources and the earlier-source inventory under `Permansson_Regimes_v2_0_1/coverage/inventory/` |
| [December source companion](../../paper2/v2.1.0/Permansson_Publication_v2.1.0_Source_Companion.zip) | 1 | 107 | Paper and reference sources with supporting data |
| [Research kit](../../release/Permansson_v0.2.0_research-kit.zip) | 1 | 27 | Companion and seven evidence ZIPs |
| [Release evidence](../../release/v0.2.0/evidence/c10/) | 7 | 91 | C10 records for A3, C69, C70, D2, E1, F1 and X1 |
| [Archival supplement candidate](../../archival/v0.2.0/publication-candidate/Permansson_v0.2.0_archival-supplement-1.zip) | 1 | 71 | Offline reproduction materials and the R evidence ZIP |
| [Supplement evidence](../../archival/v0.2.0/supplement-1/evidence/R-c10.zip) | 1 | 13 | C10 record for R |

Embedded documents and references to earlier works stay in their own inventories. The script compares the outer ZIP blobs. The member checks above describe the pinned edition. A later change to a container calls for a fresh inspection of its contents.
