# Run the research examples in Permansson 0.4.1

**Does a change in decision making destroy a persistent pattern?** Start with
two states that alternate forever. The long-run share of time in the high
state is one half. Replacing the update rule so that both states lead to high
changes that share to one. The example asks a second question too. What is
the probability that the system eventually stays high forever?

## Get the application

Use Linux x86_64 with CPython 3.12 or 3.13 and the
[worker prerequisites](../README.md#worker-prerequisites).
For a checkout, follow the [source installation](../README.md#install-from-a-source-checkout).
For a published build, look for `permansson-app-v0.4.1` in
[GitHub Releases](https://github.com/HMarcusWH/PermanssonLean/releases).
The tag and signed-in owner workflow recorded in its manifest establish which
build was published. A checkout can precede publication.

If using the release, download its four assets to an empty directory. From
that directory in a fresh Bash session, run the following. Check the commit
and workflow run printed below against the release on GitHub. The checksums
alone detect file corruption. They cannot establish who published the files.

```bash
set -e
unset PYTHONPATH PYTHONHOME
sha256sum -c SHA256SUMS
python3.13 -m venv .venv  # or python3.12
. .venv/bin/activate
python -I - <<'PY'
import json
from pathlib import Path
m = json.loads(Path("release-manifest.json").read_bytes())
assert m["tag"] == "permansson-app-v0.4.1" and m["scope"] == "successor-native.v2"
assert m["version"] == m["subject"]["version"] == "0.4.1"
assert m["status"] == "QUALIFIED_OWNER_ACTIVATED"
assert m["distributions"]["wheel"]["name"] == "permansson_application_successor_recovery-0.4.1-py3-none-any.whl"
assert m["coverage"]["installed_routes"] == 4
assert m["coverage"]["research_operations"] == 44
print(m["source"]["commit"], m["activation"]["run_id"])
PY
python -m pip install ./permansson_application_successor_recovery-0.4.1-py3-none-any.whl
python -m pip check
python -I -c 'import permansson_app as app; assert app.__version__ == "0.4.1"'
permansson-app about
```

If you saved results with an earlier version, [recheck them](../README.md#recheck-a-saved-result)
using their original inputs.

## Change one assumption

With the environment active, run this in a fresh directory. The receipt
contains the calculation. The line printed by the worker describes the run.

```bash
work=$(mktemp -d "$HOME/permansson-research.XXXXXXXX")
cd "$work"
permansson-app about
permansson-native --research-example regime_boolean > original.json
permansson-native original.json original.receipt
permansson-native original.json replay.receipt --verify original.receipt
cmp original.receipt replay.receipt
python - <<'PY'
import json
from pathlib import Path
r = json.loads(Path("original.receipt").read_bytes())["result"]
print(r["gates"]["sharp_true_masses"], r["gates"]["exact_gr"])
print(r["protocols"][0]["grounded_confirmatory_uniform_relative_pr"])
request = json.loads(Path("original.json").read_bytes())
request["subject"]["target_true_mass"] = "1/3"
Path("changed.json").write_text(json.dumps(request) + "\n")
PY
permansson-native changed.json changed.receipt
python - <<'PY'
import json
from pathlib import Path
r = json.loads(Path("changed.receipt").read_bytes())["result"]
print(r["gates"]["sharp_true_masses"], r["gates"]["exact_gr"])
print(r["gates"]["wrong_target_classes"])
PY
```

The first run prints `['1/2'] True` and `True`. Alternation makes permanent
high impossible, and the intervention makes it certain from both starts.
The strategic effect is one. The second run prints `['1/2'] False` and
`[[0, 1]]`. The closed class still spends half its time high. It fails the
new target of one third. This is a valid negative result. Trying to verify
the changed input against the original receipt will fail.

## Choose a calculation

`permansson-native --research-list` gives the name, family, paper references
and purpose of each operation. The references point into the
[unified paper](https://github.com/HMarcusWH/PermanssonLean/blob/main/paper2/v2.1.0/README.md). Each guide states the
assumptions, the input conventions and what its output establishes.

| Question | Start with | Guide |
| --- | --- | --- |
| Is the pattern generated, confirmatory or strategically dependent? | `regime_boolean` | [Regimes and families](RESEARCH_regimes.md) |
| What survives, where does the process exit and when can it restart? | `quasi_stationary` | [Exit, clocks and renewal](RESEARCH_survival.md) |
| Can a decision use the available observations? | `legal_fibres` or `belief_alpha` | [Information and identification](RESEARCH_observation.md) |
| How much of the effect survives a perturbation? | `history_transport` | [Transport and error bounds](RESEARCH_transport.md) |
| Does the aggregate model pass the certificate itself? | `projected_certificate` | [Two-scale calculation](#check-both-scales) |
| Do incentives preserve the region? | `threshold_engagement` | [Games and mechanisms](RESEARCH_games.md) |
| What changes when the players exchange roles? | `player_swap` | [Two-player histories](RESEARCH_multiagent.md) |
| Which policy can keep the system safe? | `infinite_safety` | [Control, menus and monitors](RESEARCH_control.md) |

Use `permansson-native --research-example NAME > request.json` to export any
of the 44 editable examples. To run and verify every one, use
`permansson-native --research-all results` with a **new** directory name.
Each operation produces a `.request`, a `.receipt` and a `.checked` replay.
The [47 V2 examples](UNIFIED_INTEGRATION_V2.md#list-or-replay-the-packaged-examples)
and [26 numeric profiles](CAPABILITY_SCOPES.md) retain their own commands.
There is mathematical overlap across the interfaces.

## Check both scales

Export `projected_certificate`. Supply two finite CQ-1 requests, `fine` and
`coarse`, plus a zero-based list `projection` in strategic-major joint state
order. Every coarse state needs a preimage. Region, basin, comparison and
property membership must agree across each fibre. Both requests use the same
intervention target, time horizon and persistence tolerance. Each model
supplies its own strategic primitives.

The two receipts report separate persistence tests and minimum absolute
effects. The example merges two states, with zero row error and margin one.
For each of the baseline and treated models, `row_tv` is the maximum total
variation distance between a projected fine transition and its coarse row.
For horizon $h$ the corresponding `prefix_budget` is $1-(1-d)^h$ at row
error $d$. Subtract the baseline budget from fine persistence and both
budgets from the fine margin, clipping at zero. These are lower bounds.
A zero bound can be inconclusive. Read `coarse.certificate_status` under
`result` for the actual finite certificate.

## Interpret and reproduce a result

* Keep the original request bytes, receipt and application version. Replay
  checks both the literal request hash and the result. Even reformatting the
  JSON changes its literal hash.
* Use rational strings such as `"1/3"` where the example uses them. Respect
  the guide's state order, support and size limits. Requests are limited to
  128 KiB and receipts to 1 MiB. Choose fresh output paths. The worker refuses
  existing files and oversized results.
* `checked` means that the operation's checker accepted the calculation.
  A threshold can still fail or remain unresolved. These calculations are
  conditional on the supplied data. General measurable results, unrestricted
  infinite domains, scientific validation and Lean proof execution have
  separate [proof](https://github.com/HMarcusWH/PermanssonLean/blob/main/docs/PROOF_GUIDE.md) and
  [empirical](https://github.com/HMarcusWH/PermanssonLean/blob/main/docs/research/EMPIRICAL_GUIDE.md) requirements.
* To audit the exact inputs used for distribution testing, see the
  [release procedure](RELEASE_ACCEPTANCE.md). The policy pins every research
  example and receipt, including its scope and paper references.
