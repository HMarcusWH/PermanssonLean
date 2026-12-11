# Partial installed-artifact observations for source 25e73d1b

This folder retains local, self-produced observations for candidate commit `25e73d1b71648808f9dc56c5ff8d23b7c69fdfe9` and historical PR155 commit `5d15113348be61000e2bf764a3eaf1fd88c10099`. It is not a full qualification or release decision. `summary.json` states the exact observed scope; `evidence_index.json` binds the retained files. Compressed reports preserve their original JSON bytes, with both compressed and uncompressed SHA-256 identities in the index.

## Historical application checks

The unchanged historical application build ran twice with matching artifact identities. Its unchanged installed checker passed on CPython 3.12.16: 851 methods ran, with 833 passes and 18 skips permitted by that historical checker, and its installed walkthrough passed. On CPython 3.13.5 the historical checker failed before testing because the interpreter has no `ensurepip`. The raw failure and direct environment diagnostic are preserved.

A separate additive observation using a genuine pre-existing CPython 3.13.18 runtime then passed the same unchanged historical checker: 851 methods, 833 passes, 18 policy-permitted skips, all ten installed checks and the walkthrough passed. The supplemental report pins the executable, standard-library `venv`/`ensurepip` files, bundled pip wheel, original build inputs and checker before and after execution. No historical code or gate was edited to replace the earlier failure. The generalized historical Lean gate remains unexecuted.

## First candidate snapshot

The candidate source suite ran all 986 methods successfully. Two clean candidate builds and two normalized-sdist rebuilds produced the same wheel bytes. The first payload check rejected harmless canonical ordering of `Requires-Python`. Its exact failure is retained; the corrected checker compares parsed constraint sets and rejects removed, widened or invalid bounds. The original and corrected checker file identities are recorded separately.

Both direct-wheel routes completed on actual CPython 3.12.16 and 3.13.5. Each ran 985 installed methods: 966 passed, 18 skipped, and one errored because a source-audit test looked for the repository under its temporary mirror. All 47 literal fixtures passed in each route. Three of the skips were unintended under the candidate's stricter 15-method source-only policy. A separately labeled corrected-harness replay ran all four affected checks successfully on both installed interpreters, retaining wheel import isolation and exact revised test hashes. It does not overwrite the original suite outcomes.

The original controller lost its tool session. Later normalized-sdist 3.12 suite output and seven fixture results were observed, but no terminal controller receipt was observed. The captured report retains the in-flight `composed_interval_numeric` phase without claiming timeout enforcement, completion, or four-route agreement. A mistakenly started duplicate attempt used entirely separate directories and was canceled with tool exit code 130; none of its results supports a pass claim. Subsequent clean-head work is recorded in its own observation folder.

## Authority boundaries

The observer report remains `PARTIAL_ARTIFACT_OBSERVATION`. Receiving Lean, the historical generalized full gate, full unified qualification, hosted authentication, and release are `NOT_EXECUTED`. Source/build/install/test observations do not grant independent mathematical acceptance or provider/platform support. Report paths are historical execution locations. Reproducer scripts and raw logs identify actual commands; they are not instructions to activate a release.
