# Installed artifact observation — e1c728db

This record is a completed **partial artifact observation with failed suites** at commit `e1c728db92fc7b2b85045e3c11516978bf111820`, tree `20c4c136259c9197f2e84eb661e5faff4259ecc1`. The clean source identity was unchanged after execution. These are local, self-produced observations. Receiving Lean, the historical generalized full gate, full unified qualification, hosted execution authentication, and release authorization were not executed here. All authority fields remain false.

## Observed results

| Scope | Methods run | PASS | SKIPPED | FAIL | ERROR | Literal fixtures |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Source application suite | 986 | 984 | 0 | 2 | 0 | — |
| Direct wheel, CPython 3.12.16 | 985 | 968 | 15 | 2 | 0 | 47/47 PASS |
| Direct wheel, CPython 3.13.18 | 985 | 968 | 15 | 2 | 0 | 47/47 PASS |
| Normalized-sdist wheel, CPython 3.12.16 | 985 | 880 | 15 | 26 | 64 | 47/47 PASS |
| Normalized-sdist wheel, CPython 3.13.18 | 985 | 968 | 15 | 2 | 0 | 47/47 PASS |

The installed suites discovered 986 methods. The existing overlay-specific version test was excluded and the unchanged 15-method source-only policy supplied the permitted skips. The table counts one recorded final status per method. The disk-affected suite's raw unittest report records 25 failure events and 79 error events: subtests can generate multiple events for one method. Both representations and the exact nonpass method IDs are retained, without converting any outcome into a pass.

The two consistent failures are the existing empty/shallow root portability controls. The initial installed-harness repair changed `test_docs_registry.REPO`, which those controls correctly rejected. The separate corrected-harness record preserves the original and revised test bytes. It retains the original layout root and uses `BRIDGE_REPO` only for the bridge source audit. All four source portability controls and five targeted installed controls on each runtime passed with that correction. This targeted replay is not a full corrected-suite qualification and did not overwrite the exact-head failures.

The normalized-sdist CPython 3.12 suite also encountered actual `OSError [Errno 28] No space left on device` while writing temporary files. Its raw log and every recorded method result are retained. The final CPython 3.13 route completed without that extra failure pattern. A fresh coherent source-head run on a filesystem with adequate headroom is still required for a passing full observation.

Two clean candidate builds produced identical distribution bytes. Two normalized-sdist rebuilds produced the same wheel, with its complete payload equal to the direct wheel. Direct/rebuilt wheel SHA-256: `183f6c76ba09cfef19e950d8082a1592a75369401e1fd1bd6008c489516c743b`; normalized sdist SHA-256: `3dafa6c3bb1a708cf5e6a308d7ea4f97f844abdbfb13861827d706e6b6f37035`. All four routes reproduced identical literal receipt/request hash results for the 47 registered examples across 20 profiles. This fixture agreement does not erase the failed application suites or establish receiving-kernel acceptance.

The immutable historical PR155 application checks passed separately on actual CPython 3.12.16 and 3.13.18, each with 851 methods: 833 PASS and 18 historical-policy skips. The earlier CPython 3.13.5 attempt failed before tests because that interpreter lacked `ensurepip`. Historical evidence is retained in the sibling `installed_25e73d1b` directory and selected here by an exact pinned reference; the historical full generalized gate remains unexecuted.

## Retained evidence

`summary.json` gives exact artifact identities and results; `invocation.json` records the actual command and observed diagnostic exit code. The observer exits successfully after recording failing phases, so its exit code is not an all-checks-pass claim. The five failed source/installed suite phases remain explicit in the raw observation.

Gzip files preserve the original bytes with hashes for both the compressed file and uncompressed content in `evidence_index.json`. Each route also has a deterministic archive containing its actual literal requests, receipts, verifier output, producer/verifier logs and emitted Lean text where applicable. Emitted Lean source in those archives was not compiled by this observation. Checker sources and the corrected-harness replay are retained separately. No independent review, active registry change, provider admission, production qualification or release authorization is conferred.
