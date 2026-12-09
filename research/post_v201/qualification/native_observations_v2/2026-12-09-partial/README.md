# Partial native compilation observations

This folder retains completed diagnostic observations while the remaining native targets are being built. It is **not an aggregate PASS or release qualification**.

- 30 distinct native modules have a retained exit-zero log matching the recorded log hash and their current source hash. This count covers only captured observations.
- 7 of the11 changed target modules have such observations.
- 2 current literal positive sources have retained successful observations. All four historical error-only negative classifications are revoked.
- Timeouts, the core-shadow SIGKILL and interrupted attempts remain in the records. One older failed log was overwritten before immutable per-attempt logging was introduced; it is explicitly unavailable.

`observations.json` separates current-source successes from earlier attempts and binds each retained raw log by SHA-256. Identical raw logs are stored once by content hash. `records/` retains the input manifests, completed execution profiles, resource/interruption observations and the explicit negative revocations. Current compiler bytes/version are recorded, with the historical binding limitation stated explicitly.

Neither existing cached objects nor missing manifest entries are treated as observed exits. Fresh import-closure replay, complete axiom/type inventory, installed admission and the strict positive/negation-witness/mutant protocol remain separate gates. No source or runtime setting was weakened to obtain these observations.
