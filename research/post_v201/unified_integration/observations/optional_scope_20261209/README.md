# Scoped native Lean observations

The four I28/I29 modules and the import-only revision of BeliefBellman compiled
with stock pinned Lean 4.34.0 at the source hashes in compilation.json. The
optional audit then imported the four new modules and checked 38 selected
statements and their transitive axioms. The raw output is retained. The observed
axiom names are only propext, Classical.choice and Quot.sound; printed universe
arguments are retained and their exact normalization is recorded separately.

These runs took place in a changing worktree based on d760aa11. The source-byte
hashes, compiler, commands, logs and before/after observations identify what ran.
They are not a clean-head qualification, complete compiled dependency inventory,
full root build, historical 259-declaration export, hosted run, or independent
scientific acceptance. The initial checker result is preserved: its rejection
of printed universe suffixes was corrected against the unchanged compiler log,
and the record does not claim that this correction reran Lean.

The complete source-bound qualification still requires its detached freeze and
execution at the final selected commit. Reproduce the audit after building the
four imported modules and supplying their exact pinned dependency objects.
