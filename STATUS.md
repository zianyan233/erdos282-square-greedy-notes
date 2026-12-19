# Status: OPEN_PARTIAL

**Erdős Problem #282 — Squares Variant (`Erdos282.erdos_282.variants.sq`) remains OPEN.**
This repository contains partial structural results, fixed-height obstructions, counting bounds, Lean 4 formalizations, and conditional deductions. No `OMA.disproof` or `OMA.solution` is claimed.

**Research paused (2026-12-19).** See the [pause checkpoint](docs/PAUSE_CHECKPOINT_2026-12-19.md) for the new paper result and finite exact replay. The original problem remains open. Existing Lean verification does not certify the new paper result.

## Scope by Verification Tier

1. **Lean 4 kernel-verified (0 `sorry`, 0 `native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only, against `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`)**:
   - `lean/LocalObstructions.lean` (51 theorems): `OMA.terminating_approximants` (proving finite prefixes, modular congruences, and odd prime-exponent signatures alone cannot certify non-termination), `OMA.fast_departure`, `OMA.two_square_departure`, `OMA.greedy_terminal_overlap`, and `OMA.terminal_overlap_equality`.
   - `lean/GreedyTransfer.lean`, `lean/PadeHeight.lean`, `lean/PairMod.lean` (51 theorems): exact greedy transfer equations, five-root Padé height obstruction `OMA.PadeHeight.five_root_height`, and pairwise modular constraints.
   - `lean/PrimeSlice.lean` (47 theorems): prime-slice numerator recovery on `I = [1/20, 1/12]` with the `O(ℓ^{25/27})` bound up to root `ℓ^{7/3}` against the upstream recursion.
   - `lean/OffsetDescent.lean`, `lean/TerminalLCM.lean`, `lean/TerminalPell.lean` (46 theorems): arithmetic, Pell-family, and offset-descent lemmas.
2. **Exact Python computational checks**:
   - Exact GMP/integer orbits (confirming `1/2` stays positive through index 39 with a 4,843,055-bit root, and through 41 subtractions with a 7,264,582-bit root), symbolic exclusion of the degree-`(2, 4, 3)` rational telescoping block, and finite scans (`verification/`, `docs/r2/`, `docs/r3/`).
3. **Paper proofs & external-theorem conditional deductions (not Lean-formalized)**:
   - Unconditional paper proofs: prime-slice density cutoff `159/65 ≈ 2.44615`, global density-zero cutoff `(37 - √10)/18 ≈ 1.87987`, sparse prime-slice exponent `243/64`, and moving-error theorem M.
   - **Conditional on external `openai/math` preprints** (Truncated Vojta / Sharp Higher ABC, whose proofs were not rebuilt here): logarithmic-differential Plücker height bound (`docs/r2/polynomial/gauss.md`, audited in `docs/r3/audit/gauss_audit.md`), unbounded codimension of sufficiently late terminal varieties via degree descent (`docs/r3/height/degree.md`), and singular-family growth `log N / (√q log q) → ∞` (`docs/THEORY_REPORT_R3.md`).
