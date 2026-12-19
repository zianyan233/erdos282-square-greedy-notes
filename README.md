# Erdős Problem #282 (Greedy Squares): Fixed-Height Obstructions, Prime-Slice Counting & Conditional Vojta Notes

> **Status: `OPEN_PARTIAL`.** [Erdős Problem #282 — squares variant](https://www.erdosproblems.com/282) (`Erdos282.erdos_282.variants.sq`) is **not solved** here. This repository records partial theorems, Lean 4 formalizations (195 kernel-checked theorems across 8 files), Python verification scripts, and conditional geometric notes.

**Research paused (2026-12-19).** See the [pause checkpoint](docs/PAUSE_CHECKPOINT_2026-12-19.md) for the new paper result and finite exact replay. The original problem remains open. Existing Lean verification does not certify the new paper result.

## Summary of Results

- **Local-to-global barrier (Lean 4 verified, `lean/LocalObstructions.lean`)**:
  - `OMA.terminating_approximants`: any admissible rational positive through step `N` can be approximated arbitrarily closely from below by a **terminating** rational matching all `N` greedy choices, all reduced numerators/denominators modulo any modulus `M`, and all odd prime-exponent signatures (at the cost of multiplying the denominator by a large square `B²`).
  - Also verified: `OMA.fast_departure` (`1/(4^L - 1)`), `OMA.two_square_departure` (`1/(20m²)`), and the sharp two-step terminal overlap inequality `OMA.greedy_terminal_overlap` with Pell equality cases.
- **Fixed-height obstructions & counting**:
  - **Explicit Padé height obstruction** (`lean/PadeHeight.lean`): five-root recurrence forces incoming denominator `≥ x^{11/2} / 1600`.
  - **Prime-slice numerator recovery** (`lean/PrimeSlice.lean`, 47 theorems): on inert primes `ℓ ≡ 3 (mod 4)`, `O(ℓ^{25/27})` numerators in `[1/20, 1/12]` terminate by root `ℓ^{7/3}` (paper extension to every cutoff `< 159/65 ≈ 2.44615`, global cutoff `(37 - √10)/18 ≈ 1.87987`, sparse exponent `243/64`).
  - **Complete exclusion** of the degree-`(2, 4, 3)` two-output rational telescoping block (`docs/r2/polynomial/findings.md`).
- **Conditional geometric restrictions (assuming external Truncated Vojta / Sharp Higher ABC from `openai/math`, not rebuilt here)**:
  - Logarithmic-differential Plücker bound (`docs/r2/polynomial/gauss.md`, audited in `docs/r3/audit/gauss_audit.md`) plus degree-descent (`docs/r3/height/degree.md`) force unbounded codimension of sufficiently late terminal varieties; remaining bottleneck is bounding reachability of distinct starting fractions (`docs/THEORY_REPORT_R3.md`).

## Repository Layout

- `STATUS.md` — exact verification tier breakdown (Lean vs Python vs unconditional paper vs external-theorem conditional).
- `docs/` — round-by-round research reports (`THEORY_REPORT.md`, `THEORY_REPORT_R2.md`, `THEORY_REPORT_R3.md`, `LOCAL_OBSTRUCTION_STATUS.md`, plus `r2/` and `r3/` notes and audits).
- `lean/` — 8 Lean 4 files compiled against [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (0 `sorry`, 0 `native_decide`, standard axioms only).
- `verification/` — Python scripts (`experiments/`, `global/`, `inverse/`) and recorded verification logs (`verify_*.log`).

## Reproduce Lean Checks

With a checkout of `google-deepmind/formal-conjectures` at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` in `$FORMAL_CONJECTURES_DIR`:

```bash
cd "$FORMAL_CONJECTURES_DIR"
lake env lean /path/to/this/repo/lean/LocalObstructions.lean
lake env lean /path/to/this/repo/lean/PrimeSlice.lean
```

---

Yuanhongde Wang · [ORCID](https://orcid.org/0009-0002-0915-1481) · MIT License.
AI-assisted research notes and formalization. No claim of solving Erdős Problem #282 or priority is made.

## 2026-12-19 Update

Additional verified partial results (343+ new Lean 4 standard-axiom theorems across `updates/2026-12-19/`) are archived under [`updates/2026-12-19/`](updates/2026-12-19/) — including global cutoff `Q^{2.25}`, survival past `q^{4.21}`, iterated prime-recurrence cascade, Lean-verified conditional disproofs (`StrictOrbit.lean`, `Recycling.lean`), and the exact 3-step squarefree classification `{3/10, 3/65, 3/442}` (`Markov.lean`). Erdős #282 (squares) remains open.
