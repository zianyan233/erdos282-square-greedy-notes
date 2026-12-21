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

## 2026-12-19 Continuation Update (`updates/2026-12-19/`)

**Still `OPEN_PARTIAL`** (no unconditional `OMA.disproof` or `OMA.solution`). Highlights added under `updates/2026-12-19/`:
- **`main-r1-r3/` (22 Lean modules, 101 public theorem audits)**: Lean formalization of the 2026-12-19 checkpoint & growing-window bounds; unconditional global density-zero cutoff `Q^{9/4}` (`Q^{2.25}`), inert-prime cutoff `ℓ^{2.564}`, positive-proportion survival past `q^{729/173} ≈ q^{4.21387}` on almost all inert primes / staggered products; unconditional iterated prime-recurrence cascade (10-step lookback, weight `≥ 0.23`); conditional (Truncated Vojta) linear codimension for frequent short returns and algebraic dependence of all four final roots.
- **`creative-B/` (55 Lean theorems in `StrictOrbit.lean` & companions)**: Lean-verified conditional disproof from `r_0 = 2^{-87}` (`disproof_of_eventual_gcd`: `g_i^5 ≤ n_i` eventually implies `¬ Erdos282.erdos_282.variants.sq`, checked through `i = 30` with `max g_i = 22` at 8.58M-bit roots) plus `> 10^{128}` positive-step rational certificates.
- **`creative-C/` (47 Lean theorems, 7 modules)**: all-depth Dirichlet-moment & generating-function density-zero bounds for restricted prime-residue costs, and unconditional square-gap bounds.
- **`creative-D/` (140 Lean theorems, 5 modules)**: exact classification that among reduced rationals in `(0, 1)` with squarefree denominator, only `3/10`, `3/65`, `3/442` terminate within 3 subtractions (`Markov.lean`), plus an exact Lean reduction of `variants.sq` to unboundedness of `den(B S + 1/B)` (`Recycling.lean`).


## 2026-12-20 Core Breakthroughs Update (`updates/2026-12-20/`)

**Still `OPEN_PARTIAL`** (`Erdos282.erdos_282.variants.sq` remains open; all new Lean 4 modules verified with `0 sorry`, `0 admit`, `0 native_decide`, `0 custom axioms`, and standard axioms `[propext, Classical.choice, Quot.sound]` against commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`):
- **`core-obstructions/` (`13` Lean modules, `147` theorems)**:
  - **Complete rational 1-output self-map impossibility (`Orbit.lean`, `Height.lean`, `Boundary.lean`)**: excludes every rational self-map telescope `F - F ∘ G = N^{-2}` over `ℚ(t)` on rational greedy orbits (even with arbitrary poles away from `∞`).
  - **Nested variable-index Pell impossibility (`Pell.lean`)**: `SqPell.noNested` excludes incoming tails `1 / (D u_i^2)` with `u_i ∣ u_{i+1}` for every `D > 0`.
  - **General `h`-step polynomial block bounds & cubic exclusions (`Block.lean`, `ThreeFive.lean`, `Cubic.lean`, `Quintic.lean`, `Adjacent.lean`, `Elimination.lean`)**: proves `(D - 1) f ≤ 2 s ≤ (2^h - 1) f` and `D ≤ 2^h`, excluding all single-output blocks, all `a = 1` two-output blocks including `(1,2,3,3)`, `(3,5,3,6)`, and all `(2,3)` output pairs.
  - **Unconditional super-exponential + arbitrary inert-prime stopping bounds (`Departure.lean`, `Inert.lean`)**: across both upstream admissible intervals `[0, π^2/6 - 1)` and `[1, π^2/6)`, proves four mandatory high dyadic roots with `log w ≳ (243/128) √Q log Q` coupled simultaneously with arbitrarily many prescribed inert-prime `p ≡ 3 (mod 4)` debts (`Departure.forcedSuffix`, `SqInert.both`).
- **`synthesis-wave/` (`28` Lean modules, `150+` theorems)**: certified minimum termination lengths pushed to `≥ 53` for `1/2` (186.18M-bit root, `HalfBurn.lean`) and `≥ 41` for `2^{-87}` (219.91M-bit root, `PowerBurn.lean`), restricted all-height exponent `833/2500 < 1/3` (`SlopePacking.lean`), first-cut amplification `> q^{3-δ}` (`FirstCut.lean`), and survival cutoff `24057/5600 ≈ 4.29589` (`BurnRoute.lean`).
- **`dyadic-and-prime-sq/` (`DyadicFiveDebt.lean`, `PrimeSquareTopTier.lean`)**: `2^(5e-1)` `ZMod 8` dyadic 5-copy debt law and `ZMod (p^2)` universal top-tier isolation.


## 2026-12-21 Core Update (`updates/2026-12-21/`)

**Still `OPEN_PARTIAL`** (`212` new audited theorems, `0 sorry`, `0 native_decide`, `0` warnings, standard axioms `[propext, Classical.choice, Quot.sound]`):
- **`cubic-and-multi-rational/` (`25` modules, `142` theorems)**: multi-output (`h ≥ 2`) rational self-map bounds `3^h ≤ 2^h D`, `D < 2^h`, common projective pole accumulation and polynomial reduction for rational poles, and cubic two-output exclusions covering all odd `f` with `a + b - f ≤ 2`, `f ≡ 2 (mod 4)` for maximal blocks, and full elimination of `(a, b) = (3, 5)`.
- **`inert-upstream-and-strict-orbit/` (`70` theorems)**: universal all-input odd-valuation inert-prime (`p ≡ 3 mod 4`) 3-root top-tier collision, `9/4`-power height amplification `2 · p^(9 e₀) < (max s)^4` across both admissible windows (`InertUpstream.lean`), and the parametric/inert `StrictOrbit` sparsity disproof bridge `disproof_of_inert_orbit_at_most_one_mult` (`InertStrictOrbit.lean`).
- **`atg-smith-adelic-probe/` (`13` modules, `204` declarations)**: self-contained Lean 4 all-prime Smith-factor rank-loss inequality (`SimAdelicMatrix.lean`), placed-block convex-hull pricing (`PlacedPricing.lean`), and exact multi-orbit probe cancellation `WholeWord.lean`.
- **`atg-higher-abc-and-witt-bridge/` (`8` modules, `269` declarations)**: explicit-hypothesis Lean 4 disproofs `¬ Erdos282.erdos_282.variants.sq` under 5-root higher-ABC exponent `θ < 130/113` (`Window.lean`) and sparse Pell exponent `θ < 1314/761` (`Sparse.lean`), exact 3-term ABC exponent gap (`Pair.lean`), and unconditional two-layer Witt-jet / Wronskian upstream obstructions (`Witt.lean`, `Spectral.lean`, `Wronskian.lean`).
