# 2026-12-20 Verified Lean 4 Core Breakthroughs — Erdős Problem #282 (Squares Variant)

All Lean 4 proofs in this directory compile against [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (`FormalConjectures/ErdosProblems/282.lean`) with **0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom `axiom`**, and standard axioms `[propext, Classical.choice, Quot.sound]` only. `Erdos282.erdos_282.variants.sq` remains open.

## Directory Index

1. **[`core-obstructions/`](core-obstructions/) (`13` Lean modules, `147` verified theorems — [`STATUS.md`](core-obstructions/STATUS.md))**
   - **Complete One-Output Rational Self-Map Impossibility (`proofs/Orbit.lean`, `Height.lean`, `Boundary.lean`)**: Proves in Lean 4 that no rational self-map telescope `F - F ∘ G = N^{-2}` over `ℚ(t)` (even with arbitrary poles away from `∞`) can produce an infinite rational greedy orbit, and any injective rational orbit emitting an integral rational output with a pole at `∞` forces polynomial transition and outputs (`polynomialTransition`, `polynomialOutput`).
   - **Variable-Index Nested Pell Impossibility (`proofs/Pell.lean`)**: `SqPell.noNested` — proves in Lean 4 that no infinite greedy reciprocal-square sequence can have incoming tails `1 / (D · u_i^2)` with nested denominators `u_i ∣ u_{i+1}` for any `D > 0`.
   - **General `h`-Step Polynomial Block Degree Bounds & Cubic Exclusions (`proofs/Block.lean`, `ThreeFive.lean`, `Cubic.lean`, `Quintic.lean`, `Adjacent.lean`, `Elimination.lean`, `Gap.lean`)**: Proves `(D - 1) f ≤ 2 s ≤ (2^h - 1) f` and `D ≤ 2^h` for arbitrary `h`-step polynomial telescopes (`Block.degrees`), excludes all single-output polynomial telescopes (`noSingle`), all `a = 1` two-output cases including `(1,2,3,3)` (`noLinear`), `(3,5,3,6)` (`ThreeFive.noThreeFive`), and the entire output degree pair `(2,3)`.
   - **Unconditional Super-Exponential & Arbitrary Inert-Prime Stopping Bounds (`proofs/Departure.lean`, `Inert.lean`)**: Directly on `Erdos282.greedyUnitFractionRem {d | IsSquare d}` across both upstream intervals `[0, π^2/6 - 1)` and `[1, π^2/6)`, proves that termination on explicit families `x = 1/16 + m^2 / ((2^b m)^2 - 1)` (and shifted `[1, π^2/6)` counterparts) forces `≥ b + 9` steps, four distinct roots divisible by `2^(2b-1)` with `log w ≳ (243/128) √Q log Q`, and simultaneous non-cancellation across arbitrarily many prescribed inert primes `p ≡ 3 (mod 4)` (`Departure.forcedSuffix`, `SqInert.both`).

2. **[`synthesis-wave/`](synthesis-wave/) (`28` Lean modules, `150+` verified theorems — [`STATUS_BURN.md`](synthesis-wave/STATUS_BURN.md))**
   - Certified minimum termination length pushed to **`≥ 53` for `1/2`** (`HalfBurn.lean`, 49 exact steps to a 186,183,277-bit root + 4-square `7 mod 8` tail) and **`≥ 41` for `2^{-87}`** (`PowerBurn.lean`, 39 exact steps to a 219,906,616-bit root + odd dyadic valuation tail).
   - Restricted all-height counting exponent improved to `q^{833 c / 2500 + o(1)}` (`SlopePacking.lean`, `BlockNorm.lean`, `ShareCosts.lean`), almost-all first-cut amplification `> q^{3-δ}` (`FirstCut.lean`), inert-prime survival cutoff `24057/5600 ≈ 4.29589` (`BurnRoute.lean`), and 3-step backward fiber bounds (`Triple.lean`, `Fiber.lean`, `DyadicLevels.lean`, `LatePair.lean`).

3. **[`dyadic-and-prime-sq/`](dyadic-and-prime-sq/) (`8` square-greedy theorems — [`STATUS_GEMINI_OVERNIGHT.md`](dyadic-and-prime-sq/STATUS_GEMINI_OVERNIGHT.md))**
   - `DyadicFiveDebt.lean` (`2^(5e-1)` 2-adic `ZMod 8` 5-copy debt law) and `PrimeSquareTopTier.lean` (`ZMod (p^2)` universal top-tier isolation and `ZMod 9` `2+1` rigidity).

4. **[`creative-B-r2/`](creative-B-r2/) & [`creative-D-r2-four-gate/`](creative-D-r2-four-gate/)**
   - Round 2 inverse-series / strict-orbit analysis and 4-term squarefree classification (`r2/Four.lean`, `r2/Gate.lean`).
