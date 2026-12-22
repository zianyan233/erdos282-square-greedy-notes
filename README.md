# Erdős Problem #282 (Greedy Squares): Fixed-Height Obstructions, Prime-Slice Counting & Conditional Vojta Notes

> **Status: `OPEN_PARTIAL` (Updated 2026-12-22).** [Erdős Problem #282 — squares variant](https://www.erdosproblems.com/282) (`Erdos282.erdos_282.variants.sq`) is **not solved** here. This repository records unconditional algebraic/rational telescoping obstructions, stopping height explosions, prime-slice counting bounds, Lean 4 formalizations, Python verification scripts, and conditional geometric notes.

## Summary of Results

- **Unconditional algebraic telescoping & stopping obstructions (2026-12-20, Lean 4 verified)**:
  - **Rational self-map & nested-Pell impossibility**: proves in Lean 4 that no 1-output rational self-map `F - F ∘ G = N^{-2}` over `ℚ(t)` (even with poles away from `∞`) can generate an infinite rational greedy orbit (`Orbit.lean`, `Height.lean`, `Boundary.lean`), and excludes all variable-index nested Pell sequences `1 / (D u_i^2)` (`u_i ∣ u_{i+1}`) for every `D > 0` (`Pell.noNested`).
  - **General `h`-step polynomial block bounds & cubic exclusions**: proves `(D - 1) f ≤ 2 s ≤ (2^h - 1) f` and `D ≤ 2^h` (`Block.degrees`), excluding all single-output blocks, all `a = 1` two-output blocks including `(1,2,3,3)`, `(3,5,3,6)` (`ThreeFive.noThreeFive`), and all `(2,3)` output pairs.
  - **Super-exponential + arbitrary inert-prime stopping explosion & certified orbit lengths**: proves directly on `Erdos282.greedyUnitFractionRem {d | IsSquare d}` across both upstream windows that stopping on `x = 1/16 + m^2 / ((2^b m)^2 - 1)` (and `[1, π^2/6)` shifts) forces four high dyadic roots with `log w ≳ (243/128) √Q log Q` plus arbitrarily many prescribed inert-prime `p ≡ 3 (mod 4)` debts (`Departure.forcedSuffix`, `SqInert.both`), and certifies minimum lengths `≥ 53` for `1/2` (186.18M-bit root, `HalfBurn.lean`) and `≥ 41` for `2^{-87}` (219.91M-bit root, `PowerBurn.lean`).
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

Yuanhongde Wang · [ORCID](https://orcid.org/0009-0002-0915-1481) · MIT + NO CLAUDE License (`MITNC-1.0`).
AI-assisted research notes and formalization. No claim of solving Erdős Problem #282 or priority is made.

## 2026-12-19 Update

Additional verified partial results (343+ new Lean 4 standard-axiom theorems across `updates/2026-12-19/`) are archived under [`updates/2026-12-19/`](updates/2026-12-19/) — including global cutoff `Q^{2.25}`, survival past `q^{4.21}`, iterated prime-recurrence cascade, Lean-verified conditional disproofs (`StrictOrbit.lean`, `Recycling.lean`), and the exact 3-step squarefree classification `{3/10, 3/65, 3/442}` (`Markov.lean`). Erdős #282 (squares) remains open.

## 2026-12-20 Update

Over **300+ new Lean 4 standard-axiom theorems** (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) are archived under [`updates/2026-12-20/`](updates/2026-12-20/):
- [`core-obstructions/`](updates/2026-12-20/core-obstructions/) (`13` modules, `147` theorems): complete rational 1-output self-map exclusion (`Orbit.lean`, `Height.lean`, `Boundary.lean`), nested variable-index Pell exclusion (`Pell.noNested`), general `h`-step polynomial degree bounds `D ≤ 2^h` and cubic two-output exclusions `(1,2,3,3)`, `(3,5,3,6)`, `(2,3)` (`Block.lean`, `ThreeFive.lean`), and dual-window super-exponential + arbitrary inert-prime stopping bounds (`Departure.lean`, `Inert.lean`).
- [`synthesis-wave/`](updates/2026-12-20/synthesis-wave/) (`28` modules, `150+` theorems): certified minimum lengths `≥ 53` for `1/2` (`HalfBurn.lean`) and `≥ 41` for `2^{-87}` (`PowerBurn.lean`), restricted all-height exponent `833/2500 < 1/3` (`SlopePacking.lean`), first-cut amplification `> q^{3-δ}` (`FirstCut.lean`), and survival cutoff `24057/5600 ≈ 4.29589` (`BurnRoute.lean`).
- [`dyadic-and-prime-sq/`](updates/2026-12-20/dyadic-and-prime-sq/): `2^(5e-1)` `ZMod 8` dyadic 5-debt law (`DyadicFiveDebt.lean`) and `ZMod (p^2)` top-tier isolation (`PrimeSquareTopTier.lean`). Erdős #282 (squares) remains open.

## 2026-12-21 Update

An additional **685 audited Lean 4 declarations/theorems** (`0 sorry`, `0 native_decide`, `0` warnings, standard axioms `[propext, Classical.choice, Quot.sound]`) are archived under [`updates/2026-12-21/`](updates/2026-12-21/):
- [`cubic-and-multi-rational/`](updates/2026-12-21/cubic-and-multi-rational/) (`25` modules, `142` theorems): multi-output (`h ≥ 2`) rational self-map degree bounds `3^h ≤ 2^h D`, `D < 2^h` (`D = 3` at `h = 2`), common projective pole accumulation and polynomial reduction for rational poles, and cubic two-output exclusions covering all odd `f` with `a + b - f ≤ 2`, evenness/`f ≡ 2 (mod 4)` for maximal blocks, and full elimination of `(a, b) = (3, 5)`.
- [`inert-upstream-and-strict-orbit/`](updates/2026-12-21/inert-upstream-and-strict-orbit/) (`70` theorems): universal all-input odd-valuation inert-prime (`p ≡ 3 mod 4`) 3-root top-tier collision, step-`0/1/2` non-termination, sharp `9/4`-power height amplification `2 · p^(9 e₀) < (max s)^4` across both windows (`InertUpstream.lean`), and the inert-prime strict-orbit sparsity disproof bridge `disproof_of_inert_orbit_at_most_one_mult` (`InertStrictOrbit.lean`).
- [`atg-smith-adelic-probe/`](updates/2026-12-21/atg-smith-adelic-probe/) (`13` modules, `204` declarations): self-contained Lean 4 proof of the strengthened all-prime Smith-factor simultaneous loss inequality (`SimAdelicMatrix.lean`), placed-block soft-max pricing (`PlacedPricing.lean`), and the exact multi-orbit probe cancellation `det T = D_* ∏ a_i ∏(a_j - a_i)` (`WholeWord.lean`).
- [`atg-higher-abc-and-witt-bridge/`](updates/2026-12-21/atg-higher-abc-and-witt-bridge/) (`8` modules, `269` declarations): explicit-hypothesis Lean disproofs of `Erdos282.erdos_282.variants.sq` under 5-root window radical exponent `θ < 130/113` (`Window.lean`) and `θ < 1314/761` on the sparse Pell locus (`Sparse.lean`), exact 3-term ABC gap (`Pair.lean`), and unconditional truncated Witt-jet & Wronskian obstructions (`Witt.lean`, `Spectral.lean`, `Wronskian.lean`). Erdős #282 (squares) remains open.

### Round 2 Update (2026-12-21)

An additional **208 audited local Lean 4 declarations** (`135` local theorems/proofs across `20` new Lean files, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) are archived under `updates/2026-12-21/`:
- [`round2-averaged-lcm-sparsity/`](updates/2026-12-21/round2-averaged-lcm-sparsity/) (`8` Lean files, `93` local declarations, `61` local proofs): unconditional family-counting disproof reductions (`Rectangle.lean` `disproof_of_class`, `Sieve.lean`/`Count.lean` `disproof_of_joint`, `Runs.lean`), strictly relaxing pointwise Higher-ABC radical bounds (`prior_implies_class`, `prior_implies_deficit`), plus exact free-`B` projection obstruction (`Projection.lean` `sparse_lcms` & `full_projection`).
- [`round2-height-loss-and-inert-prefix/`](updates/2026-12-21/round2-height-loss-and-inert-prefix/) (`12` Lean files, `115` local declarations, `74` theorems/lemmas): automatic remainder recovery at every phase (`Blocks.lean`), uniform height-loss & gap-switching growth bounds across arbitrary finite lists of 4-step rational templates (`HeightLoss.lean`, `Menu.lean`, `Uniform.lean`, `NoFast.lean`), failed 4-step reciprocal-return family `1/[324(t²-1)]` (`Trial.lean`), unconditional positive remainders through index 3 for `1/p` (`p ≡ 3 mod 4`, `p ≥ 31`) (`Inert.lean`), and all-precision local lift obstruction (`Lift.lean`). Erdős #282 (squares) remains open.


## 2026-12-22 — additional partial results

- [Fixed-denominator prefixes and two real crossings](updates/2026-12-22/square-crossings/): exact grid obstruction, finite crossing results, and four standalone replays.
- [First-threshold norms and lift obstructions](updates/2026-12-22/square-source-norms/): scoped integer and polynomial conditions, paper arguments, and six standalone replays.
- [Squareclass independence, polynomial-probe obstruction, and adelic distance post-mortem](updates/2026-12-22/squareclass-gap-and-probe-obstructions/): paper-level polynomial square-gap independence above `λ* ≈ 1.7549`, simultaneous Laurent-polynomial probe obstruction at exponent `3/2`, and profinite residue-distance post-mortem.

These studies do not prove eventual termination or nontermination. No new Lean verification is claimed.
