# Erdős Problem #282 (Square Variant) — Direct All-Input Inert/Multi-Prime Upstream Theorems & Non-Rational Disproof Audit

**Status**: `Erdos282.erdos_282.variants.sq` remains **OPEN**. No infinite rational counterexample was found across our non-rational-map and generalized Sylvester unit-fraction searches, and no unconditional disproof is claimed. All **70** Lean 4 theorems and lemmas across [proofs/InertUpstream.lean](proofs/InertUpstream.lean) (**42** theorems/lemmas) and [proofs/InertStrictOrbit.lean](proofs/InertStrictOrbit.lean) (**28** theorems/lemmas) compile cleanly against pinned upstream `FormalConjectures.ErdosProblems.«282»` (`9097e2f90e66d2f6244209cb1c07f7120d17ec53`) with `-DwarningAsError=true`, **0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom `axiom`**, and axioms strictly within `{propext, Classical.choice, Quot.sound}`.

---

## 1. Flagship Unconditional All-Input Theorems on `Erdos282.greedyUnitFractionRem {d | IsSquare d}`

Unlike trajectory-specific seed families, every stopping theorem in [proofs/InertUpstream.lean](proofs/InertUpstream.lean) applies directly to `Erdos282.greedyUnitFractionRem {d | IsSquare d} x` under arithmetic hypotheses on the **input rational `x : ℚ` alone** (zero trajectory assumptions):

### 1.1 Universal Trace & Greedy-Spacing Extraction
- **`SqInertUpstream.upstream_sq_rem_nonneg`** & **`SqInertUpstream.extract_upstream_trace`**: For **every** `x > 0` (no upper bound on `x`), all remainders `greedyUnitFractionRem {d | IsSquare d} x t` are nonnegative, and any hit `greedyUnitFractionRem {d | IsSquare d} x t = 0` yields a unique finite nonempty set `s : Finset ℕ` of positive chosen roots with `s.card ≤ t + 1`, `x = ∑ n ∈ s, 1 / (n : ℚ) ^ 2`, exact first-root identity `sInf {d | IsSquare d ∧ 1 / x ≤ d} = (s.min' hs) ^ 2`, and strict positivity at all earlier steps `r + 1 < s.card`.
- **`SqInertUpstream.extract_spaced_upstream_trace`** & **`SqInertUpstream.extract_tight_spaced_upstream_trace`**:
  - On `0 < x < 1 / 9`: every chosen root satisfies `4 ≤ n` and pairwise `i ^ 3 < 4 * j ^ 2`.
  - On `0 < x < 1 / 16` (covering `0 < x < 1 / 25`): every chosen root satisfies `5 ≤ n` and the sharpened pairwise inequality `i ^ 3 < 3 * j ^ 2`.

### 1.2 Odd-Valuation Inert-Prime 3-Collision & Early Non-Termination (All `x > 0`)
For **every** `x > 0` and any prime `p ≡ 3 (mod 4)` with `Odd (x.den.factorization p)` (`e₀ := (x.den.factorization p + 1) / 2 ≥ 1`):
- **`SqInertUpstream.upstream_odd_inert_pos_zero_one`**: Without assuming termination,
  $$0 < \operatorname{greedyUnitFractionRem} \{d \mid \operatorname{IsSquare} d\}\, x\, 0 \quad\text{and}\quad 0 < \operatorname{greedyUnitFractionRem} \{d \mid \operatorname{IsSquare} d\}\, x\, 1,$$
  so `rem 0 ≠ 0`, `rem 1 ≠ 0`, and any stopping index satisfies `2 ≤ t`.
- **`SqInertUpstream.upstream_odd_inert_pos_two`**: Whenever `1 / (p ^ e₀ - 1) ^ 2 < x` (which holds for `1 / p`, all `x > 1 / (p - 1) ^ 2`, and the entire upper window `[1, π²/6)`), `0 < greedyUnitFractionRem {d | IsSquare d} x 2` (`rem 2 ≠ 0`) and `3 ≤ t` (at least **4** roots; razor-sharp since `7 / 48 = 1/3² + 1/6² + 1/12² < 1/(3-1)²` stops at `t = 2`).
- **`SqInertUpstream.upstream_odd_inert_three_top_roots`** & **`SqInertUpstream.odd_inert_valuation_law`**: In any terminating run `greedyUnitFractionRem {d | IsSquare d} x t = 0`, there exist **three** strictly increasing chosen roots `n₁ < n₂ < n₃` in `s` attaining the exact maximum `p`-adic valuation `e = (s.lcm id).factorization p ≥ e₀ ≥ 1`, forcing:
  1. `p ^ (3 * e) ∣ ∏ n ∈ s, n` and `3 * p ^ e ≤ s.max' hs` (valid for all `x > 0`),
  2. Double-erase LCM persistence `∀ u v : ℕ, p ^ e ∣ ((s.erase u).erase v).lcm id`,
  3. Top-tier `p²`-cancellation `e₀ < e → p ^ 2 ∣ ∑ n ∈ top, (L / n) ^ 2`,
  4. **`SqInertUpstream.escalated_three_mod_nine_rigidity`**: Whenever `p = 3` escalates (`e₀ < e`) with minimal top-tier size `3` (as on `x = 1 / 6 = 1/3² + 1/5² + 1/9² + 1/18² + 1/90²`), the three unit squares `((L / nᵢ) : ZMod 9) ^ 2 ∈ {1, 4, 7}` can neither be all equal nor pairwise distinct (forcing an exact `2 + 1` residue split modulo `9`).

### 1.3 Exponent-`9/4` Height Amplification & Multi-Prime / Dyadic-`7 mod 8` Coupling
- **`SqInertUpstream.spaced_prod_le_256_pow4`**: Any nonempty finite set `s` of integers `≥ 4` satisfying `i ^ 3 < 4 * j ^ 2` satisfies the step-count-independent product bound `∏ n ∈ s, n ≤ 256 * (s.max' hs) ^ 4`.
- **`SqInertUpstream.upstream_inert_height_bounds`** (`0 < x < 1 / 9`) & **`SqInertUpstream.upstream_inert_tight_height_bounds`** (`0 < x < 1 / 16`, covering `0 < x < 1 / 25`):
  - Single-prime `9/4`-power height amplification:
    $$p^{9 e_0} < 1024 \cdot (\max s)^4 \quad (0 < x < 1/9), \qquad p^{9 e_0} < 243 \cdot (\max s)^4 \quad (0 < x < 1/16).$$
  - **Sub-threshold `2`-factor / `16`-factor sharpening**: Whenever `x < 1 / (p ^ e₀) ^ 2` (which holds automatically on *all* `0 < x < 1 / 9` when `p = 3, e₀ = 1`!), the minimum root exceeds `p ^ e₀`, forcing the smallest top-tier multiple to be `≥ 2 * p ^ e₀` (`2^9 = 512`) and yielding:
    $$p^{9 e_0} < 2 \cdot (\max s)^4 \quad (0 < x < 1/9), \qquad 2 \cdot p^{9 e_0} < (\max s)^4 \quad (0 < x < 1/16),$$
    both strictly stronger than `p ^ (9 * e₀) < 16 * (max s) ^ 4`.
  - Simultaneous multi-inert radical bound across `inertBaseDebt b = ∏_{p ≡ 3 (4), Odd v_p(b)} p ^ ((v_p(b) + 1)/2)`:
    $$(\operatorname{inertBaseDebt}(x.\text{den}))^9 < (128 \cdot \max s)^{16}.$$
- **`SqInertUpstream.upstream_upper_window_inert_bounds`**: Transfers the `9/4`-power single-inert and `(128 · max s)^16` multi-inert bounds to `x ∈ (1, 10 / 9) ⊂ [1, π²/6)` by peeling root `1` at step `0` and proving `SqAvail {1} ≡ SqAvail ∅` on remainders `< 1 / 9`.
- **`SqInertUpstream.upstream_multi_inert_divisibility`**: Proves `fullOddValProductDebt x.den ∣ ∏ n ∈ s, n` for all `x > 0`, charging multiplicity `3` at every odd-valuation inert prime `p ≡ 3 (mod 4)` and multiplicity `2` at `p = 2` and every odd-valuation split prime `p ≡ 1 (mod 4)`.
- **`SqInertUpstream.dyadic_seven_mod_eight_law`**, **`upstream_dyadic_seven_pos_two`**, **`upstream_odd_seven_pos_three`**, & **`upstream_dyadic_inert_coupled_bounds`**:
  For rationals with `x.den.factorization 2 = 2 * e₂₀` and `(x.num.natAbs : ZMod 8) * (ordCompl[2] x.den) = 7`:
  1. Unconditional `0 < rem 2` (`3 ≤ t`, at least 4 roots) for **all** `x > 0` (even when `e₂₀ = 0`, e.g., `1 / 7 ^ 99`), and `0 < rem 3` (`4 ≤ t`, at least 5 roots) whenever `e₂₀ = 0` and the initial greedy root is odd (e.g., `1 / 7`, `1 / 23`, `1 / 47`).
  2. For `1 ≤ e₂₀` and `0 < x < 1 / 9`:
     - Joint product divisibility `2 ^ (4 * e₂₀ - 1) * (inertBaseDebt x.den) ^ 3 ∣ ∏ n ∈ s, n`,
     - Joint double-erase LCM persistence `2 ^ (e₂₀ - 1) * inertBaseDebt x.den ∣ ((s.erase u).erase v).lcm id`,
     - Exponent-`27/8` dyadic 4-collision height bound `(2 ^ (e₂₀ - 1)) ^ 27 < 4 ^ 19 * (max s) ^ 8`,
     - Joint dyadic + multi-inert height bound `(2 ^ (e₂₀ - 1) * inertBaseDebt x.den) ^ 9 < (128 * max s) ^ 16`.

---

## 2. Parametric Multi-Seed `StrictOrbit` & Inert-Orbit Mod-`p` Sparsity Bridge

In [proofs/InertStrictOrbit.lean](proofs/InertStrictOrbit.lean), we generalize `StrictOrbit` from the single seed `2⁻⁸⁷` to **arbitrary** positive integer pairs `(A₀, M₀)` with `6 ≤ orbN A₀ M₀ 0` and couple it directly with `odd_inert_valuation_law`:

- **`SqInertStrictOrbit.upstream_orbit_rem_eq`**: Self-contained transfer proving `greedyUnitFractionRem {d | IsSquare d} (A₀ / M₀²) t = orbR A₀ M₀ (t + 1) > 0` whenever boundary hits `orbR j = 1 / (orbN j - 1)²` are avoided for `j ≤ t`.
- **`SqInertStrictOrbit.disproof_of_parametric_hit_avoidance`** & **`disproof_of_parametric_overlap`**: Using shift invariance `orbState (orbA k) (orbM k) j = orbState A₀ M₀ (k + j)`, if **any** seed `(A₀, M₀)` with `6 ≤ orbN A₀ M₀ 0` eventually avoids boundary hits (in particular if `∀ᶠ i in atTop, orbHist A₀ M₀ i * orbG A₀ M₀ i < orbN A₀ M₀ i`), then `¬ Erdos282.erdos_282.variants.sq`.
- **`SqInertStrictOrbit.inert_hit_requires_two_prefix_multiples`**, **`inert_orbit_pos_of_at_most_one_mult`**, & **`disproof_of_inert_orbit_at_most_one_mult`**:
  For any prime `p ≡ 3 (mod 4)` with `p ≥ 31`, the seed `1 / p = p / p²` satisfies `6 ≤ orbN p p 0`, strict cut at `0`, and `(1 / p : ℝ) ∈ [0, π²/6 - 1)`. Because `6 ≤ orbN p p 0` forces `orbN p p i + 2 ≤ orbN p p (i + 1)`, any boundary hit at `i + 1` forms a genuine distinct reciprocal-square sum for `1 / p`, so `odd_inert_valuation_law` forces at least **2** prefix roots `j ≤ i` to satisfy `p ∣ orbN p p j`. Thus:
  - Having at most **1** multiple of `p` among `orbN p p 0, ..., orbN p p (T - 1)` unconditionally certifies `0 < greedyUnitFractionRem {d | IsSquare d} (1 / p) t` for all `t ≤ T`;
  - If **any** prime `p ≡ 3 (mod 4)` (`p ≥ 31`) has at most one multiple of `p` along its entire strict orbit `orbN p p`, then `¬ Erdos282.erdos_282.variants.sq`.

---

## 3. Experimental Findings on Non-Rational-Map Constructions & Multi-Seed Orbits

Both bounded FLINT scripts ([experiments/explore_lane5.py](experiments/explore_lane5.py) and [experiments/nonrational_and_inert_audit.py](experiments/nonrational_and_inert_audit.py), capped `< 450,000` bits in FLINT, runtime `< 4s`) execute cleanly inside `./verify.sh`:

1. **Generalized Non-Square-Ratio Sylvester Unit-Fraction Chains (`1 / B_k - 1 / n_k² = 1 / B_{k+1}`)**:
   - Removing `SqPell`'s square-ratio restriction `B_{k+1} = B_k c_k²` corresponds to allowing non-square gaps `d_k = n_k² - B_k` (`1 ≤ d_k ≤ 2 n_k - 2`) with `d_k ∣ n_k⁴`.
   - Across all `n₀ < 12,000`, there are `323,004` 1-step non-square unit transitions, `961` 2-step non-square continuations (including infinite Pell-linked families such as `n₀ = 2x, d₀ = 8` for `x² - 2y² = 1`, which drop into square-ratio `d₂ = (2y)²` at step 2 and terminate by `SqPell` halving), **only `2`** 3-step non-square continuations (`(n₀, d₀) = (420, 375)` and `(840, 750)`), and **`0`** 4-step non-square continuations. Every tested unit-fraction chain exits unit numerators in at most 12 steps.
2. **Variable-Block-Length Pell Splicing (Odd & Even `z`)**:
   - For odd `z ∈ [3, 39]`, `rest(z) = 1 / (z⁴(z² - 1)) - 1 / (z³ - (z-1)/2)²` hits unit numerator only at `z = 3`, where `1 / 8` terminates in 6 total steps (`[3, 9, 26, 126, 1036, 121212]`).
   - For even `z = 2u`, we found the exact algebraic halving identity
     $$\frac{1}{(2u)^4((2u)^2 - 1)} - \frac{1}{(8u^3 - u)^2} = \frac{1}{16 u^4 (4u^2 - 1)(8u^2 - 1)^2},$$
     which enters `SqPell` with gap root `A = u` and undergoes `v₂(u) + 1` consecutive square-ratio halvings before reaching odd `A > 1` and exiting unit numerators without recharging into a fresh `2^h ≤ w` Pell block.
3. **Inert-Prime `StrictOrbit` Mod-`p` Sparsity Audit (up to `441,661` bits)**:
   - For `p ∈ {31, 43, 47, 67, 71}`, `p` divides **zero** roots `orbN p p i` across `T = 26..27` steps; for `p ∈ {59, 79, 83}`, `p` divides **at most one** root (`i = 10, 24, 15` respectively), and `0` overlap-divisibility events `orbN i ∣ orbHist i * orbG i` occur across all 8 primes. By `inert_orbit_pos_of_at_most_one_mult`, this certifies `0 < greedyUnitFractionRem {d | IsSquare d} (1 / p) t` through `T = 26..27` steps purely from the single-prime residue sequence `orbN p p i mod p`.
4. **Empirical Stress-Test of All `SqInertUpstream` Laws**:
   - Among `367` reduced rationals `a / b ∈ (0, π²/6 - 1)` with `b < 60` and odd inert valuation, `11` terminate within `200,000` bits (all exhibiting `≥ 3` top-tier multiples, and `1/6, 5/12, 11/48, 23/48` exhibiting the exact `ZMod 9` `[1, 7, 1]` `2 + 1` residue split) while `356` escape past `200,000` bits.
   - Verified the simultaneous dyadic `7 mod 8` (`v₂ = 4, a · ordCompl₂(b) ≡ 7 mod 8`) + multi-inert (`v₃ = 1, v₇ = 1`) 4-root greedy trace `[10, 84, 1428, 1903524]` (`b = 4,313,575,736,400`), confirming `2 · 3⁹ < M⁴`, `2 · 7⁹ < M⁴`, and all joint divisibility bounds.

---

## 4. Verification

Run from this workspace:
```bash
./verify.sh > verify.log 2>&1
```
`verify.sh` checks the pinned upstream commit (`9097e2f90e66d2f6244209cb1c07f7120d17ec53`), scans `proofs/*.lean` for forbidden keywords, compiles `proofs/InertUpstream.lean` and `proofs/InertStrictOrbit.lean` under `flock /tmp/math-sprint-lean-build.lock` with `-DwarningAsError=true`, verifies `#print axioms` for all 70 theorems/lemmas in source order, runs both bounded FLINT scripts under `timeout 90`, and re-verifies SHA-256 file hashes.
