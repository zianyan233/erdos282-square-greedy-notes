import FormalConjectures.ErdosProblems.«282»

/-!
# Direct Unconditional Inert-Prime & Multi-Prime Theorems on Upstream Square Greedy

This module proves zero-trajectory-hypothesis theorems directly on
`Erdos282.greedyUnitFractionRem {d | IsSquare d} x` for arbitrary positive rationals
`x : ℚ` whose reduced denominator `x.den` carries odd valuation at inert primes
`p ≡ 3 (mod 4)`, arbitrary odd-valuation primes, or even-valuation `7 (mod 8)` dyadic
obstructions:

1. Universal exact finite-stopping trace extraction for all `x > 0` (with no smallness
   restriction on `x`), proving strict monotonicity of chosen roots and nonnegativity
   of all remainders.
2. Full `i ^ 3 < 4 * j ^ 2` greedy spacing extraction on `0 < x < 1 / 9` and sharpened
   `i ^ 3 < 3 * j ^ 2` greedy spacing extraction on `0 < x < 1 / 16` (covering `0 < x < 1 / 25`),
   plus upper-window prefix peeling on `1 < x < 10 / 9 ⊂ [1, π²/6)`.
3. Universal 3-collision (`n₁ < n₂ < n₃`) at the top `p`-adic tier
   `e = (s.lcm id).factorization p ≥ e₀ = (x.den.factorization p + 1) / 2 ≥ 1`,
   double-erase LCM persistence `p ^ e ∣ ((s.erase u).erase v).lcm id`, `ZMod 9`
   top-tier `2 + 1` split rigidity on valuation escalation, and `fullOddValProductDebt`
   divisibility across all odd-valuation primes (`p = 2`, `1 mod 4`, `3 mod 4`).
4. Unconditional early-step positivity (`rem 0 ≠ 0`, `rem 1 ≠ 0` for all odd-inert `x > 0`;
   `rem 2 ≠ 0` above `1 / (p ^ e₀ - 1) ^ 2 < x` and unconditionally for all `7 mod 8`
   even-dyadic-valuation rationals; `rem 3 ≠ 0` for odd-first-root `7 mod 8` odd denominators
   such as `1 / 7`, `1 / 23`, `1 / 47`).
5. Exponent-`9/4` height amplification (`p ^ (9 * e₀) < 1024 * (max s) ^ 4` on `(0, 1 / 9)`,
   `p ^ (9 * e₀) < 243 * (max s) ^ 4` on `(0, 1 / 16)`, and `p ^ (9 * e₀) < 2 * (max s) ^ 4`
   — hence `< 16 * (max s) ^ 4` — whenever `x < 1 / (p ^ e₀) ^ 2`), coupled with exponent-`27/8`
   dyadic 4-collision height bounds `(2 ^ (e₂₀ - 1)) ^ 27 < 4 ^ 19 * (max s) ^ 8` and joint
   dyadic + multi-inert radical bounds `(2 ^ (e₂₀ - 1) * inertBaseDebt x.den) ^ 9 < (128 * max s) ^ 16`.
-/

open Erdos282 Finset

namespace SqInertUpstream

/-- Squares remaining after deleting the squares of a finite root set `U`. -/
def SqAvail (U : Finset ℕ) : Set ℕ :=
  {d : ℕ | IsSquare d} \ (U.image fun u => u ^ 2 : Set ℕ)

lemma sqAvail_empty : SqAvail ∅ = {d : ℕ | IsSquare d} := by
  simp [SqAvail]

lemma mem_sqAvail_iff {U : Finset ℕ} {m : ℕ} :
    m ^ 2 ∈ SqAvail U ↔ m ∉ U := by
  change (IsSquare (m ^ 2) ∧ m ^ 2 ∉ (U.image fun u => u ^ 2 : Set ℕ)) ↔ m ∉ U
  simp only [mem_coe, mem_image]
  refine ⟨fun h hm => h.2 ⟨m, hm, rfl⟩, fun hm => ⟨⟨m, sq m⟩, ?_⟩⟩
  rintro ⟨u, hu, heq⟩
  have hmu : u = m := by nlinarith
  exact hm (hmu ▸ hu)

lemma sqAvail_diff (U : Finset ℕ) (m : ℕ) :
    SqAvail U \ {m ^ 2} = SqAvail (insert m U) := by
  ext d
  change (IsSquare d ∧ d ∉ (U.image fun u => u ^ 2 : Set ℕ)) ∧ d ≠ m ^ 2 ↔
    IsSquare d ∧ d ∉ ((insert m U).image fun u => u ^ 2 : Set ℕ)
  simp only [mem_coe, mem_image, mem_insert]
  constructor
  · rintro ⟨⟨hd, hnot⟩, hne⟩
    refine ⟨hd, ?_⟩
    rintro ⟨u, rfl | hu, rfl⟩
    · exact hne rfl
    · exact hnot ⟨u, hu, rfl⟩
  · rintro ⟨hd, hnot⟩
    refine ⟨⟨hd, fun ⟨u, hu, hdu⟩ => hnot ⟨u, Or.inr hu, hdu⟩⟩, ?_⟩
    rintro rfl
    exact hnot ⟨m, Or.inl rfl, rfl⟩

/-- Exact characterization of the next chosen root from `SqAvail U` when `0 < x`. -/
lemma least_sqAvail_root (U : Finset ℕ) {x : ℚ} (hx : 0 < x) :
    ∃ m : ℕ, 0 < m ∧ m ∉ U ∧
      sInf {d : ℕ | d ∈ SqAvail U ∧ 1 / x ≤ (d : ℚ)} = m ^ 2 ∧
      1 / x ≤ (m : ℚ) ^ 2 ∧
      ∀ k : ℕ, k < m → k ∉ U → ((k : ℚ) ^ 2 < 1 / x) := by
  let T := {d : ℕ | d ∈ SqAvail U ∧ 1 / x ≤ (d : ℚ)}
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / x)
  let M₀ := U.sup id + j + 1
  have hM₀_not : M₀ ∉ U := by
    intro hmem
    have hle : M₀ ≤ U.sup id := le_sup (f := id) hmem
    omega
  have hne : T.Nonempty := by
    refine ⟨M₀ ^ 2, mem_sqAvail_iff.mpr hM₀_not, hj.le.trans ?_⟩
    have hle : j ≤ M₀ ^ 2 := by
      have : j ≤ M₀ := by omega
      nlinarith
    exact_mod_cast hle
  have hmem : sInf T ∈ T := Nat.sInf_mem hne
  obtain ⟨⟨⟨m, hm_mul⟩, hnot_im⟩, hge⟩ := hmem
  have hm_eq : sInf T = m ^ 2 := by simpa [sq] using hm_mul
  have hm_avail : m ^ 2 ∈ SqAvail U := by
    rw [← hm_eq]
    exact ⟨⟨m, hm_mul⟩, hnot_im⟩
  have hm_not : m ∉ U := mem_sqAvail_iff.mp hm_avail
  have hge' : 1 / x ≤ (m : ℚ) ^ 2 := by
    have : 1 / x ≤ ((m ^ 2 : ℕ) : ℚ) := hm_eq ▸ hge
    simpa using this
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have hpos_inv : (0 : ℚ) < 1 / x := one_div_pos.mpr hx
    norm_num at hge'
    linarith
  refine ⟨m, hm_pos, hm_not, hm_eq, hge', ?_⟩
  intro k hkm hk_not
  by_contra! hkle
  have hkT : k ^ 2 ∈ T := ⟨mem_sqAvail_iff.mpr hk_not, by exact_mod_cast hkle⟩
  have hle_inf : sInf T ≤ k ^ 2 := Nat.sInf_le hkT
  rw [hm_eq] at hle_inf
  have hlt_sq : k ^ 2 < m ^ 2 := Nat.pow_lt_pow_left hkm (by decide : 2 ≠ 0)
  omega

/-- Upstream remainders on `SqAvail U` are always nonnegative for every `x` and `t`. -/
theorem greedy_sqAvail_rem_nonneg (U : Finset ℕ) (x : ℚ) (t : ℕ) :
    0 ≤ greedyUnitFractionRem (SqAvail U) x t := by
  induction t generalizing U x with
  | zero =>
    by_cases hx : x ≤ 0
    · simp [greedyUnitFractionRem, hx]
    · have hx_pos : 0 < x := not_le.mp hx
      obtain ⟨m, _, _, hpick, hge, _⟩ := least_sqAvail_root U hx_pos
      rw [greedyUnitFractionRem, if_neg hx]
      dsimp only
      rw [hpick, Nat.cast_pow]
      have hm2_pos : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
      rw [sub_nonneg, div_le_iff₀ hm2_pos]
      have := (div_le_iff₀ hx_pos).mp hge
      linarith
  | succ t ih =>
    by_cases hx : x ≤ 0
    · simp [greedyUnitFractionRem, hx]
    · have hx_pos : 0 < x := not_le.mp hx
      obtain ⟨m, _, _, hpick, _, _⟩ := least_sqAvail_root U hx_pos
      rw [greedyUnitFractionRem, if_neg hx]
      dsimp only
      rw [hpick, sqAvail_diff]
      exact ih (insert m U) (x - 1 / ((m ^ 2 : ℕ) : ℚ))

/-- Unconditional nonnegativity of `greedyUnitFractionRem {d | IsSquare d} x t`. -/
theorem upstream_sq_rem_nonneg (x : ℚ) (t : ℕ) :
    0 ≤ greedyUnitFractionRem {d : ℕ | IsSquare d} x t := by
  rw [← sqAvail_empty]
  exact greedy_sqAvail_rem_nonneg ∅ x t

/-- **Universal Exact Greedy Trace Extraction** (valid for all `0 < x`, no upper bound):
recovers the exact finite set `s` of chosen strictly increasing positive roots, its exact
first-root identity `s.min'`, and positivity at all earlier steps `r + 1 < s.card`. -/
theorem extract_sqAvail_trace (U : Finset ℕ) {x : ℚ} (hx : 0 < x)
    (hinv : ∀ u : ℕ, u ≤ U.sup id → u ∉ U → ((u : ℚ) ^ 2 < 1 / x))
    {t : ℕ} (hhit : greedyUnitFractionRem (SqAvail U) x t = 0) :
    ∃ (s : Finset ℕ) (hs : s.Nonempty),
      Disjoint U s ∧
      (∀ n ∈ s, U.sup id < n ∧ 0 < n) ∧
      s.card ≤ t + 1 ∧
      (∀ r : ℕ, r + 1 < s.card → 0 < greedyUnitFractionRem (SqAvail U) x r) ∧
      x = ∑ n ∈ s, 1 / (n : ℚ) ^ 2 ∧
      sInf {d : ℕ | d ∈ SqAvail U ∧ 1 / x ≤ (d : ℚ)} = (s.min' hs) ^ 2 := by
  induction t generalizing U x with
  | zero =>
    obtain ⟨m, hm_pos, hm_not, hpick, hge, _⟩ := least_sqAvail_root U hx
    have hm_gt : U.sup id < m := by
      by_contra! hle
      exact (hinv m hle hm_not).not_ge hge
    rw [greedyUnitFractionRem, if_neg (not_le.mpr hx)] at hhit
    dsimp only at hhit
    rw [hpick, Nat.cast_pow] at hhit
    have hne : ({m} : Finset ℕ).Nonempty := singleton_nonempty m
    refine ⟨{m}, hne, disjoint_singleton_right.mpr hm_not, ?_, by simp, ?_, ?_, ?_⟩
    · intro n hn
      rw [mem_singleton.mp hn]
      exact ⟨hm_gt, hm_pos⟩
    · intro r hr
      simp at hr
    · rw [sum_singleton]
      exact sub_eq_zero.mp hhit
    · simpa using hpick
  | succ t ih =>
    obtain ⟨m, hm_pos, hm_not, hpick, hge, hmin⟩ := least_sqAvail_root U hx
    have hm_gt : U.sup id < m := by
      by_contra! hle
      exact (hinv m hle hm_not).not_ge hge
    have hm2_pos : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
    have hrem_nonneg : 0 ≤ x - 1 / (m : ℚ) ^ 2 := by
      rw [sub_nonneg, div_le_iff₀ hm2_pos]
      have := (div_le_iff₀ hx).mp hge
      linarith
    rw [greedyUnitFractionRem, if_neg (not_le.mpr hx)] at hhit
    dsimp only at hhit
    rw [hpick, sqAvail_diff, Nat.cast_pow] at hhit
    rcases hrem_nonneg.eq_or_lt with hrem0 | hrem_pos
    · have hne : ({m} : Finset ℕ).Nonempty := singleton_nonempty m
      refine ⟨{m}, hne, disjoint_singleton_right.mpr hm_not, ?_, by simp, ?_, ?_, ?_⟩
      · intro n hn
        rw [mem_singleton.mp hn]
        exact ⟨hm_gt, hm_pos⟩
      · intro r hr
        simp at hr
      · rw [sum_singleton]
        linarith
      · simpa using hpick
    · have hsup_eq : (insert m U).sup id = m := by
        rw [sup_insert, id_eq, sup_eq_left]
        exact hm_gt.le
      have hinv' : ∀ u : ℕ, u ≤ (insert m U).sup id → u ∉ insert m U →
          ((u : ℚ) ^ 2 < 1 / (x - 1 / (m : ℚ) ^ 2)) := by
        intro u hule hunot
        rw [hsup_eq] at hule
        rw [mem_insert, not_or] at hunot
        have hlt_m : u < m := lt_of_le_of_ne hule hunot.1
        have hu_lt_x : (u : ℚ) ^ 2 < 1 / x := hmin u hlt_m hunot.2
        have hrem_lt_x : x - 1 / (m : ℚ) ^ 2 < x := by
          have : (0 : ℚ) < 1 / (m : ℚ) ^ 2 := by positivity
          linarith
        exact hu_lt_x.trans (one_div_lt_one_div_of_lt hrem_pos hrem_lt_x)
      obtain ⟨s, hs, hdisj, hgt, hcard, hpos_prev, hsum, _⟩ :=
        ih (insert m U) hrem_pos hinv' hhit
      rw [hsup_eq] at hgt
      have hm_not_s : m ∉ s := fun hms => lt_irrefl m (hgt m hms).1
      have hne' : (insert m s).Nonempty := insert_nonempty m s
      have hdisj_U : Disjoint U (insert m s) := by
        rw [disjoint_insert_right]
        exact ⟨hm_not, disjoint_of_subset_left (subset_insert m U) hdisj⟩
      have hmin_eq : (insert m s).min' hne' = m := by
        refine le_antisymm (min'_le _ _ (mem_insert_self m s))
          ((le_min'_iff (insert m s) hne').mpr fun n hn => ?_)
        rcases mem_insert.mp hn with rfl | hns
        · exact le_rfl
        · exact (hgt n hns).1.le
      refine ⟨insert m s, hne', hdisj_U, ?_, ?_, ?_, ?_, ?_⟩
      · intro n hn
        rcases mem_insert.mp hn with rfl | hns
        · exact ⟨hm_gt, hm_pos⟩
        · exact ⟨hm_gt.trans (hgt n hns).1, (hgt n hns).2⟩
      · rw [card_insert_of_notMem hm_not_s]
        omega
      · intro r hr
        rw [card_insert_of_notMem hm_not_s] at hr
        cases r with
        | zero =>
          rw [greedyUnitFractionRem, if_neg (not_le.mpr hx)]
          dsimp only
          rw [hpick, Nat.cast_pow]
          exact hrem_pos
        | succ r' =>
          rw [greedyUnitFractionRem, if_neg (not_le.mpr hx)]
          dsimp only
          rw [hpick, sqAvail_diff, Nat.cast_pow]
          exact hpos_prev r' (by omega)
      · rw [sum_insert hm_not_s, ← hsum]
        ring
      · rw [hmin_eq]
        exact hpick

/-- Direct specialization of `extract_sqAvail_trace` to `{d | IsSquare d}` for any `0 < x`. -/
theorem extract_upstream_trace {x : ℚ} (hx : 0 < x) {t : ℕ}
    (hhit : greedyUnitFractionRem {d : ℕ | IsSquare d} x t = 0) :
    ∃ (s : Finset ℕ) (hs : s.Nonempty),
      (∀ n ∈ s, 0 < n) ∧
      s.card ≤ t + 1 ∧
      (∀ r : ℕ, r + 1 < s.card → 0 < greedyUnitFractionRem {d : ℕ | IsSquare d} x r) ∧
      x = ∑ n ∈ s, 1 / (n : ℚ) ^ 2 ∧
      sInf {d : ℕ | IsSquare d ∧ 1 / x ≤ (d : ℚ)} = (s.min' hs) ^ 2 := by
  rw [← sqAvail_empty] at hhit
  have hinv : ∀ u : ℕ, u ≤ (∅ : Finset ℕ).sup id → u ∉ (∅ : Finset ℕ) →
      ((u : ℚ) ^ 2 < 1 / x) := by
    intro u hule _
    simp at hule
    subst hule
    simpa using one_div_pos.mpr hx
  obtain ⟨s, hs, _, hgt, hcard, hpos, hsum, hmin⟩ := extract_sqAvail_trace ∅ hx hinv hhit
  have hset : {d : ℕ | d ∈ SqAvail ∅ ∧ 1 / x ≤ (d : ℚ)} =
      {d : ℕ | IsSquare d ∧ 1 / x ≤ (d : ℚ)} := by
    ext d
    simp [sqAvail_empty]
  refine ⟨s, hs, fun n hn => (hgt n hn).2, hcard, ?_, hsum, ?_⟩
  · intro r hr
    rw [← sqAvail_empty]
    exact hpos r hr
  · rw [← hset]
    exact hmin

/-- Full greedy spacing extraction `i ^ 3 < 4 * j ^ 2` for `SqAvail U` once `4 ≤ U.sup id`. -/
lemma extract_spaced_sqAvail (U : Finset ℕ) {x : ℚ} (hk : 4 ≤ U.sup id)
    (hx : 0 ≤ x) (hsm : x * ((U.sup id : ℕ) : ℚ) ^ 3 < 4) {t : ℕ}
    (hhit : greedyUnitFractionRem (SqAvail U) x t = 0) :
    ∃ s : Finset ℕ,
      (∀ i ∈ s, U.sup id < i ∧ (U.sup id) ^ 3 < 4 * i ^ 2) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → i ^ 3 < 4 * j ^ 2) ∧
      s.card ≤ t + 1 ∧
      x = ∑ i ∈ s, 1 / (i : ℚ) ^ 2 := by
  induction t generalizing U x with
  | zero =>
    rcases hx.eq_or_lt with rfl | hx_pos
    · exact ⟨∅, by simp, by simp, by simp, by simp⟩
    obtain ⟨m, _, _, hpick, hge, _⟩ := least_sqAvail_root U hx_pos
    let k := U.sup id
    have hgrow : k ^ 3 < 4 * m ^ 2 := by
      have hge_mul : 1 ≤ x * (m : ℚ) ^ 2 := by
        have := (div_le_iff₀ hx_pos).mp hge
        linarith
      have hq : (k : ℚ) ^ 3 < 4 * (m : ℚ) ^ 2 := by
        have hk0 : (0 : ℚ) ≤ (k : ℚ) ^ 3 := by positivity
        have hm0 : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hge_mul hk0, mul_lt_mul_of_pos_right hsm hm0]
      exact_mod_cast hq
    have hgt : k < m := by
      by_contra! hle
      nlinarith [Nat.pow_le_pow_left hle 2, Nat.mul_le_mul_right (k ^ 2) hk]
    rw [greedyUnitFractionRem, if_neg (not_le.mpr hx_pos)] at hhit
    dsimp only at hhit
    rw [hpick, Nat.cast_pow] at hhit
    refine ⟨{m}, ?_, by simp, by simp, ?_⟩
    · intro i hi
      rw [mem_singleton.mp hi]
      exact ⟨hgt, hgrow⟩
    · rw [sum_singleton]
      exact sub_eq_zero.mp hhit
  | succ t ih =>
    rcases hx.eq_or_lt with rfl | hx_pos
    · exact ⟨∅, by simp, by simp, by simp, by simp⟩
    obtain ⟨m, _, _, hpick, hge, hmin⟩ := least_sqAvail_root U hx_pos
    let k := U.sup id
    have hgrow : k ^ 3 < 4 * m ^ 2 := by
      have hge_mul : 1 ≤ x * (m : ℚ) ^ 2 := by
        have := (div_le_iff₀ hx_pos).mp hge
        linarith
      have hq : (k : ℚ) ^ 3 < 4 * (m : ℚ) ^ 2 := by
        have hk0 : (0 : ℚ) ≤ (k : ℚ) ^ 3 := by positivity
        have hm0 : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hge_mul hk0, mul_lt_mul_of_pos_right hsm hm0]
      exact_mod_cast hq
    have hgt : k < m := by
      by_contra! hle
      nlinarith [Nat.pow_le_pow_left hle 2, Nat.mul_le_mul_right (k ^ 2) hk]
    have hhi : x * ((m : ℚ) - 1) ^ 2 < 1 := by
      by_cases heq : m = k + 1
      · rw [heq, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        have hkQ : (4 : ℚ) ≤ k := by exact_mod_cast hk
        have hxk2 : (0 : ℚ) ≤ x * (k : ℚ) ^ 2 := by positivity
        nlinarith [hsm, mul_le_mul_of_nonneg_left hkQ hxk2]
      · have hm1_not : m - 1 ∉ U := by
          intro hmem
          have : m - 1 ≤ k := le_sup (f := id) hmem
          omega
        have hlt := hmin (m - 1) (by omega) hm1_not
        have hcast : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [← hcast]
        have := (lt_div_iff₀ hx_pos).mp hlt
        linarith
    have hm4 : 4 ≤ m := by omega
    have hmQ : (4 : ℚ) ≤ m := by exact_mod_cast hm4
    have hrem_nonneg : 0 ≤ x - 1 / (m : ℚ) ^ 2 := by
      have hm2_pos : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
      rw [sub_nonneg, div_le_iff₀ hm2_pos]
      have := (div_le_iff₀ hx_pos).mp hge
      linarith
    have hnext : (x - 1 / (m : ℚ) ^ 2) * (m : ℚ) ^ 3 < 4 := by
      have hred : (x - 1 / (m : ℚ) ^ 2) * (m : ℚ) ^ 3 = x * (m : ℚ) ^ 3 - m := by
        field_simp
      rw [hred]
      have hm1_pos : (0 : ℚ) < ((m : ℚ) - 1) ^ 2 := by
        have : (0 : ℚ) < (m : ℚ) - 1 := by linarith
        positivity
      apply lt_of_mul_lt_mul_right _ hm1_pos.le
      have hm3_pos : (0 : ℚ) < (m : ℚ) ^ 3 := by positivity
      nlinarith [mul_lt_mul_of_pos_right hhi hm3_pos]
    rw [greedyUnitFractionRem, if_neg (not_le.mpr hx_pos)] at hhit
    dsimp only at hhit
    rw [hpick, sqAvail_diff, Nat.cast_pow] at hhit
    have hsup_eq : (insert m U).sup id = m := by
      rw [sup_insert, id_eq, sup_eq_left]
      exact hgt.le
    obtain ⟨s, hfirst, hpair, hcard, hsum⟩ :=
      ih (insert m U) (by rw [hsup_eq]; exact hm4) hrem_nonneg
        (by rw [hsup_eq]; exact hnext) hhit
    rw [hsup_eq] at hfirst
    have hm_not_s : m ∉ s := fun hms => lt_irrefl m (hfirst m hms).1
    refine ⟨insert m s, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | his
      · exact ⟨hgt, hgrow⟩
      · have hilt := (hfirst i his).1
        refine ⟨hgt.trans hilt, ?_⟩
        exact hgrow.trans_le (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hilt.le 2))
    · intro i hi j hj hij
      rcases mem_insert.mp hj with rfl | hjs
      · rcases mem_insert.mp hi with rfl | his
        · exact (lt_irrefl i hij).elim
        · exact ((hfirst i his).1.not_ge hij.le).elim
      · rcases mem_insert.mp hi with rfl | his
        · exact (hfirst j hjs).2
        · exact hpair i his j hjs hij
    · rw [card_insert_of_notMem hm_not_s]
      omega
    · rw [sum_insert hm_not_s, ← hsum]
      ring

/-- **Full Greedy Spacing Extraction on `(0, 1 / 9)`**:
Every terminating square-greedy input `x ∈ (0, 1 / 9)` has all roots `≥ 4`, pairwise
satisfying `i ^ 3 < 4 * j ^ 2`, and initial root satisfying `1 / x ≤ (min s) ^ 2`. -/
theorem extract_spaced_upstream_trace {x : ℚ} (hx : 0 < x) (hsmall : x < 1 / 9) {t : ℕ}
    (hhit : greedyUnitFractionRem {d : ℕ | IsSquare d} x t = 0) :
    ∃ (s : Finset ℕ) (hs : s.Nonempty),
      (∀ n ∈ s, 4 ≤ n) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → i ^ 3 < 4 * j ^ 2) ∧
      s.card ≤ t + 1 ∧
      x = ∑ n ∈ s, 1 / (n : ℚ) ^ 2 ∧
      1 / x ≤ ((s.min' hs : ℕ) : ℚ) ^ 2 := by
  rw [← sqAvail_empty] at hhit
  obtain ⟨m, _, _, hpick, hge, hmin⟩ := least_sqAvail_root ∅ hx
  have hm4 : 4 ≤ m := by
    by_contra! hlt
    have hm_le3 : (m : ℚ) ≤ 3 := by exact_mod_cast (show m ≤ 3 by omega)
    have hm2_le9 : (m : ℚ) ^ 2 ≤ 9 := by nlinarith
    have hgt9 : (9 : ℚ) < 1 / x := by
      rw [lt_div_iff₀ hx]
      linarith
    linarith
  have hhi : x * ((m : ℚ) - 1) ^ 2 < 1 := by
    have hlt := hmin (m - 1) (by omega) (notMem_empty _)
    have hcast : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [← hcast]
    have := (lt_div_iff₀ hx).mp hlt
    linarith
  have hm2_pos : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
  have hrem_nonneg : 0 ≤ x - 1 / (m : ℚ) ^ 2 := by
    rw [sub_nonneg, div_le_iff₀ hm2_pos]
    have := (div_le_iff₀ hx).mp hge
    linarith
  rw [greedyUnitFractionRem, if_neg (not_le.mpr hx)] at hhit
  dsimp only at hhit
  rw [hpick, sqAvail_diff, Nat.cast_pow] at hhit
  cases t with
  | zero =>
    have hne : ({m} : Finset ℕ).Nonempty := singleton_nonempty m
    refine ⟨{m}, hne, ?_, by simp, by simp, ?_, ?_⟩
    · intro n hn
      rw [mem_singleton.mp hn]
      exact hm4
    · rw [sum_singleton]
      exact sub_eq_zero.mp hhit
    · simpa using hge
  | succ t' =>
    have hmQ : (4 : ℚ) ≤ m := by exact_mod_cast hm4
    have hnext : (x - 1 / (m : ℚ) ^ 2) * (m : ℚ) ^ 3 < 4 := by
      have hred : (x - 1 / (m : ℚ) ^ 2) * (m : ℚ) ^ 3 = x * (m : ℚ) ^ 3 - m := by
        field_simp
      rw [hred]
      have hm1_pos : (0 : ℚ) < ((m : ℚ) - 1) ^ 2 := by
        have : (0 : ℚ) < (m : ℚ) - 1 := by linarith
        positivity
      apply lt_of_mul_lt_mul_right _ hm1_pos.le
      have hm3_pos : (0 : ℚ) < (m : ℚ) ^ 3 := by positivity
      nlinarith [mul_lt_mul_of_pos_right hhi hm3_pos]
    have hsup_single : ({m} : Finset ℕ).sup id = m := by simp
    obtain ⟨s, hfirst, hpair, hcard, hsum⟩ :=
      extract_spaced_sqAvail {m} (by rw [hsup_single]; exact hm4) hrem_nonneg
        (by rw [hsup_single]; exact hnext) hhit
    rw [hsup_single] at hfirst
    have hm_not_s : m ∉ s := fun hms => lt_irrefl m (hfirst m hms).1
    have hne' : (insert m s).Nonempty := insert_nonempty m s
    have hmin_eq : (insert m s).min' hne' = m := by
      refine le_antisymm (min'_le _ _ (mem_insert_self m s))
        ((le_min'_iff (insert m s) hne').mpr fun n hn => ?_)
      rcases mem_insert.mp hn with rfl | hns
      · exact le_rfl
      · exact (hfirst n hns).1.le
    refine ⟨insert m s, hne', ?_, ?_, ?_, ?_, ?_⟩
    · intro n hn
      rcases mem_insert.mp hn with rfl | hns
      · exact hm4
      · have := (hfirst n hns).1
        omega
    · intro i hi j hj hij
      rcases mem_insert.mp hj with rfl | hjs
      · rcases mem_insert.mp hi with rfl | his
        · exact (lt_irrefl i hij).elim
        · exact ((hfirst i his).1.not_ge hij.le).elim
      · rcases mem_insert.mp hi with rfl | his
        · exact (hfirst j hjs).2
        · exact hpair i his j hjs hij
    · rw [card_insert_of_notMem hm_not_s]
      omega
    · rw [sum_insert hm_not_s, ← hsum]
      ring
    · rw [hmin_eq]
      exact hge

/-- Sharpened greedy spacing `i ^ 3 < 3 * j ^ 2` for `SqAvail U` once `5 ≤ U.sup id`. -/
lemma extract_tight_spaced_sqAvail (U : Finset ℕ) {x : ℚ} (hk : 5 ≤ U.sup id)
    (hx : 0 ≤ x) (hsm : x * ((U.sup id : ℕ) : ℚ) ^ 3 < 3) {t : ℕ}
    (hhit : greedyUnitFractionRem (SqAvail U) x t = 0) :
    ∃ s : Finset ℕ,
      (∀ i ∈ s, U.sup id < i ∧ (U.sup id) ^ 3 < 3 * i ^ 2) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → i ^ 3 < 3 * j ^ 2) ∧
      s.card ≤ t + 1 ∧
      x = ∑ i ∈ s, 1 / (i : ℚ) ^ 2 := by
  induction t generalizing U x with
  | zero =>
    rcases hx.eq_or_lt with rfl | hx_pos
    · exact ⟨∅, by simp, by simp, by simp, by simp⟩
    obtain ⟨m, _, _, hpick, hge, _⟩ := least_sqAvail_root U hx_pos
    let k := U.sup id
    have hgrow : k ^ 3 < 3 * m ^ 2 := by
      have hge_mul : 1 ≤ x * (m : ℚ) ^ 2 := by
        have := (div_le_iff₀ hx_pos).mp hge
        linarith
      have hq : (k : ℚ) ^ 3 < 3 * (m : ℚ) ^ 2 := by
        have hk0 : (0 : ℚ) ≤ (k : ℚ) ^ 3 := by positivity
        have hm0 : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hge_mul hk0, mul_lt_mul_of_pos_right hsm hm0]
      exact_mod_cast hq
    have hgt : k < m := by
      by_contra! hle
      nlinarith [Nat.pow_le_pow_left hle 2, Nat.mul_le_mul_right (k ^ 2) hk]
    rw [greedyUnitFractionRem, if_neg (not_le.mpr hx_pos)] at hhit
    dsimp only at hhit
    rw [hpick, Nat.cast_pow] at hhit
    refine ⟨{m}, ?_, by simp, by simp, ?_⟩
    · intro i hi
      rw [mem_singleton.mp hi]
      exact ⟨hgt, hgrow⟩
    · rw [sum_singleton]
      exact sub_eq_zero.mp hhit
  | succ t ih =>
    rcases hx.eq_or_lt with rfl | hx_pos
    · exact ⟨∅, by simp, by simp, by simp, by simp⟩
    obtain ⟨m, _, _, hpick, hge, hmin⟩ := least_sqAvail_root U hx_pos
    let k := U.sup id
    have hgrow : k ^ 3 < 3 * m ^ 2 := by
      have hge_mul : 1 ≤ x * (m : ℚ) ^ 2 := by
        have := (div_le_iff₀ hx_pos).mp hge
        linarith
      have hq : (k : ℚ) ^ 3 < 3 * (m : ℚ) ^ 2 := by
        have hk0 : (0 : ℚ) ≤ (k : ℚ) ^ 3 := by positivity
        have hm0 : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hge_mul hk0, mul_lt_mul_of_pos_right hsm hm0]
      exact_mod_cast hq
    have hgt : k < m := by
      by_contra! hle
      nlinarith [Nat.pow_le_pow_left hle 2, Nat.mul_le_mul_right (k ^ 2) hk]
    have hhi : x * ((m : ℚ) - 1) ^ 2 < 1 := by
      by_cases heq : m = k + 1
      · rw [heq, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        have hkQ : (5 : ℚ) ≤ k := by exact_mod_cast hk
        have hxk2 : (0 : ℚ) ≤ x * (k : ℚ) ^ 2 := by positivity
        nlinarith [hsm, mul_le_mul_of_nonneg_left hkQ hxk2]
      · have hm1_not : m - 1 ∉ U := by
          intro hmem
          have : m - 1 ≤ k := le_sup (f := id) hmem
          omega
        have hlt := hmin (m - 1) (by omega) hm1_not
        have hcast : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [← hcast]
        have := (lt_div_iff₀ hx_pos).mp hlt
        linarith
    have hm5 : 5 ≤ m := by omega
    have hmQ : (5 : ℚ) ≤ m := by exact_mod_cast hm5
    have hrem_nonneg : 0 ≤ x - 1 / (m : ℚ) ^ 2 := by
      have hm2_pos : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
      rw [sub_nonneg, div_le_iff₀ hm2_pos]
      have := (div_le_iff₀ hx_pos).mp hge
      linarith
    have hnext : (x - 1 / (m : ℚ) ^ 2) * (m : ℚ) ^ 3 < 3 := by
      have hred : (x - 1 / (m : ℚ) ^ 2) * (m : ℚ) ^ 3 = x * (m : ℚ) ^ 3 - m := by
        field_simp
      rw [hred]
      have hm1_pos : (0 : ℚ) < ((m : ℚ) - 1) ^ 2 := by
        have : (0 : ℚ) < (m : ℚ) - 1 := by linarith
        positivity
      apply lt_of_mul_lt_mul_right _ hm1_pos.le
      have hm3_pos : (0 : ℚ) < (m : ℚ) ^ 3 := by positivity
      have h5m : (0 : ℚ) ≤ (m : ℚ) * ((m : ℚ) - 5) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_lt_mul_of_pos_right hhi hm3_pos, h5m]
    rw [greedyUnitFractionRem, if_neg (not_le.mpr hx_pos)] at hhit
    dsimp only at hhit
    rw [hpick, sqAvail_diff, Nat.cast_pow] at hhit
    have hsup_eq : (insert m U).sup id = m := by
      rw [sup_insert, id_eq, sup_eq_left]
      exact hgt.le
    obtain ⟨s, hfirst, hpair, hcard, hsum⟩ :=
      ih (insert m U) (by rw [hsup_eq]; exact hm5) hrem_nonneg
        (by rw [hsup_eq]; exact hnext) hhit
    rw [hsup_eq] at hfirst
    have hm_not_s : m ∉ s := fun hms => lt_irrefl m (hfirst m hms).1
    refine ⟨insert m s, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | his
      · exact ⟨hgt, hgrow⟩
      · have hilt := (hfirst i his).1
        refine ⟨hgt.trans hilt, ?_⟩
        exact hgrow.trans_le (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hilt.le 2))
    · intro i hi j hj hij
      rcases mem_insert.mp hj with rfl | hjs
      · rcases mem_insert.mp hi with rfl | his
        · exact (lt_irrefl i hij).elim
        · exact ((hfirst i his).1.not_ge hij.le).elim
      · rcases mem_insert.mp hi with rfl | his
        · exact (hfirst j hjs).2
        · exact hpair i his j hjs hij
    · rw [card_insert_of_notMem hm_not_s]
      omega
    · rw [sum_insert hm_not_s, ← hsum]
      ring

/-- **Sharpened Greedy Spacing Extraction on `(0, 1 / 16)`** (covering `(0, 1 / 25)`):
Every terminating square-greedy input `x ∈ (0, 1 / 16)` has all roots `≥ 5` and
pairwise `i ^ 3 < 3 * j ^ 2`. -/
theorem extract_tight_spaced_upstream_trace {x : ℚ} (hx : 0 < x) (hsmall : x < 1 / 16)
    {t : ℕ} (hhit : greedyUnitFractionRem {d : ℕ | IsSquare d} x t = 0) :
    ∃ (s : Finset ℕ) (hs : s.Nonempty),
      (∀ n ∈ s, 5 ≤ n) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → i ^ 3 < 3 * j ^ 2) ∧
      s.card ≤ t + 1 ∧
      x = ∑ n ∈ s, 1 / (n : ℚ) ^ 2 ∧
      1 / x ≤ ((s.min' hs : ℕ) : ℚ) ^ 2 := by
  rw [← sqAvail_empty] at hhit
  obtain ⟨m, _, _, hpick, hge, hmin⟩ := least_sqAvail_root ∅ hx
  have hm5 : 5 ≤ m := by
    by_contra! hlt
    have hm_le4 : (m : ℚ) ≤ 4 := by exact_mod_cast (show m ≤ 4 by omega)
    have hm2_le16 : (m : ℚ) ^ 2 ≤ 16 := by nlinarith
    have hgt16 : (16 : ℚ) < 1 / x := by
      rw [lt_div_iff₀ hx]
      linarith
    linarith
  have hhi : x * ((m : ℚ) - 1) ^ 2 < 1 := by
    have hlt := hmin (m - 1) (by omega) (notMem_empty _)
    have hcast : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [← hcast]
    have := (lt_div_iff₀ hx).mp hlt
    linarith
  have hm2_pos : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
  have hrem_nonneg : 0 ≤ x - 1 / (m : ℚ) ^ 2 := by
    rw [sub_nonneg, div_le_iff₀ hm2_pos]
    have := (div_le_iff₀ hx).mp hge
    linarith
  rw [greedyUnitFractionRem, if_neg (not_le.mpr hx)] at hhit
  dsimp only at hhit
  rw [hpick, sqAvail_diff, Nat.cast_pow] at hhit
  cases t with
  | zero =>
    have hne : ({m} : Finset ℕ).Nonempty := singleton_nonempty m
    refine ⟨{m}, hne, ?_, by simp, by simp, ?_, ?_⟩
    · intro n hn
      rw [mem_singleton.mp hn]
      exact hm5
    · rw [sum_singleton]
      exact sub_eq_zero.mp hhit
    · simpa using hge
  | succ t' =>
    have hmQ : (5 : ℚ) ≤ m := by exact_mod_cast hm5
    have hnext : (x - 1 / (m : ℚ) ^ 2) * (m : ℚ) ^ 3 < 3 := by
      have hred : (x - 1 / (m : ℚ) ^ 2) * (m : ℚ) ^ 3 = x * (m : ℚ) ^ 3 - m := by
        field_simp
      rw [hred]
      have hm1_pos : (0 : ℚ) < ((m : ℚ) - 1) ^ 2 := by
        have : (0 : ℚ) < (m : ℚ) - 1 := by linarith
        positivity
      apply lt_of_mul_lt_mul_right _ hm1_pos.le
      have hm3_pos : (0 : ℚ) < (m : ℚ) ^ 3 := by positivity
      have h5m : (0 : ℚ) ≤ (m : ℚ) * ((m : ℚ) - 5) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_lt_mul_of_pos_right hhi hm3_pos, h5m]
    have hsup_single : ({m} : Finset ℕ).sup id = m := by simp
    obtain ⟨s, hfirst, hpair, hcard, hsum⟩ :=
      extract_tight_spaced_sqAvail {m} (by rw [hsup_single]; exact hm5) hrem_nonneg
        (by rw [hsup_single]; exact hnext) hhit
    rw [hsup_single] at hfirst
    have hm_not_s : m ∉ s := fun hms => lt_irrefl m (hfirst m hms).1
    have hne' : (insert m s).Nonempty := insert_nonempty m s
    have hmin_eq : (insert m s).min' hne' = m := by
      refine le_antisymm (min'_le _ _ (mem_insert_self m s))
        ((le_min'_iff (insert m s) hne').mpr fun n hn => ?_)
      rcases mem_insert.mp hn with rfl | hns
      · exact le_rfl
      · exact (hfirst n hns).1.le
    refine ⟨insert m s, hne', ?_, ?_, ?_, ?_, ?_⟩
    · intro n hn
      rcases mem_insert.mp hn with rfl | hns
      · exact hm5
      · have := (hfirst n hns).1
        omega
    · intro i hi j hj hij
      rcases mem_insert.mp hj with rfl | hjs
      · rcases mem_insert.mp hi with rfl | his
        · exact (lt_irrefl i hij).elim
        · exact ((hfirst i his).1.not_ge hij.le).elim
      · rcases mem_insert.mp hi with rfl | his
        · exact (hfirst j hjs).2
        · exact hpair i his j hjs hij
    · rw [card_insert_of_notMem hm_not_s]
      omega
    · rw [sum_insert hm_not_s, ← hsum]
      ring
    · rw [hmin_eq]
      exact hge

lemma rat_eq_natAbs_div_den {x : ℚ} (hx : 0 < x) :
    x = ((x.num.natAbs : ℕ) : ℚ) / (x.den : ℚ) := by
  have hnum_nonneg : 0 ≤ x.num := (Rat.num_pos.mpr hx).le
  have hz : ((x.num.natAbs : ℕ) : ℤ) = x.num := Int.ofNat_natAbs_of_nonneg hnum_nonneg
  have hq : ((x.num.natAbs : ℕ) : ℚ) = (x.num : ℚ) := by
    rw [← Int.cast_natCast, hz]
  rw [hq]
  exact (Rat.num_div_den x).symm

lemma clear_rat_sum_squares {x : ℚ} (hx : 0 < x) {s : Finset ℕ}
    (hpos : ∀ n ∈ s, 0 < n) (heq : x = ∑ n ∈ s, 1 / (n : ℚ) ^ 2) :
    let L := s.lcm id
    x.den * (∑ n ∈ s, (L / n) ^ 2) = x.num.natAbs * L ^ 2 := by
  intro L
  have hL : L ≠ 0 := lcm_ne_zero_iff.mpr fun n hn => (hpos n hn).ne'
  have hbQ : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_pos.ne'
  have hsumQ : (∑ n ∈ s, ((L / n : ℕ) : ℚ) ^ 2) =
      (L : ℚ) ^ 2 * ∑ n ∈ s, 1 / (n : ℚ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos n hn).ne'
    have hdiv : n ∣ L := dvd_lcm (f := id) hn
    have hd : ((L / n : ℕ) : ℚ) * (n : ℚ) = (L : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdiv
    field_simp [hnQ]
    nlinarith [hd]
  have hQ : (x.den : ℚ) * (∑ n ∈ s, ((L / n : ℕ) : ℚ) ^ 2) =
      ((x.num.natAbs : ℕ) : ℚ) * (L : ℚ) ^ 2 := by
    have hx_div := rat_eq_natAbs_div_den hx
    rw [hsumQ, ← heq]
    calc (x.den : ℚ) * ((L : ℚ) ^ 2 * x)
        = (x * (x.den : ℚ)) * (L : ℚ) ^ 2 := by ring
      _ = (((x.num.natAbs : ℕ) : ℚ) / (x.den : ℚ) * (x.den : ℚ)) * (L : ℚ) ^ 2 :=
          congrArg (fun z => (z * (x.den : ℚ)) * (L : ℚ) ^ 2) hx_div
      _ = ((x.num.natAbs : ℕ) : ℚ) * (L : ℚ) ^ 2 := by rw [div_mul_cancel₀ _ hbQ]
  exact_mod_cast hQ

lemma binary_anisotropic_mod_p {p : ℕ} [Fact p.Prime] (h3 : p % 4 = 3)
    {u v : ZMod p} (h : u ^ 2 + v ^ 2 = 0) : u = 0 ∧ v = 0 := by
  by_contra hnot
  by_cases hv : v = 0
  · subst hv
    simp at h
    exact hnot ⟨h, rfl⟩
  · have hratio : (u / v) ^ 2 = -1 := by
      field_simp [hv]
      linear_combination h
    have hsq : IsSquare (-1 : ZMod p) := ⟨u / v, by rw [← sq, hratio]⟩
    rw [ZMod.exists_sq_eq_neg_one_iff] at hsq
    omega

/-- **Universal Odd-Valuation Prime 2-Copy Law** (for *every* prime `p`, including `2`
and `p ≡ 1 (mod 4)`): whenever `Odd (x.den.factorization p)` and `x = ∑ n ∈ s, 1 / n²`,
at least **2** distinct roots in `s` attain the exact maximum valuation `e ≥ e₀ ≥ 1`. -/
theorem odd_valuation_two_copy_law {x : ℚ} (hx : 0 < x) {s : Finset ℕ}
    (hpos : ∀ n ∈ s, 0 < n) (heq : x = ∑ n ∈ s, 1 / (n : ℚ) ^ 2)
    {p : ℕ} (hp : p.Prime) (hodd : Odd (x.den.factorization p)) :
    let L := s.lcm id
    let e := L.factorization p
    let e₀ := (x.den.factorization p + 1) / 2
    let top := s.filter (fun n => n.factorization p = e)
    (1 ≤ e₀ ∧ e₀ ≤ e) ∧
      2 ≤ top.card ∧
      p ^ (2 * e) ∣ (∏ n ∈ s, n) ∧
      (∀ u : ℕ, p ^ e ∣ (s.erase u).lcm id) := by
  intro L e e₀ top
  have hL : L ≠ 0 := lcm_ne_zero_iff.mpr fun n hn => (hpos n hn).ne'
  have hclear := clear_rat_sum_squares hx hpos heq
  change x.den * (∑ n ∈ s, (L / n) ^ 2) = x.num.natAbs * L ^ 2 at hclear
  let S := ∑ n ∈ s, (L / n) ^ 2
  have ha_pos : 0 < x.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hx).ne'
  have hrhs_ne : x.num.natAbs * L ^ 2 ≠ 0 := mul_ne_zero ha_pos.ne' (pow_ne_zero 2 hL)
  have hS_ne : S ≠ 0 := by
    intro h0
    rw [show ∑ n ∈ s, (L / n) ^ 2 = 0 from h0, mul_zero] at hclear
    exact hrhs_ne hclear.symm
  have ⟨m_odd, hk_eq⟩ := hodd
  have hp_dvd_den : p ∣ x.den := by
    rw [hp.dvd_iff_one_le_factorization x.den_pos.ne']
    omega
  have hp_not_num : ¬ p ∣ x.num.natAbs := by
    intro hpa
    have hgcd : p ∣ x.num.natAbs.gcd x.den := Nat.dvd_gcd hpa hp_dvd_den
    rw [x.reduced.gcd_eq_one] at hgcd
    exact hp.not_dvd_one hgcd
  have hval_eq : x.den.factorization p + S.factorization p = 2 * e := by
    have h1 := congrArg (fun z => z.factorization p) hclear
    rw [Nat.factorization_mul x.den_pos.ne' hS_ne, Finsupp.add_apply,
      Nat.factorization_mul ha_pos.ne' (pow_ne_zero 2 hL), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hp_not_num, zero_add,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h1
    exact h1
  have he₀_pos : 1 ≤ e₀ := by
    change 1 ≤ (x.den.factorization p + 1) / 2
    omega
  have he₀_le : e₀ ≤ e := by
    change (x.den.factorization p + 1) / 2 ≤ e
    omega
  have hp_dvd_S : p ∣ S := by
    rw [hp.dvd_iff_one_le_factorization hS_ne]
    omega
  let rest := s.filter (fun n => n.factorization p ≠ e)
  have hpart : top ∪ rest = s := by
    ext n; simp only [top, rest, mem_union, mem_filter]; tauto
  have hdisj : Disjoint top rest := by
    rw [disjoint_filter]; intro _ _ h1 h2; exact h2 h1
  have hsum_split : S = (∑ n ∈ top, (L / n) ^ 2) + (∑ n ∈ rest, (L / n) ^ 2) := by
    change (∑ n ∈ s, (L / n) ^ 2) = _
    rw [← hpart, sum_union hdisj]
  have hp_rest : p ∣ ∑ n ∈ rest, (L / n) ^ 2 := by
    apply Finset.dvd_sum
    intro n hnr
    obtain ⟨hns, hvne⟩ := mem_filter.mp hnr
    have hdiv : n ∣ L := dvd_lcm (f := id) hns
    have hvle : n.factorization p ≤ e :=
      (Nat.factorization_le_iff_dvd (hpos n hns).ne' hL).mpr hdiv p
    have hqne : L / n ≠ 0 := by
      intro h0
      have := Nat.div_mul_cancel hdiv
      rw [h0, zero_mul] at this
      exact hL this.symm
    have hp_q : p ∣ (L / n) := by
      rw [hp.dvd_iff_one_le_factorization hqne, Nat.factorization_div hdiv,
        Finsupp.tsub_apply]
      omega
    exact dvd_trans hp_q (dvd_pow_self _ (by decide : 2 ≠ 0))
  have hp_top : p ∣ ∑ n ∈ top, (L / n) ^ 2 := by
    rw [hsum_split] at hp_dvd_S
    exact (Nat.dvd_add_iff_left hp_rest).mpr hp_dvd_S
  have htop_notp : ∀ n ∈ top, ¬ p ∣ (L / n) := by
    intro n hnt
    obtain ⟨hns, hve⟩ := mem_filter.mp hnt
    have hdiv : n ∣ L := dvd_lcm (f := id) hns
    have hqne : L / n ≠ 0 := by
      intro h0
      have := Nat.div_mul_cancel hdiv
      rw [h0, zero_mul] at this
      exact hL this.symm
    rw [hp.dvd_iff_one_le_factorization hqne, Nat.factorization_div hdiv,
      Finsupp.tsub_apply, hve]
    omega
  have htop_ne : top.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hlcm_dvd : L ∣ p ^ (e - 1) * ordCompl[p] L := by
      apply Finset.lcm_dvd
      intro n hns
      have hvne : n.factorization p ≠ e := fun he' => by
        have : n ∈ top := mem_filter.mpr ⟨hns, he'⟩
        rw [hemp] at this
        exact notMem_empty n this
      have hdiv : n ∣ L := dvd_lcm (f := id) hns
      have hvle : n.factorization p ≤ e :=
        (Nat.factorization_le_iff_dvd (hpos n hns).ne' hL).mpr hdiv p
      have hppart : p ^ n.factorization p ∣ p ^ (e - 1) :=
        Nat.pow_dvd_pow p (by omega)
      have hcopart : ordCompl[p] n ∣ ordCompl[p] L :=
        Nat.ordCompl_dvd_ordCompl_of_dvd hdiv p
      rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
      exact mul_dvd_mul hppart hcopart
    have hL_eq : p ^ e * ordCompl[p] L = L := Nat.ordProj_mul_ordCompl_eq_self L p
    have hord_pos : 0 < ordCompl[p] L := Nat.ordCompl_pos p hL
    have hle : p ^ e * ordCompl[p] L ≤ p ^ (e - 1) * ordCompl[p] L := by
      rw [hL_eq]
      exact Nat.le_of_dvd (Nat.mul_pos (pow_pos hp.pos _) hord_pos) hlcm_dvd
    have hlt : p ^ (e - 1) < p ^ e :=
      Nat.pow_lt_pow_right hp.one_lt (by omega)
    nlinarith
  have hcard2 : 2 ≤ top.card := by
    by_contra! hlt2
    have hpos_c : 0 < top.card := htop_ne.card_pos
    have h1 : top.card = 1 := by omega
    obtain ⟨n₁, hn₁⟩ := card_eq_one.mp h1
    have hmem₁ : n₁ ∈ top := by rw [hn₁]; simp
    rw [hn₁, sum_singleton] at hp_top
    exact htop_notp n₁ hmem₁ (hp.dvd_of_dvd_pow hp_top)
  have hprod_ne : (∏ n ∈ s, n) ≠ 0 :=
    prod_ne_zero_iff.mpr fun n hn => (hpos n hn).ne'
  have hdvd_prod : p ^ (2 * e) ∣ ∏ n ∈ s, n := by
    rw [hp.pow_dvd_iff_le_factorization hprod_ne,
      Nat.factorization_prod_apply (fun n hn => (hpos n hn).ne')]
    have hsub : top ⊆ s := filter_subset _ s
    have hle_sum : ∑ n ∈ top, n.factorization p ≤ ∑ n ∈ s, n.factorization p :=
      sum_le_sum_of_subset hsub
    have htop_sum : ∑ n ∈ top, n.factorization p = top.card * e := by
      calc ∑ n ∈ top, n.factorization p = ∑ _n ∈ top, e :=
            sum_congr rfl fun n hn => (mem_filter.mp hn).2
        _ = top.card * e := by simp
    rw [htop_sum] at hle_sum
    exact (Nat.mul_le_mul_right e hcard2).trans hle_sum
  have herase1 : ∀ u : ℕ, p ^ e ∣ (s.erase u).lcm id := by
    intro u
    have hcard_er : 0 < (top.erase u).card := by
      have h1 : top.card - 1 ≤ (top.erase u).card := pred_card_le_card_erase
      omega
    obtain ⟨w, hw⟩ := card_pos.mp hcard_er
    have hw_u : w ≠ u := (mem_erase.mp hw).1
    have hw_top : w ∈ top := mem_of_mem_erase hw
    obtain ⟨hw_s, hw_e⟩ := mem_filter.mp hw_top
    have hw_er : w ∈ s.erase u := mem_erase.mpr ⟨hw_u, hw_s⟩
    have hpe_w : p ^ e ∣ w := by
      rw [hp.pow_dvd_iff_le_factorization (hpos w hw_s).ne', hw_e]
    exact dvd_trans hpe_w (dvd_lcm (f := id) hw_er)
  exact ⟨⟨he₀_pos, he₀_le⟩, hcard2, hdvd_prod, herase1⟩

/-- **Universal Odd-Valuation Inert-Prime Top-Tier Law**:
For any rational `x > 0`, any finite square expansion `x = ∑ n ∈ s, 1 / n²`, and any
prime `p ≡ 3 (mod 4)` with `Odd (x.den.factorization p)`:
1. `e = (s.lcm id).factorization p` satisfies `e ≥ e₀ = (x.den.factorization p + 1) / 2 ≥ 1`;
2. At least **3** distinct elements of `s` achieve the exact maximum valuation `e`;
3. `p ^ (3 * e)` divides `∏ n ∈ s, n`;
4. After erasing any two roots `u, v`, `p ^ e` still divides `((s.erase u).erase v).lcm id`;
5. Whenever `e > e₀` (valuation escalation), `p ^ 2` divides `∑ n ∈ top, (L / n) ^ 2`. -/
theorem odd_inert_valuation_law {x : ℚ} (hx : 0 < x) {s : Finset ℕ}
    (hpos : ∀ n ∈ s, 0 < n) (heq : x = ∑ n ∈ s, 1 / (n : ℚ) ^ 2)
    {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) (hodd : Odd (x.den.factorization p)) :
    let L := s.lcm id
    let e := L.factorization p
    let e₀ := (x.den.factorization p + 1) / 2
    let top := s.filter (fun n => n.factorization p = e)
    (1 ≤ e₀ ∧ e₀ ≤ e) ∧
      3 ≤ top.card ∧
      p ^ (3 * e) ∣ (∏ n ∈ s, n) ∧
      (∀ u v : ℕ, p ^ e ∣ ((s.erase u).erase v).lcm id) ∧
      (e₀ < e → p ^ 2 ∣ ∑ n ∈ top, (L / n) ^ 2) := by
  intro L e e₀ top
  have hL : L ≠ 0 := lcm_ne_zero_iff.mpr fun n hn => (hpos n hn).ne'
  have hclear := clear_rat_sum_squares hx hpos heq
  change x.den * (∑ n ∈ s, (L / n) ^ 2) = x.num.natAbs * L ^ 2 at hclear
  let S := ∑ n ∈ s, (L / n) ^ 2
  have ha_pos : 0 < x.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hx).ne'
  have hrhs_ne : x.num.natAbs * L ^ 2 ≠ 0 := mul_ne_zero ha_pos.ne' (pow_ne_zero 2 hL)
  have hS_ne : S ≠ 0 := by
    intro h0
    rw [show ∑ n ∈ s, (L / n) ^ 2 = 0 from h0, mul_zero] at hclear
    exact hrhs_ne hclear.symm
  have ⟨m_odd, hk_eq⟩ := hodd
  have hp_dvd_den : p ∣ x.den := by
    rw [hp.dvd_iff_one_le_factorization x.den_pos.ne']
    omega
  have hp_not_num : ¬ p ∣ x.num.natAbs := by
    intro hpa
    have hgcd : p ∣ x.num.natAbs.gcd x.den := Nat.dvd_gcd hpa hp_dvd_den
    rw [x.reduced.gcd_eq_one] at hgcd
    exact hp.not_dvd_one hgcd
  have hval_eq : x.den.factorization p + S.factorization p = 2 * e := by
    have h1 := congrArg (fun z => z.factorization p) hclear
    rw [Nat.factorization_mul x.den_pos.ne' hS_ne, Finsupp.add_apply,
      Nat.factorization_mul ha_pos.ne' (pow_ne_zero 2 hL), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hp_not_num, zero_add,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h1
    exact h1
  have he₀_pos : 1 ≤ e₀ := by
    change 1 ≤ (x.den.factorization p + 1) / 2
    omega
  have he₀_le : e₀ ≤ e := by
    change (x.den.factorization p + 1) / 2 ≤ e
    omega
  have hp_dvd_S : p ∣ S := by
    rw [hp.dvd_iff_one_le_factorization hS_ne]
    omega
  let rest := s.filter (fun n => n.factorization p ≠ e)
  have hpart : top ∪ rest = s := by
    ext n; simp only [top, rest, mem_union, mem_filter]; tauto
  have hdisj : Disjoint top rest := by
    rw [disjoint_filter]; intro _ _ h1 h2; exact h2 h1
  have hsum_split : S = (∑ n ∈ top, (L / n) ^ 2) + (∑ n ∈ rest, (L / n) ^ 2) := by
    change (∑ n ∈ s, (L / n) ^ 2) = _
    rw [← hpart, sum_union hdisj]
  have hp2_rest : p ^ 2 ∣ ∑ n ∈ rest, (L / n) ^ 2 := by
    apply Finset.dvd_sum
    intro n hnr
    obtain ⟨hns, hvne⟩ := mem_filter.mp hnr
    have hdiv : n ∣ L := dvd_lcm (f := id) hns
    have hvle : n.factorization p ≤ e :=
      (Nat.factorization_le_iff_dvd (hpos n hns).ne' hL).mpr hdiv p
    have hqne : L / n ≠ 0 := by
      intro h0
      have := Nat.div_mul_cancel hdiv
      rw [h0, zero_mul] at this
      exact hL this.symm
    have hp_q : p ∣ (L / n) := by
      rw [hp.dvd_iff_one_le_factorization hqne, Nat.factorization_div hdiv,
        Finsupp.tsub_apply]
      omega
    exact pow_dvd_pow_of_dvd hp_q 2
  have hp_rest : p ∣ ∑ n ∈ rest, (L / n) ^ 2 :=
    dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2_rest
  have hp_top : p ∣ ∑ n ∈ top, (L / n) ^ 2 := by
    rw [hsum_split] at hp_dvd_S
    exact (Nat.dvd_add_iff_left hp_rest).mpr hp_dvd_S
  have htop_notp : ∀ n ∈ top, ¬ p ∣ (L / n) := by
    intro n hnt
    obtain ⟨hns, hve⟩ := mem_filter.mp hnt
    have hdiv : n ∣ L := dvd_lcm (f := id) hns
    have hqne : L / n ≠ 0 := by
      intro h0
      have := Nat.div_mul_cancel hdiv
      rw [h0, zero_mul] at this
      exact hL this.symm
    rw [hp.dvd_iff_one_le_factorization hqne, Nat.factorization_div hdiv,
      Finsupp.tsub_apply, hve]
    omega
  have hcard2 := (odd_valuation_two_copy_law hx hpos heq hp hodd).2.1
  change 2 ≤ top.card at hcard2
  have hcard3 : 3 ≤ top.card := by
    let _ : Fact p.Prime := ⟨hp⟩
    have hmodp : (∑ n ∈ top, ((L / n : ℕ) : ZMod p) ^ 2) = 0 := by
      have hc := (ZMod.natCast_eq_zero_iff _ p).mpr hp_top
      push_cast at hc
      exact hc
    by_contra! hlt3
    have h2 : top.card = 2 := by omega
    obtain ⟨n₁, n₂, hne12, hn12⟩ := card_eq_two.mp h2
    have hmem₁ : n₁ ∈ top := by rw [hn12]; simp
    rw [hn12, sum_pair hne12] at hmodp
    have hz := (binary_anisotropic_mod_p h3 hmodp).1
    exact htop_notp n₁ hmem₁ ((ZMod.natCast_eq_zero_iff _ p).mp hz)
  have hprod_ne : (∏ n ∈ s, n) ≠ 0 :=
    prod_ne_zero_iff.mpr fun n hn => (hpos n hn).ne'
  have hdvd_prod : p ^ (3 * e) ∣ ∏ n ∈ s, n := by
    rw [hp.pow_dvd_iff_le_factorization hprod_ne,
      Nat.factorization_prod_apply (fun n hn => (hpos n hn).ne')]
    have hsub : top ⊆ s := filter_subset _ s
    have hle_sum : ∑ n ∈ top, n.factorization p ≤ ∑ n ∈ s, n.factorization p :=
      sum_le_sum_of_subset hsub
    have htop_sum : ∑ n ∈ top, n.factorization p = top.card * e := by
      calc ∑ n ∈ top, n.factorization p = ∑ _n ∈ top, e :=
            sum_congr rfl fun n hn => (mem_filter.mp hn).2
        _ = top.card * e := by simp
    rw [htop_sum] at hle_sum
    exact (Nat.mul_le_mul_right e hcard3).trans hle_sum
  have herase2 : ∀ u v : ℕ, p ^ e ∣ ((s.erase u).erase v).lcm id := by
    intro u v
    have hcard_er : 0 < ((top.erase u).erase v).card := by
      have h1 : top.card - 1 ≤ (top.erase u).card := pred_card_le_card_erase
      have h2 : (top.erase u).card - 1 ≤ ((top.erase u).erase v).card :=
        pred_card_le_card_erase
      omega
    obtain ⟨w, hw⟩ := card_pos.mp hcard_er
    have hw_uv : w ≠ v := (mem_erase.mp hw).1
    have hw_u : w ≠ u := (mem_erase.mp (mem_of_mem_erase hw)).1
    have hw_top : w ∈ top := mem_of_mem_erase (mem_of_mem_erase hw)
    obtain ⟨hw_s, hw_e⟩ := mem_filter.mp hw_top
    have hw_er2 : w ∈ (s.erase u).erase v :=
      mem_erase.mpr ⟨hw_uv, mem_erase.mpr ⟨hw_u, hw_s⟩⟩
    have hpe_w : p ^ e ∣ w := by
      rw [hp.pow_dvd_iff_le_factorization (hpos w hw_s).ne', hw_e]
    exact dvd_trans hpe_w (dvd_lcm (f := id) hw_er2)
  have hescal : e₀ < e → p ^ 2 ∣ ∑ n ∈ top, (L / n) ^ 2 := by
    intro hgt_e
    have hS2 : 2 ≤ S.factorization p := by
      change (x.den.factorization p + 1) / 2 < e at hgt_e
      omega
    have hp2_S : p ^ 2 ∣ S := (hp.pow_dvd_iff_le_factorization hS_ne).mpr hS2
    rw [hsum_split] at hp2_S
    exact (Nat.dvd_add_iff_left hp2_rest).mpr hp2_S
  exact ⟨⟨he₀_pos, he₀_le⟩, hcard3, hdvd_prod, herase2, hescal⟩

/-- Mod-9 `2 + 1` split rigidity whenever `Odd (x.den.factorization 3)` escalates
(`(x.den.factorization 3 + 1) / 2 < (s.lcm id).factorization 3`, as on `x = 1 / 6`)
and the top 3-adic tier has minimal size `3`. -/
theorem escalated_three_mod_nine_rigidity {x : ℚ} (hx : 0 < x) {s : Finset ℕ}
    (hpos : ∀ n ∈ s, 0 < n) (heq : x = ∑ n ∈ s, 1 / (n : ℚ) ^ 2)
    (hodd : Odd (x.den.factorization 3))
    (hescal : (x.den.factorization 3 + 1) / 2 < (s.lcm id).factorization 3)
    {n₁ n₂ n₃ : ℕ} (h12 : n₁ ≠ n₂) (h23 : n₂ ≠ n₃) (h13 : n₁ ≠ n₃)
    (htop : s.filter (fun n => n.factorization 3 = (s.lcm id).factorization 3) =
      {n₁, n₂, n₃}) :
    let L := s.lcm id
    let s₁ := ((L / n₁ : ℕ) : ZMod 9) ^ 2
    let s₂ := ((L / n₂ : ℕ) : ZMod 9) ^ 2
    let s₃ := ((L / n₃ : ℕ) : ZMod 9) ^ 2
    ¬ (s₁ = s₂ ∧ s₂ = s₃) ∧ ¬ (s₁ ≠ s₂ ∧ s₂ ≠ s₃ ∧ s₁ ≠ s₃) := by
  intro L s₁ s₂ s₃
  have hp2 :=
    (odd_inert_valuation_law hx hpos heq Nat.prime_three (by decide) hodd).2.2.2.2 hescal
  change 3 ^ 2 ∣ ∑ n ∈ s.filter (fun n => n.factorization 3 = L.factorization 3),
    (L / n) ^ 2 at hp2
  change s.filter (fun n => n.factorization 3 = L.factorization 3) = {n₁, n₂, n₃} at htop
  rw [htop] at hp2
  have hn1_not : n₁ ∉ ({n₂, n₃} : Finset ℕ) := by simp [h12, h13]
  have hn2_not : n₂ ∉ ({n₃} : Finset ℕ) := by simp [h23]
  rw [sum_insert hn1_not, sum_insert hn2_not, sum_singleton, ← add_assoc] at hp2
  have hsum9 : s₁ + s₂ + s₃ = 0 := by
    have hc : (((L / n₁) ^ 2 + (L / n₂) ^ 2 + (L / n₃) ^ 2 : ℕ) : ZMod 9) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 9).mpr hp2
    push_cast at hc
    exact hc
  have hL : L ≠ 0 := lcm_ne_zero_iff.mpr fun n hn => (hpos n hn).ne'
  have hunit_sq : ∀ idx ∈ ({n₁, n₂, n₃} : Finset ℕ),
      ((L / idx : ℕ) : ZMod 9) ^ 2 = 1 ∨
      ((L / idx : ℕ) : ZMod 9) ^ 2 = 4 ∨
      ((L / idx : ℕ) : ZMod 9) ^ 2 = 7 := by
    intro idx hmem
    rw [← htop] at hmem
    obtain ⟨hns, hve⟩ := mem_filter.mp hmem
    have hdiv : idx ∣ L := dvd_lcm (f := id) hns
    have hqne : L / idx ≠ 0 := by
      intro h0
      have := Nat.div_mul_cancel hdiv
      rw [h0, zero_mul] at this
      exact hL this.symm
    have hnot3 : ¬ 3 ∣ (L / idx) := by
      rw [Nat.prime_three.dvd_iff_one_le_factorization hqne,
        Nat.factorization_div hdiv, Finsupp.tsub_apply, hve]
      omega
    have hdec : ∀ r : Fin 9, r.val % 3 ≠ 0 →
        ((r.val : ZMod 9) ^ 2 = 1) ∨ ((r.val : ZMod 9) ^ 2 = 4) ∨
        ((r.val : ZMod 9) ^ 2 = 7) := by decide
    have hmod3 : ((L / idx) % 9) % 3 ≠ 0 := fun h0 => hnot3 (by omega)
    have hinst := hdec ⟨(L / idx) % 9, Nat.mod_lt _ (by decide)⟩ hmod3
    have hcast : (((L / idx) % 9 : ℕ) : ZMod 9) = ((L / idx : ℕ) : ZMod 9) :=
      ZMod.natCast_mod (L / idx) 9
    simpa [hcast] using hinst
  have hdec9 : ∀ a b c : ZMod 9,
      (a = 1 ∨ a = 4 ∨ a = 7) → (b = 1 ∨ b = 4 ∨ b = 7) → (c = 1 ∨ c = 4 ∨ c = 7) →
      a + b + c = 0 → ¬ (a = b ∧ b = c) ∧ ¬ (a ≠ b ∧ b ≠ c ∧ a ≠ c) := by decide
  exact hdec9 s₁ s₂ s₃
    (hunit_sq n₁ (by simp)) (hunit_sq n₂ (by simp)) (hunit_sq n₃ (by simp)) hsum9

/-- **Unconditional Early-Step Positivity for all Odd-Valuation Inert Rationals**:
Without assuming termination, every `x > 0` with `Odd (x.den.factorization p)` at
a prime `p ≡ 3 (mod 4)` has strictly positive (hence nonzero) remainders at steps `0`
and `1`, and any stopping step satisfies `2 ≤ t`. -/
theorem upstream_odd_inert_pos_zero_one {x : ℚ} (hx : 0 < x)
    {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) (hodd : Odd (x.den.factorization p)) :
    0 < greedyUnitFractionRem {d : ℕ | IsSquare d} x 0 ∧
      0 < greedyUnitFractionRem {d : ℕ | IsSquare d} x 1 ∧
      greedyUnitFractionRem {d : ℕ | IsSquare d} x 0 ≠ 0 ∧
      greedyUnitFractionRem {d : ℕ | IsSquare d} x 1 ≠ 0 ∧
      ∀ t : ℕ, greedyUnitFractionRem {d : ℕ | IsSquare d} x t = 0 → 2 ≤ t := by
  have hstop : ∀ t : ℕ, greedyUnitFractionRem {d : ℕ | IsSquare d} x t = 0 → 2 ≤ t := by
    intro t hhit
    obtain ⟨s, _, hpos, hcard, _, hsum, _⟩ := extract_upstream_trace hx hhit
    have htop3 := (odd_inert_valuation_law hx hpos hsum hp h3 hodd).2.1
    have hscard : 3 ≤ s.card := htop3.trans (card_filter_le _ _)
    omega
  have h0 : 0 < greedyUnitFractionRem {d : ℕ | IsSquare d} x 0 := by
    rcases (upstream_sq_rem_nonneg x 0).eq_or_lt with heq | hlt
    · exact (by have := hstop 0 heq.symm; omega : False).elim
    · exact hlt
  have h1 : 0 < greedyUnitFractionRem {d : ℕ | IsSquare d} x 1 := by
    rcases (upstream_sq_rem_nonneg x 1).eq_or_lt with heq | hlt
    · exact (by have := hstop 1 heq.symm; omega : False).elim
    · exact hlt
  exact ⟨h0, h1, h0.ne', h1.ne', hstop⟩

/-- **Universal All-Input Upstream 3-Root Top-Tier Theorem** (valid for *all* `x > 0`,
no upper bound on `x`): directly from `greedyUnitFractionRem {d | IsSquare d} x t = 0`,
extracts three strictly increasing chosen roots `n₁ < n₂ < n₃` in `s` attaining the
exact maximum `p`-adic valuation `e ≥ (x.den.factorization p + 1) / 2 ≥ 1`, forcing
`3 * p ^ e ≤ max s`. -/
theorem upstream_odd_inert_three_top_roots {x : ℚ} (hx : 0 < x)
    {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) (hodd : Odd (x.den.factorization p))
    {t : ℕ} (hhit : greedyUnitFractionRem {d : ℕ | IsSquare d} x t = 0) :
    ∃ (s : Finset ℕ) (hs : s.Nonempty) (n₁ n₂ n₃ : ℕ),
      s.card ≤ t + 1 ∧
      x = ∑ n ∈ s, 1 / (n : ℚ) ^ 2 ∧
      n₁ ∈ s ∧ n₂ ∈ s ∧ n₃ ∈ s ∧
      n₁ < n₂ ∧ n₂ < n₃ ∧
      1 ≤ (x.den.factorization p + 1) / 2 ∧
      (x.den.factorization p + 1) / 2 ≤ (s.lcm id).factorization p ∧
      n₁.factorization p = (s.lcm id).factorization p ∧
      n₂.factorization p = (s.lcm id).factorization p ∧
      n₃.factorization p = (s.lcm id).factorization p ∧
      3 * p ^ ((s.lcm id).factorization p) ≤ s.max' hs := by
  obtain ⟨s, hs, hpos, hcard, _, hsum, _⟩ := extract_upstream_trace hx hhit
  obtain ⟨⟨he₀_pos, he₀_le⟩, htop3, _, _, _⟩ :=
    odd_inert_valuation_law hx hpos hsum hp h3 hodd
  let e := (s.lcm id).factorization p
  let top := s.filter (fun n => n.factorization p = e)
  change 3 ≤ top.card at htop3
  obtain ⟨D, hsub, hsize⟩ := exists_subset_card_eq htop3
  let F := D.orderEmbOfFin hsize
  have hF_top (i : Fin 3) : F i ∈ top := hsub (D.orderEmbOfFin_mem hsize i)
  have hF_s (i : Fin 3) : F i ∈ s := (mem_filter.mp (hF_top i)).1
  have hF_val (i : Fin 3) : (F i).factorization p = e := (mem_filter.mp (hF_top i)).2
  have hlt01 : F 0 < F 1 := F.strictMono (show (0 : Fin 3) < 1 by decide)
  have hlt12 : F 1 < F 2 := F.strictMono (show (1 : Fin 3) < 2 by decide)
  have hdvd (i : Fin 3) : p ^ e ∣ F i := by
    rw [hp.pow_dvd_iff_le_factorization (hpos _ (hF_s i)).ne', hF_val i]
  obtain ⟨q₀, hq₀⟩ := hdvd 0
  obtain ⟨q₁, hq₁⟩ := hdvd 1
  obtain ⟨q₂, hq₂⟩ := hdvd 2
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hq₀_pos : 1 ≤ q₀ := by
    have := hpos _ (hF_s 0)
    rw [hq₀] at this
    nlinarith
  have hq₀_lt₁ : q₀ < q₁ := by nlinarith [hlt01, hq₀, hq₁]
  have hq₁_lt₂ : q₁ < q₂ := by nlinarith [hlt12, hq₁, hq₂]
  have h3pe_le : 3 * p ^ e ≤ s.max' hs := by
    have h3_le_q₂ : 3 ≤ q₂ := by omega
    have hle_F2 : 3 * p ^ e ≤ F 2 := by
      rw [hq₂]
      nlinarith
    exact hle_F2.trans (le_max' s (F 2) (hF_s 2))
  exact ⟨s, hs, F 0, F 1, F 2, hcard, hsum, hF_s 0, hF_s 1, hF_s 2,
    hlt01, hlt12, he₀_pos, he₀_le, hF_val 0, hF_val 1, hF_val 2, h3pe_le⟩

/-- **Razor-Sharp 4-Root (`3 ≤ t`) & 3-Step Unconditional Positivity Theorem**:
Whenever `1 / (p ^ e₀ - 1) ^ 2 < x` (`e₀ = (x.den.factorization p + 1) / 2`, which holds
for `x = 1 / p`, all `x > 1 / (p - 1) ^ 2`, and all `x ∈ [1, π²/6)`), the first greedy
root is strictly below `p ^ e₀`, forcing at least **4** roots (`3 ≤ t`) and unconditional
positivity `0 < greedyUnitFractionRem {d | IsSquare d} x 2`. -/
theorem upstream_odd_inert_pos_two {x : ℚ}
    {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) (hodd : Odd (x.den.factorization p))
    (hlarge : 1 / ((p ^ ((x.den.factorization p + 1) / 2) - 1 : ℕ) : ℚ) ^ 2 < x) :
    0 < greedyUnitFractionRem {d : ℕ | IsSquare d} x 0 ∧
      0 < greedyUnitFractionRem {d : ℕ | IsSquare d} x 1 ∧
      0 < greedyUnitFractionRem {d : ℕ | IsSquare d} x 2 ∧
      ∀ t : ℕ, greedyUnitFractionRem {d : ℕ | IsSquare d} x t = 0 → 3 ≤ t := by
  let e₀ := (x.den.factorization p + 1) / 2
  have hp3 : 3 ≤ p := by omega
  have he₀_pos : 1 ≤ e₀ := by
    obtain ⟨m, hm⟩ := hodd
    change 1 ≤ (x.den.factorization p + 1) / 2
    omega
  have hpe_ge3 : 3 ≤ p ^ e₀ := by
    calc 3 ≤ p ^ 1 := by simp [hp3]
      _ ≤ p ^ e₀ := Nat.pow_le_pow_right hp.pos he₀_pos
  have hx : 0 < x := lt_trans (by
    have : 0 < p ^ e₀ - 1 := by omega
    positivity) hlarge
  have hstop3 : ∀ t : ℕ, greedyUnitFractionRem {d : ℕ | IsSquare d} x t = 0 → 3 ≤ t := by
    intro t hhit
    obtain ⟨s, hs, hpos, hcard, _, hsum, hmin_inf⟩ := extract_upstream_trace hx hhit
    obtain ⟨⟨_, he₀_le⟩, htop3, _, _, _⟩ :=
      odd_inert_valuation_law hx hpos hsum hp h3 hodd
    let m₁ := s.min' hs
    have hm₁_le : m₁ ≤ p ^ e₀ - 1 := by
      have hcand : (p ^ e₀ - 1) ^ 2 ∈ {d : ℕ | IsSquare d ∧ 1 / x ≤ (d : ℚ)} := by
        refine ⟨⟨p ^ e₀ - 1, sq _⟩, ?_⟩
        rw [Nat.cast_pow]
        have hpos_c : (0 : ℚ) < ((p ^ e₀ - 1 : ℕ) : ℚ) ^ 2 := by
          have : 0 < p ^ e₀ - 1 := by omega
          positivity
        rw [div_le_iff₀ hx]
        have := (div_lt_iff₀ hpos_c).mp hlarge
        linarith
      have hle_sq : m₁ ^ 2 ≤ (p ^ e₀ - 1) ^ 2 := by
        rw [← hmin_inf]
        exact Nat.sInf_le hcand
      by_contra! hgt
      have := Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0)
      omega
    let e := (s.lcm id).factorization p
    let top := s.filter (fun n => n.factorization p = e)
    change 3 ≤ top.card at htop3
    have hm₁_not_top : m₁ ∉ top := by
      intro hmem
      obtain ⟨hms, hve⟩ := mem_filter.mp hmem
      have hdvd : p ^ e₀ ∣ m₁ := by
        rw [hp.pow_dvd_iff_le_factorization (hpos m₁ hms).ne', hve]
        exact he₀_le
      have hle := Nat.le_of_dvd (hpos m₁ hms) hdvd
      omega
    have hsub : insert m₁ top ⊆ s := by
      rw [insert_subset_iff]
      exact ⟨min'_mem s hs, filter_subset _ s⟩
    have hscard4 : 4 ≤ s.card := by
      have h4 : 4 ≤ (insert m₁ top).card := by
        rw [card_insert_of_notMem hm₁_not_top]
        omega
      exact h4.trans (card_le_card hsub)
    omega
  obtain ⟨h0, h1, _, _, _⟩ := upstream_odd_inert_pos_zero_one hx hp h3 hodd
  have h2 : 0 < greedyUnitFractionRem {d : ℕ | IsSquare d} x 2 := by
    rcases (upstream_sq_rem_nonneg x 2).eq_or_lt with heq | hlt
    · exact (by have := hstop3 2 heq.symm; omega : False).elim
    · exact hlt
  exact ⟨h0, h1, h2, hstop3⟩

lemma odd_natCast_sq_mod8 {u : ℕ} (hu : ¬ 2 ∣ u) : ((u : ZMod 8) ^ 2) = 1 := by
  have hdec : ∀ r : ZMod 8, (2 * r + 1) ^ 2 = 1 := by decide
  have heq : u = 2 * (u / 2) + 1 := by omega
  conv_lhs => rw [heq]
  push_cast
  exact hdec _

lemma natCast_sq_mod4 (u : ℕ) : ((u : ZMod 4) ^ 2) = if ¬ 2 ∣ u then 1 else 0 := by
  by_cases hd : 2 ∣ u
  · rw [if_neg (not_not.mpr hd)]
    obtain ⟨k, rfl⟩ := hd
    push_cast
    rw [mul_pow, show (2 : ZMod 4) ^ 2 = 0 by decide, zero_mul]
  · rw [if_pos hd]
    have hdec : ∀ r : ZMod 4, (2 * r + 1) ^ 2 = 1 := by decide
    have heq : u = 2 * (u / 2) + 1 := by omega
    conv_lhs => rw [heq]
    push_cast
    exact hdec _

/-- **Universal Even-Valuation Dyadic `7 (mod 8)` 4-Collision Law**:
For any positive rational `x = ∑ n ∈ s, 1 / n²` with `x.den.factorization 2 = 2 * e₂₀`
and `(x.num.natAbs : ZMod 8) * (ordCompl[2] x.den : ℕ) = 7`:
1. `4 ≤ s.card` unconditionally (even when `e₂₀ = 0`, where either `7 ≤ s.card` with all
   odd roots or `s` contains at least 4 even roots at its top 2-adic tier);
2. When `e₂₀ = 0` and `(s.lcm id).factorization 2 ≥ 1`, at least 4 roots in `s` are even;
3. When `1 ≤ e₂₀`, at least **4** distinct roots in `s` satisfy `2 ^ (e₂₀ - 1) ∣ n`
   (`2 ^ e₂₀ ∣ 2 * n`), `2 ^ (4 * e₂₀ - 1)` divides `∏ n ∈ s, n`, and after erasing any
   **three** roots `u, v, w`, `2 ^ (e₂₀ - 1)` divides `(((s.erase u).erase v).erase w).lcm id`. -/
theorem dyadic_seven_mod_eight_law {x : ℚ} (hx : 0 < x) {s : Finset ℕ}
    (hpos : ∀ n ∈ s, 0 < n) (heq : x = ∑ n ∈ s, 1 / (n : ℚ) ^ 2)
    {e₂₀ : ℕ} (heven : x.den.factorization 2 = 2 * e₂₀)
    (h7 : (x.num.natAbs : ZMod 8) * ((ordCompl[2] x.den : ℕ) : ZMod 8) = 7) :
    4 ≤ s.card ∧
      (e₂₀ = 0 → (7 ≤ s.card ∨ 4 ≤ (s.filter (fun n => 2 ∣ n)).card)) ∧
      (1 ≤ e₂₀ →
        4 ≤ (s.filter (fun n => 2 ^ (e₂₀ - 1) ∣ n)).card ∧
        2 ^ (4 * e₂₀ - 1) ∣ (∏ n ∈ s, n) ∧
        ∀ u v w : ℕ, 2 ^ (e₂₀ - 1) ∣ (((s.erase u).erase v).erase w).lcm id) := by
  let L := s.lcm id
  let e₂ := L.factorization 2
  have hL : L ≠ 0 := lcm_ne_zero_iff.mpr fun n hn => (hpos n hn).ne'
  have hclear := clear_rat_sum_squares hx hpos heq
  change x.den * (∑ n ∈ s, (L / n) ^ 2) = x.num.natAbs * L ^ 2 at hclear
  let S := ∑ n ∈ s, (L / n) ^ 2
  have ha_pos : 0 < x.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hx).ne'
  have hS_ne : S ≠ 0 := by
    intro h0
    have hrhs_ne : x.num.natAbs * L ^ 2 ≠ 0 := mul_ne_zero ha_pos.ne' (pow_ne_zero 2 hL)
    rw [show ∑ n ∈ s, (L / n) ^ 2 = 0 from h0, mul_zero] at hclear
    exact hrhs_ne hclear.symm
  have he₂₀_le : e₂₀ ≤ e₂ := by
    by_cases h0 : e₂₀ = 0
    · omega
    · have h2_den : 2 ∣ x.den := by
        rw [Nat.prime_two.dvd_iff_one_le_factorization x.den_pos.ne']
        omega
      have h2_not_num : ¬ 2 ∣ x.num.natAbs := by
        intro h2a
        have hgcd : 2 ∣ x.num.natAbs.gcd x.den := Nat.dvd_gcd h2a h2_den
        rw [x.reduced.gcd_eq_one] at hgcd
        exact Nat.prime_two.not_dvd_one hgcd
      have h1 := congrArg (fun z => z.factorization 2) hclear
      rw [Nat.factorization_mul x.den_pos.ne' hS_ne, Finsupp.add_apply,
        Nat.factorization_mul ha_pos.ne' (pow_ne_zero 2 hL), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd h2_not_num, zero_add,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, heven] at h1
      change 2 * e₂₀ + S.factorization 2 = 2 * e₂ at h1
      omega
  have hscale : ordCompl[2] x.den * S =
      x.num.natAbs * (ordCompl[2] L) ^ 2 * 2 ^ (2 * (e₂ - e₂₀)) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) (2 * e₂₀))
    have hden_split : 2 ^ (2 * e₂₀) * ordCompl[2] x.den = x.den := by
      calc 2 ^ (2 * e₂₀) * ordCompl[2] x.den
          = 2 ^ x.den.factorization 2 * ordCompl[2] x.den :=
            congrArg (fun z => 2 ^ z * ordCompl[2] x.den) heven.symm
        _ = x.den := Nat.ordProj_mul_ordCompl_eq_self x.den 2
    have hL_split : 2 ^ e₂ * ordCompl[2] L = L :=
      Nat.ordProj_mul_ordCompl_eq_self L 2
    calc 2 ^ (2 * e₂₀) * (ordCompl[2] x.den * S)
        = (2 ^ (2 * e₂₀) * ordCompl[2] x.den) * S := by ring
      _ = x.den * S := by rw [hden_split]
      _ = x.num.natAbs * L ^ 2 := hclear
      _ = x.num.natAbs * (2 ^ e₂ * ordCompl[2] L) ^ 2 := by
          conv_lhs => rw [← hL_split]
      _ = x.num.natAbs * (ordCompl[2] L) ^ 2 * 2 ^ (2 * e₂₀ + 2 * (e₂ - e₂₀)) := by
          have hexp : 2 * e₂ = 2 * e₂₀ + 2 * (e₂ - e₂₀) := by omega
          rw [mul_pow, ← pow_mul, mul_comm e₂ 2, hexp]
          ring
      _ = 2 ^ (2 * e₂₀) * (x.num.natAbs * (ordCompl[2] L) ^ 2 * 2 ^ (2 * (e₂ - e₂₀))) := by
          rw [pow_add]
          ring
  have hodd_b : ¬ 2 ∣ ordCompl[2] x.den := Nat.not_dvd_ordCompl Nat.prime_two x.den_pos.ne'
  have hodd_L : ¬ 2 ∣ ordCompl[2] L := Nat.not_dvd_ordCompl Nat.prime_two hL
  let top₂ := s.filter (fun n => n.factorization 2 = e₂)
  have htop₂_ne (he₂_pos : 1 ≤ e₂) : top₂.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hlcm_dvd : L ∣ 2 ^ (e₂ - 1) * ordCompl[2] L := by
      apply Finset.lcm_dvd
      intro n hns
      have hvne : n.factorization 2 ≠ e₂ := fun he' => by
        have : n ∈ top₂ := mem_filter.mpr ⟨hns, he'⟩
        rw [hemp] at this
        exact notMem_empty n this
      have hdiv : n ∣ L := dvd_lcm (f := id) hns
      have hvle : n.factorization 2 ≤ e₂ :=
        (Nat.factorization_le_iff_dvd (hpos n hns).ne' hL).mpr hdiv 2
      have h2part : 2 ^ n.factorization 2 ∣ 2 ^ (e₂ - 1) :=
        Nat.pow_dvd_pow 2 (by omega)
      have hcopart : ordCompl[2] n ∣ ordCompl[2] L :=
        Nat.ordCompl_dvd_ordCompl_of_dvd hdiv 2
      rw [← Nat.ordProj_mul_ordCompl_eq_self n 2]
      exact mul_dvd_mul h2part hcopart
    have hL_eq : 2 ^ e₂ * ordCompl[2] L = L := Nat.ordProj_mul_ordCompl_eq_self L 2
    have hord_pos : 0 < ordCompl[2] L := Nat.ordCompl_pos 2 hL
    have hle : 2 ^ e₂ * ordCompl[2] L ≤ 2 ^ (e₂ - 1) * ordCompl[2] L := by
      rw [hL_eq]
      exact Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) _) hord_pos) hlcm_dvd
    have hlt : 2 ^ (e₂ - 1) < 2 ^ e₂ :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    nlinarith
  have hS_mod4_top : ((S : ℕ) : ZMod 4) = (top₂.card : ZMod 4) := by
    change ((∑ n ∈ s, (L / n) ^ 2 : ℕ) : ZMod 4) = _
    rw [Nat.cast_sum]
    simp_rw [Nat.cast_pow, natCast_sq_mod4]
    have hiff : ∀ n ∈ s, (¬ 2 ∣ (L / n)) ↔ n ∈ top₂ := by
      intro n hns
      have hdiv : n ∣ L := dvd_lcm (f := id) hns
      have hvle : n.factorization 2 ≤ e₂ :=
        (Nat.factorization_le_iff_dvd (hpos n hns).ne' hL).mpr hdiv 2
      have hqne : L / n ≠ 0 := by
        intro h0
        have := Nat.div_mul_cancel hdiv
        rw [h0, zero_mul] at this
        exact hL this.symm
      rw [mem_filter, and_iff_right hns,
        Nat.prime_two.dvd_iff_one_le_factorization hqne,
        Nat.factorization_div hdiv, Finsupp.tsub_apply]
      omega
    calc ∑ x ∈ s, (if ¬ 2 ∣ L / x then (1 : ZMod 4) else 0)
        = ∑ x ∈ s, (if x ∈ top₂ then (1 : ZMod 4) else 0) :=
          sum_congr rfl fun n hns => by simp [hiff n hns]
      _ = ∑ _x ∈ s.filter (fun x => x ∈ top₂), (1 : ZMod 4) := by rw [← sum_filter]
      _ = (top₂.card : ZMod 4) := by
          have hf : s.filter (fun x => x ∈ top₂) = top₂ := by
            ext x
            simp only [mem_filter, and_iff_right_iff_imp]
            exact fun hx => (mem_filter.mp hx).1
          rw [hf]
          simp
  have htop_card_gt_escal (hlt : e₂₀ < e₂) : 4 ≤ top₂.card := by
    have he₂_pos : 1 ≤ e₂ := by omega
    have hmod4 := congrArg (Nat.cast : ℕ → ZMod 4) hscale
    obtain ⟨k, hk⟩ : ∃ k, 2 * (e₂ - e₂₀) = 2 + k := ⟨2 * (e₂ - e₂₀) - 2, by omega⟩
    rw [hk, pow_add] at hmod4
    push_cast at hmod4
    rw [show (4 : ZMod 4) = 0 by decide, zero_mul, mul_zero] at hmod4
    have hbu4 : (((ordCompl[2] x.den : ℕ) : ZMod 4) ^ 2) = 1 := by
      rw [natCast_sq_mod4, if_pos hodd_b]
    have hS4 : ((S : ℕ) : ZMod 4) = 0 := by
      calc ((S : ℕ) : ZMod 4)
          = (((ordCompl[2] x.den : ℕ) : ZMod 4) ^ 2) * ((S : ℕ) : ZMod 4) := by
            rw [hbu4, one_mul]
        _ = ((ordCompl[2] x.den : ℕ) : ZMod 4) *
              (((ordCompl[2] x.den : ℕ) : ZMod 4) * ((S : ℕ) : ZMod 4)) := by ring
        _ = 0 := by rw [hmod4, mul_zero]
    rw [hS_mod4_top] at hS4
    have hdvd4 : 4 ∣ top₂.card := (ZMod.natCast_eq_zero_iff _ 4).mp hS4
    have hpos_c : 0 < top₂.card := (htop₂_ne he₂_pos).card_pos
    omega
  have hS_mod8_eq (heq_e : e₂ = e₂₀) : ((S : ℕ) : ZMod 8) = 7 := by
    have hmod8 := congrArg (Nat.cast : ℕ → ZMod 8) hscale
    rw [heq_e, Nat.sub_self, mul_zero, pow_zero, mul_one] at hmod8
    push_cast at hmod8
    rw [odd_natCast_sq_mod8 hodd_L, mul_one] at hmod8
    calc ((S : ℕ) : ZMod 8)
        = (((ordCompl[2] x.den : ℕ) : ZMod 8) ^ 2) * ((S : ℕ) : ZMod 8) := by
          rw [odd_natCast_sq_mod8 hodd_b, one_mul]
      _ = ((ordCompl[2] x.den : ℕ) : ZMod 8) *
            (((ordCompl[2] x.den : ℕ) : ZMod 8) * ((S : ℕ) : ZMod 8)) := by ring
      _ = ((ordCompl[2] x.den : ℕ) : ZMod 8) * (x.num.natAbs : ZMod 8) := by rw [hmod8]
      _ = 7 := by rw [mul_comm, h7]
  have he₂₀_zero_case (h0 : e₂₀ = 0) :
      7 ≤ s.card ∨ 4 ≤ (s.filter (fun n => 2 ∣ n)).card := by
    rcases he₂₀_le.eq_or_lt with heq_e | hlt_e
    · left
      have he₂0 : e₂ = 0 := by omega
      have hS8 := hS_mod8_eq heq_e.symm
      have hall_odd : ((S : ℕ) : ZMod 8) = (s.card : ZMod 8) := by
        change ((∑ n ∈ s, (L / n) ^ 2 : ℕ) : ZMod 8) = _
        rw [Nat.cast_sum]
        have hterm : ∀ n ∈ s, (((L / n : ℕ) : ZMod 8) ^ 2) = 1 := by
          intro n hns
          apply odd_natCast_sq_mod8
          intro h2q
          have hdiv : n ∣ L := dvd_lcm (f := id) hns
          have h2L : 2 ∣ L := dvd_trans h2q ⟨n, (Nat.div_mul_cancel hdiv).symm⟩
          have : 1 ≤ e₂ := (Nat.prime_two.dvd_iff_one_le_factorization hL).mp h2L
          omega
        calc ∑ n ∈ s, (((L / n) ^ 2 : ℕ) : ZMod 8)
            = ∑ n ∈ s, (((L / n : ℕ) : ZMod 8) ^ 2) := by simp
          _ = ∑ _n ∈ s, (1 : ZMod 8) := sum_congr rfl hterm
          _ = (s.card : ZMod 8) := by simp
      rw [hall_odd] at hS8
      have hmod8_c : (s.card + 1) % 8 = 0 := by
        have hc : ((s.card + 1 : ℕ) : ZMod 8) = 0 := by
          push_cast
          rw [hS8]
          decide
        exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 8).mp hc)
      omega
    · right
      have h4 := htop_card_gt_escal hlt_e
      have hsub : top₂ ⊆ s.filter (fun n => 2 ∣ n) := by
        intro n hn
        obtain ⟨hns, hve⟩ := mem_filter.mp hn
        refine mem_filter.mpr ⟨hns, ?_⟩
        rw [Nat.prime_two.dvd_iff_one_le_factorization (hpos n hns).ne']
        omega
      exact h4.trans (card_le_card hsub)
  have he₂₀_pos_case (h1 : 1 ≤ e₂₀) :
      4 ≤ (s.filter (fun n => 2 ^ (e₂₀ - 1) ∣ n)).card ∧
        2 ^ (4 * e₂₀ - 1) ∣ (∏ n ∈ s, n) ∧
        ∀ u v w : ℕ, 2 ^ (e₂₀ - 1) ∣ (((s.erase u).erase v).erase w).lcm id := by
    let tier := s.filter (fun n => 2 ^ (e₂₀ - 1) ∣ n)
    have hprod_ne : (∏ n ∈ s, n) ≠ 0 :=
      prod_ne_zero_iff.mpr fun n hn => (hpos n hn).ne'
    have hmain : 4 ≤ tier.card ∧ 4 * e₂₀ - 1 ≤ (∏ n ∈ s, n).factorization 2 := by
      rcases he₂₀_le.eq_or_lt with heq_e | hlt_e
      · have he₂_eq : e₂ = e₂₀ := heq_e.symm
        have hS8 := hS_mod8_eq he₂_eq
        let sub₂ := s.filter (fun n => n.factorization 2 = e₂ - 1)
        have hdisj_ts : Disjoint top₂ sub₂ := by
          rw [disjoint_filter]
          intro _ _ ha hb
          omega
        have hmod8_sum : ((S : ℕ) : ZMod 8) =
            (top₂.card : ZMod 8) + 4 * (sub₂.card : ZMod 8) := by
          change ((∑ n ∈ s, (L / n) ^ 2 : ℕ) : ZMod 8) = _
          rw [Nat.cast_sum]
          have hterm : ∀ n ∈ s, (((L / n) ^ 2 : ℕ) : ZMod 8) =
              (if n ∈ top₂ then 1 else 0) + (if n ∈ sub₂ then 4 else 0) := by
            intro n hns
            have hdiv : n ∣ L := dvd_lcm (f := id) hns
            have hvle : n.factorization 2 ≤ e₂ :=
              (Nat.factorization_le_iff_dvd (hpos n hns).ne' hL).mpr hdiv 2
            have hqne : L / n ≠ 0 := by
              intro h0
              have := Nat.div_mul_cancel hdiv
              rw [h0, zero_mul] at this
              exact hL this.symm
            by_cases ht : n.factorization 2 = e₂
            · have hnt : n ∈ top₂ := mem_filter.mpr ⟨hns, ht⟩
              have hnsb : n ∉ sub₂ := fun h => by
                have := (mem_filter.mp h).2; omega
              rw [if_pos hnt, if_neg hnsb, add_zero, Nat.cast_pow]
              apply odd_natCast_sq_mod8
              rw [Nat.prime_two.dvd_iff_one_le_factorization hqne,
                Nat.factorization_div hdiv, Finsupp.tsub_apply, ht]
              omega
            · have hnt : n ∉ top₂ := fun h => ht (mem_filter.mp h).2
              rw [if_neg hnt, zero_add]
              by_cases hsb : n.factorization 2 = e₂ - 1
              · have hnsb : n ∈ sub₂ := mem_filter.mpr ⟨hns, hsb⟩
                rw [if_pos hnsb, Nat.cast_pow]
                have hval1 : (L / n).factorization 2 = 1 := by
                  rw [Nat.factorization_div hdiv, Finsupp.tsub_apply, hsb]
                  omega
                have hsplit_q : 2 * ordCompl[2] (L / n) = L / n := by
                  calc 2 * ordCompl[2] (L / n)
                      = 2 ^ 1 * ordCompl[2] (L / n) := by rw [pow_one]
                    _ = 2 ^ (L / n).factorization 2 * ordCompl[2] (L / n) :=
                        congrArg (fun z => 2 ^ z * ordCompl[2] (L / n)) hval1.symm
                    _ = L / n := Nat.ordProj_mul_ordCompl_eq_self (L / n) 2
                rw [← hsplit_q, Nat.cast_mul, mul_pow,
                  odd_natCast_sq_mod8 (Nat.not_dvd_ordCompl Nat.prime_two hqne)]
                decide
              · have hnsb : n ∉ sub₂ := fun h => hsb (mem_filter.mp h).2
                rw [if_neg hnsb, Nat.cast_pow]
                have hdvd4 : 2 ^ 2 ∣ (L / n) := by
                  rw [Nat.prime_two.pow_dvd_iff_le_factorization hqne,
                    Nat.factorization_div hdiv, Finsupp.tsub_apply]
                  omega
                obtain ⟨k, hk⟩ := hdvd4
                rw [hk]
                push_cast
                rw [mul_pow, show (4 : ZMod 8) ^ 2 = 0 by decide, zero_mul]
          rw [sum_congr rfl hterm, sum_add_distrib]
          have h1' : (∑ x ∈ s, if x ∈ top₂ then (1 : ZMod 8) else 0) = (top₂.card : ZMod 8) := by
            rw [← sum_filter]
            have hf : s.filter (fun x => x ∈ top₂) = top₂ := by
              ext x; simp only [mem_filter, and_iff_right_iff_imp]
              exact fun hx => (mem_filter.mp hx).1
            rw [hf]; simp
          have h2' : (∑ x ∈ s, if x ∈ sub₂ then (4 : ZMod 8) else 0) =
              4 * (sub₂.card : ZMod 8) := by
            rw [← sum_filter]
            have hf : s.filter (fun x => x ∈ sub₂) = sub₂ := by
              ext x; simp only [mem_filter, and_iff_right_iff_imp]
              exact fun hx => (mem_filter.mp hx).1
            rw [hf]; simp [mul_comm]
          rw [h1', h2']
        rw [hS8] at hmod8_sum
        have hnat_mod8 : (top₂.card + 4 * sub₂.card + 1) % 8 = 0 := by
          have hc : ((top₂.card + 4 * sub₂.card + 1 : ℕ) : ZMod 8) = 0 := by
            push_cast
            rw [← hmod8_sum]
            decide
          exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 8).mp hc)
        have hcases : 7 ≤ top₂.card ∨ (top₂.card = 3 ∧ 1 ≤ sub₂.card) := by omega
        have hunion_sub : top₂ ∪ sub₂ ⊆ tier := by
          intro n hn
          rcases mem_union.mp hn with ht | hsb
          · obtain ⟨hns, hve⟩ := mem_filter.mp ht
            refine mem_filter.mpr ⟨hns, ?_⟩
            rw [Nat.prime_two.pow_dvd_iff_le_factorization (hpos n hns).ne']
            omega
          · obtain ⟨hns, hve⟩ := mem_filter.mp hsb
            refine mem_filter.mpr ⟨hns, ?_⟩
            rw [Nat.prime_two.pow_dvd_iff_le_factorization (hpos n hns).ne']
            omega
        have htier4 : 4 ≤ tier.card := by
          have hcu : top₂.card + sub₂.card ≤ tier.card := by
            rw [← card_union_of_disjoint hdisj_ts]
            exact card_le_card hunion_sub
          omega
        have hval_prod : 4 * e₂₀ - 1 ≤ (∏ n ∈ s, n).factorization 2 := by
          rw [Nat.factorization_prod_apply (fun n hn => (hpos n hn).ne')]
          have hsub_s : top₂ ∪ sub₂ ⊆ s :=
            hunion_sub.trans (filter_subset _ s)
          have hsum_ge := sum_le_sum_of_subset hsub_s (f := fun n => n.factorization 2)
          rw [sum_union hdisj_ts] at hsum_ge
          have hst : ∑ n ∈ top₂, n.factorization 2 = top₂.card * e₂ := by
            calc ∑ n ∈ top₂, n.factorization 2 = ∑ _n ∈ top₂, e₂ :=
                  sum_congr rfl fun n hn => (mem_filter.mp hn).2
              _ = top₂.card * e₂ := by simp
          have hss : ∑ n ∈ sub₂, n.factorization 2 = sub₂.card * (e₂ - 1) := by
            calc ∑ n ∈ sub₂, n.factorization 2 = ∑ _n ∈ sub₂, (e₂ - 1) :=
                  sum_congr rfl fun n hn => (mem_filter.mp hn).2
              _ = sub₂.card * (e₂ - 1) := by simp
          rw [hst, hss, he₂_eq] at hsum_ge
          rcases hcases with h7c | ⟨h3c, h1s⟩
          · have h7e : 7 * e₂₀ ≤ top₂.card * e₂₀ := Nat.mul_le_mul_right e₂₀ h7c
            omega
          · rw [h3c] at hsum_ge
            have h1e : 1 * (e₂₀ - 1) ≤ sub₂.card * (e₂₀ - 1) :=
              Nat.mul_le_mul_right (e₂₀ - 1) h1s
            omega
        exact ⟨htier4, hval_prod⟩
      · have h4top := htop_card_gt_escal hlt_e
        have hsub_tier : top₂ ⊆ tier := by
          intro n hn
          obtain ⟨hns, hve⟩ := mem_filter.mp hn
          refine mem_filter.mpr ⟨hns, ?_⟩
          rw [Nat.prime_two.pow_dvd_iff_le_factorization (hpos n hns).ne']
          omega
        have htier4 : 4 ≤ tier.card := h4top.trans (card_le_card hsub_tier)
        have hval_prod : 4 * e₂₀ - 1 ≤ (∏ n ∈ s, n).factorization 2 := by
          rw [Nat.factorization_prod_apply (fun n hn => (hpos n hn).ne')]
          have hsum_ge :=
            sum_le_sum_of_subset (filter_subset _ s : top₂ ⊆ s)
              (f := fun n => n.factorization 2)
          have hst : ∑ n ∈ top₂, n.factorization 2 = top₂.card * e₂ := by
            calc ∑ n ∈ top₂, n.factorization 2 = ∑ _n ∈ top₂, e₂ :=
                  sum_congr rfl fun n hn => (mem_filter.mp hn).2
              _ = top₂.card * e₂ := by simp
          rw [hst] at hsum_ge
          have h4e : 4 * e₂ ≤ top₂.card * e₂ := Nat.mul_le_mul_right e₂ h4top
          omega
        exact ⟨htier4, hval_prod⟩
    have hdvd_p : 2 ^ (4 * e₂₀ - 1) ∣ ∏ n ∈ s, n :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hprod_ne).mpr hmain.2
    have her3 : ∀ u v w : ℕ, 2 ^ (e₂₀ - 1) ∣ (((s.erase u).erase v).erase w).lcm id := by
      intro u v w
      have hcard_er : 0 < (((tier.erase u).erase v).erase w).card := by
        have h1' : tier.card - 1 ≤ (tier.erase u).card := pred_card_le_card_erase
        have h2' : (tier.erase u).card - 1 ≤ ((tier.erase u).erase v).card :=
          pred_card_le_card_erase
        have h3' : ((tier.erase u).erase v).card - 1 ≤
            (((tier.erase u).erase v).erase w).card := pred_card_le_card_erase
        have ht4 := hmain.1
        omega
      obtain ⟨z, hz⟩ := card_pos.mp hcard_er
      have hz_w : z ≠ w := (mem_erase.mp hz).1
      have hz_v : z ≠ v := (mem_erase.mp (mem_of_mem_erase hz)).1
      have hz_u : z ≠ u := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hz))).1
      have hz_tier : z ∈ tier :=
        mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hz))
      obtain ⟨hz_s, hz_dvd⟩ := mem_filter.mp hz_tier
      have hz_er3 : z ∈ ((s.erase u).erase v).erase w :=
        mem_erase.mpr ⟨hz_w, mem_erase.mpr ⟨hz_v, mem_erase.mpr ⟨hz_u, hz_s⟩⟩⟩
      exact dvd_trans hz_dvd (dvd_lcm (f := id) hz_er3)
    exact ⟨hmain.1, hdvd_p, her3⟩
  have hcard4 : 4 ≤ s.card := by
    by_cases h0 : e₂₀ = 0
    · rcases he₂₀_zero_case h0 with h7c | h4c
      · omega
      · exact h4c.trans (card_filter_le _ _)
    · exact (he₂₀_pos_case (by omega)).1.trans (card_filter_le _ _)
  exact ⟨hcard4, he₂₀_zero_case, he₂₀_pos_case⟩

/-- **Unconditional 3-Step Positivity (`3 ≤ t`) for All Even-Valuation Dyadic `7 mod 8`
Rationals** (with *zero* size threshold on `x`, covering e.g. `1 / 7`, `1 / 15`, `1 / 23`,
`1 / 7 ^ 99`, `1 / (4 ^ k * 7)`). -/
theorem upstream_dyadic_seven_pos_two {x : ℚ} (hx : 0 < x)
    {e₂₀ : ℕ} (heven : x.den.factorization 2 = 2 * e₂₀)
    (h7 : (x.num.natAbs : ZMod 8) * ((ordCompl[2] x.den : ℕ) : ZMod 8) = 7) :
    0 < greedyUnitFractionRem {d : ℕ | IsSquare d} x 0 ∧
      0 < greedyUnitFractionRem {d : ℕ | IsSquare d} x 1 ∧
      0 < greedyUnitFractionRem {d : ℕ | IsSquare d} x 2 ∧
      ∀ t : ℕ, greedyUnitFractionRem {d | IsSquare d} x t = 0 → 3 ≤ t := by
  have hstop3 : ∀ t : ℕ, greedyUnitFractionRem {d : ℕ | IsSquare d} x t = 0 → 3 ≤ t := by
    intro t hhit
    obtain ⟨s, _, hpos, hcard, _, hsum, _⟩ := extract_upstream_trace hx hhit
    have h4 := (dyadic_seven_mod_eight_law hx hpos hsum heven h7).1
    omega
  have hpos_step : ∀ r : ℕ, r < 3 → 0 < greedyUnitFractionRem {d | IsSquare d} x r := by
    intro r hr
    rcases (upstream_sq_rem_nonneg x r).eq_or_lt with heq | hlt
    · exact (by have := hstop3 r heq.symm; omega : False).elim
    · exact hlt
  exact ⟨hpos_step 0 (by decide), hpos_step 1 (by decide), hpos_step 2 (by decide), hstop3⟩

/-- **Unconditional 4-Step Positivity (`4 ≤ t`, `0 < rem 3`) for Odd-Denominator `7 mod 8`
Rationals with Odd First Root** (covering `x = 1 / 7`, `1 / 23`, `1 / 47`, `1 / 71`, etc.). -/
theorem upstream_odd_seven_pos_three {x : ℚ}
    (hodd_den : Odd x.den)
    (h7 : (x.num.natAbs : ZMod 8) * (x.den : ZMod 8) = 7)
    {k : ℕ} (hk : 0 < k)
    (hlo : 1 / ((2 * k + 1 : ℕ) : ℚ) ^ 2 ≤ x)
    (hhi : x < 1 / ((2 * k : ℕ) : ℚ) ^ 2) :
    0 < greedyUnitFractionRem {d : ℕ | IsSquare d} x 3 ∧
      ∀ t : ℕ, greedyUnitFractionRem {d : ℕ | IsSquare d} x t = 0 → 4 ≤ t := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hlo
  have hnot2 : ¬ 2 ∣ x.den := by
    obtain ⟨m, hm⟩ := hodd_den
    omega
  have heven0 : x.den.factorization 2 = 2 * 0 :=
    Nat.factorization_eq_zero_of_not_dvd hnot2
  have hord_eq : ordCompl[2] x.den = x.den := by
    have hz : x.den.factorization 2 = 0 := by omega
    calc ordCompl[2] x.den
        = 2 ^ 0 * ordCompl[2] x.den := by rw [pow_zero, one_mul]
      _ = 2 ^ x.den.factorization 2 * ordCompl[2] x.den :=
          congrArg (fun z => 2 ^ z * ordCompl[2] x.den) hz.symm
      _ = x.den := Nat.ordProj_mul_ordCompl_eq_self x.den 2
  have h7' : (x.num.natAbs : ZMod 8) * ((ordCompl[2] x.den : ℕ) : ZMod 8) = 7 := by
    rw [hord_eq]
    exact h7
  have hstop4 : ∀ t : ℕ, greedyUnitFractionRem {d : ℕ | IsSquare d} x t = 0 → 4 ≤ t := by
    intro t hhit
    obtain ⟨s, hs, hpos, hcard, _, hsum, hmin_inf⟩ := extract_upstream_trace hx hhit
    have hdy := (dyadic_seven_mod_eight_law hx hpos hsum heven0 h7').2.1 rfl
    rcases hdy with h7c | h4even
    · omega
    · let m₁ := s.min' hs
      have hm₁_le : m₁ ≤ 2 * k + 1 := by
        have hcand : (2 * k + 1) ^ 2 ∈ {d : ℕ | IsSquare d ∧ 1 / x ≤ (d : ℚ)} := by
          refine ⟨⟨2 * k + 1, sq _⟩, ?_⟩
          rw [Nat.cast_pow]
          have hc_pos : (0 : ℚ) < ((2 * k + 1 : ℕ) : ℚ) ^ 2 := by positivity
          rw [div_le_iff₀ hx]
          have := (div_le_iff₀ hc_pos).mp hlo
          linarith
        have hle_sq : m₁ ^ 2 ≤ (2 * k + 1) ^ 2 := by
          rw [← hmin_inf]
          exact Nat.sInf_le hcand
        by_contra! hgt
        have := Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0)
        omega
      have hm₁_gt : 2 * k < m₁ := by
        have hm₁_mem : m₁ ^ 2 ∈ {d : ℕ | IsSquare d ∧ 1 / x ≤ (d : ℚ)} := by
          rw [← hmin_inf]
          exact Nat.sInf_mem ⟨(2 * k + 1) ^ 2, ⟨2 * k + 1, sq _⟩, by
            rw [Nat.cast_pow, div_le_iff₀ hx]
            have hc_pos : (0 : ℚ) < ((2 * k + 1 : ℕ) : ℚ) ^ 2 := by positivity
            have := (div_le_iff₀ hc_pos).mp hlo
            linarith⟩
        have hge_m₁ : 1 / x ≤ ((m₁ ^ 2 : ℕ) : ℚ) := hm₁_mem.2
        have hgt_2k : ((2 * k : ℕ) : ℚ) ^ 2 < 1 / x := by
          have h2k_pos : (0 : ℚ) < ((2 * k : ℕ) : ℚ) ^ 2 := by positivity
          rw [lt_div_iff₀ hx]
          have := (lt_div_iff₀ h2k_pos).mp hhi
          linarith
        have hnat_lt : (2 * k) ^ 2 < m₁ ^ 2 := by
          have hq : ((2 * k : ℕ) : ℚ) ^ 2 < ((m₁ : ℕ) : ℚ) ^ 2 := by
            simpa using lt_of_lt_of_le hgt_2k hge_m₁
          exact_mod_cast hq
        by_contra! hle
        have := Nat.pow_le_pow_left hle 2
        omega
      have hm₁_eq : m₁ = 2 * k + 1 := by omega
      let evens := s.filter (fun n => 2 ∣ n)
      change 4 ≤ evens.card at h4even
      have hm₁_not_even : m₁ ∉ evens := by
        intro hmem
        have hd2 : 2 ∣ m₁ := (mem_filter.mp hmem).2
        omega
      have hsub : insert m₁ evens ⊆ s := by
        rw [insert_subset_iff]
        exact ⟨min'_mem s hs, filter_subset _ s⟩
      have h5 : 5 ≤ s.card := by
        have h5' : 5 ≤ (insert m₁ evens).card := by
          rw [card_insert_of_notMem hm₁_not_even]
          omega
        exact h5'.trans (card_le_card hsub)
      omega
  have h3 : 0 < greedyUnitFractionRem {d : ℕ | IsSquare d} x 3 := by
    rcases (upstream_sq_rem_nonneg x 3).eq_or_lt with heq | hlt
    · exact (by have := hstop4 3 heq.symm; omega : False).elim
    · exact hlt
  exact ⟨h3, hstop4⟩

/-- Simultaneous base-debt modulus across all inert primes `p ≡ 3 (mod 4)` dividing
`b` to an odd power: `∏ p ^ ((v_p(b) + 1) / 2)`. -/
def inertBaseDebt (b : ℕ) : ℕ :=
  ∏ p ∈ b.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (b.factorization p)),
    p ^ ((b.factorization p + 1) / 2)

lemma inertBaseDebt_pos (b : ℕ) : 0 < inertBaseDebt b := by
  unfold inertBaseDebt
  apply prod_pos
  intro p hp
  have hprime : p.Prime := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
  exact pow_pos hprime.pos _

lemma inertBaseDebt_odd (b : ℕ) : ¬ 2 ∣ inertBaseDebt b := by
  unfold inertBaseDebt
  intro h2
  obtain ⟨p, hp_mem, hp_dvd⟩ :=
    Prime.exists_mem_finset_dvd Nat.prime_two.prime h2
  obtain ⟨hp_pf, hmod3, _⟩ := mem_filter.mp hp_mem
  have hprime : p.Prime := (Nat.mem_primeFactors.mp hp_pf).1
  have h2_eq_p : 2 = p :=
    (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp
      (Nat.prime_two.dvd_of_dvd_pow hp_dvd)
  omega

lemma inertBaseDebt_factorization {b p : ℕ} (hp : p.Prime) :
    (inertBaseDebt b).factorization p =
      if p % 4 = 3 ∧ Odd (b.factorization p) then (b.factorization p + 1) / 2 else 0 := by
  unfold inertBaseDebt
  let P := b.primeFactors.filter (fun q => q % 4 = 3 ∧ Odd (b.factorization q))
  have hne : ∀ q ∈ P, q ^ ((b.factorization q + 1) / 2) ≠ 0 := by
    intro q hq
    have hqp : q.Prime := (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1
    exact pow_ne_zero _ hqp.ne_zero
  rw [Nat.factorization_prod_apply hne]
  by_cases hcond : p % 4 = 3 ∧ Odd (b.factorization p)
  · rw [if_pos hcond]
    have hb_ne : b ≠ 0 := by
      intro h0
      subst h0
      obtain ⟨_, hodd0⟩ := hcond
      simp at hodd0
    have hp_mem : p ∈ P := by
      refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, ?_, hb_ne⟩, hcond⟩
      rw [hp.dvd_iff_one_le_factorization hb_ne]
      obtain ⟨m, hm⟩ := hcond.2
      omega
    rw [← add_sum_erase _ _ hp_mem]
    have hrest : ∑ q ∈ P.erase p,
        (q ^ ((b.factorization q + 1) / 2)).factorization p = 0 := by
      apply sum_eq_zero
      intro q hq
      have hqp : q.Prime :=
        (Nat.mem_primeFactors.mp (mem_filter.mp (mem_of_mem_erase hq)).1).1
      have hqne : q ≠ p := (mem_erase.mp hq).1
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdvd
      exact hqne ((Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hdvd)).symm
    rw [hrest, add_zero, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      hp.factorization_self, mul_one]
  · rw [if_neg hcond]
    apply sum_eq_zero
    intro q hq
    have hqp : q.Prime := (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1
    have hqne : q ≠ p := fun h => hcond (h ▸ (mem_filter.mp hq).2)
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdvd
    exact hqne ((Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hdvd)).symm

/-- Unified odd-valuation product debt across *all* primes dividing `b` to an odd power
(charging multiplicity `3` at inert primes `p ≡ 3 (mod 4)` and `2` at `p = 2` and
split primes `p ≡ 1 (mod 4)`). -/
def fullOddValProductDebt (b : ℕ) : ℕ :=
  ∏ p ∈ b.primeFactors.filter (fun p => Odd (b.factorization p)),
    p ^ ((if p % 4 = 3 then 3 else 2) * ((b.factorization p + 1) / 2))

lemma fullOddValProductDebt_pos (b : ℕ) : 0 < fullOddValProductDebt b := by
  unfold fullOddValProductDebt
  apply prod_pos
  intro p hp
  have hprime : p.Prime := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
  exact pow_pos hprime.pos _

lemma fullOddValProductDebt_factorization {b p : ℕ} (hp : p.Prime) :
    (fullOddValProductDebt b).factorization p =
      if Odd (b.factorization p) then
        (if p % 4 = 3 then 3 else 2) * ((b.factorization p + 1) / 2)
      else 0 := by
  unfold fullOddValProductDebt
  let P := b.primeFactors.filter (fun q => Odd (b.factorization q))
  have hne : ∀ q ∈ P,
      q ^ ((if q % 4 = 3 then 3 else 2) * ((b.factorization q + 1) / 2)) ≠ 0 := by
    intro q hq
    have hqp : q.Prime := (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1
    exact pow_ne_zero _ hqp.ne_zero
  rw [Nat.factorization_prod_apply hne]
  by_cases hcond : Odd (b.factorization p)
  · rw [if_pos hcond]
    have hb_ne : b ≠ 0 := by
      intro h0
      subst h0
      simp at hcond
    have hp_mem : p ∈ P := by
      refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, ?_, hb_ne⟩, hcond⟩
      rw [hp.dvd_iff_one_le_factorization hb_ne]
      obtain ⟨m, hm⟩ := hcond
      omega
    rw [← add_sum_erase _ _ hp_mem]
    have hrest : ∑ q ∈ P.erase p,
        (q ^ ((if q % 4 = 3 then 3 else 2) *
          ((b.factorization q + 1) / 2))).factorization p = 0 := by
      apply sum_eq_zero
      intro q hq
      have hqp : q.Prime :=
        (Nat.mem_primeFactors.mp (mem_filter.mp (mem_of_mem_erase hq)).1).1
      have hqne : q ≠ p := (mem_erase.mp hq).1
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdvd
      exact hqne ((Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hdvd)).symm
    rw [hrest, add_zero, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      hp.factorization_self, mul_one]
  · rw [if_neg hcond]
    apply sum_eq_zero
    intro q hq
    have hqp : q.Prime := (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1
    have hqne : q ≠ p := fun h => hcond (h ▸ (mem_filter.mp hq).2)
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdvd
    exact hqne ((Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hdvd)).symm

lemma multi_inert_divisibility_of_sum {x : ℚ} (hx : 0 < x) {s : Finset ℕ}
    (hpos : ∀ n ∈ s, 0 < n) (heq : x = ∑ n ∈ s, 1 / (n : ℚ) ^ 2) :
    fullOddValProductDebt x.den ∣ (∏ n ∈ s, n) ∧
      (inertBaseDebt x.den) ^ 3 ∣ (∏ n ∈ s, n) ∧
      ∀ u v : ℕ, inertBaseDebt x.den ∣ ((s.erase u).erase v).lcm id := by
  have hI_ne : inertBaseDebt x.den ≠ 0 := (inertBaseDebt_pos x.den).ne'
  have hF_ne : fullOddValProductDebt x.den ≠ 0 := (fullOddValProductDebt_pos x.den).ne'
  have hprod_ne : (∏ n ∈ s, n) ≠ 0 :=
    prod_ne_zero_iff.mpr fun n hn => (hpos n hn).ne'
  have hdvd_full : fullOddValProductDebt x.den ∣ ∏ n ∈ s, n := by
    rw [← Nat.factorization_prime_le_iff_dvd hF_ne hprod_ne]
    intro p hp
    rw [fullOddValProductDebt_factorization hp]
    split_ifs with hodd h3
    · obtain ⟨⟨_, he₀_le⟩, _, hp3e, _, _⟩ :=
        odd_inert_valuation_law hx hpos heq hp h3 hodd
      have hle_p := (hp.pow_dvd_iff_le_factorization hprod_ne).mp hp3e
      exact (Nat.mul_le_mul_left 3 he₀_le).trans hle_p
    · obtain ⟨⟨_, he₀_le⟩, _, hp2e, _⟩ :=
        odd_valuation_two_copy_law hx hpos heq hp hodd
      have hle_p := (hp.pow_dvd_iff_le_factorization hprod_ne).mp hp2e
      exact (Nat.mul_le_mul_left 2 he₀_le).trans hle_p
    · exact Nat.zero_le _
  have hdvd3 : (inertBaseDebt x.den) ^ 3 ∣ ∏ n ∈ s, n := by
    refine dvd_trans ?_ hdvd_full
    rw [← Nat.factorization_prime_le_iff_dvd (pow_ne_zero 3 hI_ne) hF_ne]
    intro p hp
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      inertBaseDebt_factorization hp, fullOddValProductDebt_factorization hp]
    split_ifs with hcond hodd h3
    · exact le_rfl
    · exact (h3 hcond.1).elim
    · exact (hodd hcond.2).elim
    · simp
    · simp
    · simp
  have hdvd_er : ∀ u v : ℕ, inertBaseDebt x.den ∣ ((s.erase u).erase v).lcm id := by
    intro u v
    have hlcm_ne : ((s.erase u).erase v).lcm id ≠ 0 :=
      lcm_ne_zero_iff.mpr fun n hn =>
        (hpos n (mem_of_mem_erase (mem_of_mem_erase hn))).ne'
    rw [← Nat.factorization_prime_le_iff_dvd hI_ne hlcm_ne]
    intro p hp
    rw [inertBaseDebt_factorization hp]
    split_ifs with hcond
    · obtain ⟨⟨_, he₀_le⟩, _, _, her2, _⟩ :=
        odd_inert_valuation_law hx hpos heq hp hcond.1 hcond.2
      exact he₀_le.trans ((hp.pow_dvd_iff_le_factorization hlcm_ne).mp (her2 u v))
    · exact Nat.zero_le _
  exact ⟨hdvd_full, hdvd3, hdvd_er⟩

/-- **Universal Multi-Prime Product & Double-Erase LCM Theorem** (for all `x > 0`):
On every terminating upstream trace `s` of `x`, `fullOddValProductDebt x.den` (and in
particular `(inertBaseDebt x.den) ^ 3`) divides `∏ n ∈ s, n`, and `inertBaseDebt x.den`
divides `((s.erase u).erase v).lcm id` for any two deleted roots `u, v`. -/
theorem upstream_multi_inert_divisibility {x : ℚ} (hx : 0 < x) {t : ℕ}
    (hhit : greedyUnitFractionRem {d : ℕ | IsSquare d} x t = 0) :
    ∃ (s : Finset ℕ) (_ : s.Nonempty),
      s.card ≤ t + 1 ∧
      x = ∑ n ∈ s, 1 / (n : ℚ) ^ 2 ∧
      fullOddValProductDebt x.den ∣ (∏ n ∈ s, n) ∧
      (inertBaseDebt x.den) ^ 3 ∣ (∏ n ∈ s, n) ∧
      ∀ u v : ℕ, inertBaseDebt x.den ∣ ((s.erase u).erase v).lcm id := by
  obtain ⟨s, hs, hpos, hcard, _, hsum, _⟩ := extract_upstream_trace hx hhit
  obtain ⟨hdf, hd3, her⟩ := multi_inert_divisibility_of_sum hx hpos hsum
  exact ⟨s, hs, hcard, hsum, hdf, hd3, her⟩

lemma spaced_prod_mul_min_sq_le_aux (k : ℕ) :
    ∀ {s : Finset ℕ} (hs : s.Nonempty),
      s.card = k →
      (∀ i ∈ s, ∀ j ∈ s, i < j → i ^ 3 < 4 * j ^ 2) →
      (s.min' hs) ^ 2 * (∏ n ∈ s, n) ≤ 4 ^ (k - 1) * (s.max' hs) ^ 3 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro s hs hn_card hpair
    let M := s.max' hs
    have hM_mem : M ∈ s := max'_mem s hs
    let s' := s.erase M
    rcases s'.eq_empty_or_nonempty with hemp | hs'
    · have hs_eq : s = {M} := by
        ext x
        simp only [mem_singleton]
        refine ⟨fun hx => ?_, fun h => h ▸ hM_mem⟩
        by_contra hne
        have : x ∈ s' := mem_erase.mpr ⟨hne, hx⟩
        rw [hemp] at this
        exact notMem_empty x this
      have hk1 : k = 1 := by rw [← hn_card, hs_eq, card_singleton]
      have hmin_M : s.min' hs = M := by
        refine le_antisymm (min'_le s M hM_mem) ((le_min'_iff s hs).mpr fun x hx => ?_)
        rw [hs_eq, mem_singleton] at hx
        rw [hx]
      have hprod_M : (∏ n ∈ s, n) = M := by rw [hs_eq, prod_singleton]
      rw [hmin_M, hprod_M, hk1]
      change M ^ 2 * M ≤ 4 ^ 0 * M ^ 3
      nlinarith
    · have hcard_er : s'.card + 1 = k := by
        rw [← hn_card]
        exact card_erase_add_one hM_mem
      have hmin_eq : s'.min' hs' = s.min' hs := by
        apply le_antisymm
        · refine (le_min'_iff s hs).mpr fun x hx => ?_
          by_cases hxM : x = M
          · subst hxM
            exact (min'_le s' _ (max'_mem s' hs')).trans
              (le_max' s _ (mem_of_mem_erase (max'_mem s' hs')))
          · exact min'_le s' x (mem_erase.mpr ⟨hxM, hx⟩)
        · exact (le_min'_iff s' hs').mpr fun x hx => min'_le s x (mem_of_mem_erase hx)
      have hpair' : ∀ i ∈ s', ∀ j ∈ s', i < j → i ^ 3 < 4 * j ^ 2 :=
        fun i hi j hj hij =>
          hpair i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) hij
      have hih := ih s'.card (by omega) hs' rfl hpair'
      rw [hmin_eq] at hih
      let M' := s'.max' hs'
      have hM'_mem_s' : M' ∈ s' := max'_mem s' hs'
      have hM'_lt_M : M' < M :=
        lt_of_le_of_ne (le_max' s M' (mem_of_mem_erase hM'_mem_s'))
          (mem_erase.mp hM'_mem_s').1
      have hgrow : M' ^ 3 < 4 * M ^ 2 :=
        hpair M' (mem_of_mem_erase hM'_mem_s') M hM_mem hM'_lt_M
      have hprod_eq : (∏ n ∈ s, n) = (∏ n ∈ s', n) * M := by
        rw [mul_comm]
        exact (mul_prod_erase s id hM_mem).symm
      have hk1 : 1 ≤ s'.card := hs'.card_pos
      calc (s.min' hs) ^ 2 * (∏ n ∈ s, n)
          = ((s.min' hs) ^ 2 * (∏ n ∈ s', n)) * M := by rw [hprod_eq]; ring
        _ ≤ (4 ^ (s'.card - 1) * M' ^ 3) * M := Nat.mul_le_mul_right M hih
        _ ≤ (4 ^ (s'.card - 1) * (4 * M ^ 2)) * M :=
            Nat.mul_le_mul_right M (Nat.mul_le_mul_left _ hgrow.le)
        _ = 4 ^ ((s'.card - 1) + 1) * M ^ 3 := by rw [pow_succ]; ring
        _ = 4 ^ (k - 1) * (s.max' hs) ^ 3 := by
            have hexp : s'.card - 1 + 1 = k - 1 := by omega
            rw [hexp]

/-- Exact weighted product law on any greedy-spaced finite set:
`(min s) ^ 2 * ∏ n ∈ s, n ≤ 4 ^ (s.card - 1) * (max s) ^ 3`. -/
lemma spaced_prod_mul_min_sq_le {s : Finset ℕ} (hs : s.Nonempty)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i < j → i ^ 3 < 4 * j ^ 2) :
    (s.min' hs) ^ 2 * (∏ n ∈ s, n) ≤ 4 ^ (s.card - 1) * (s.max' hs) ^ 3 :=
  spaced_prod_mul_min_sq_le_aux s.card hs rfl hpair

/-- Any greedy-spaced set in `[4, 255]` has cardinality at most `8`. -/
lemma spaced_card_le_eight_of_max_lt_256 {s : Finset ℕ}
    (h4 : ∀ n ∈ s, 4 ≤ n)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i < j → i ^ 3 < 4 * j ^ 2)
    (hub : ∀ n ∈ s, n < 256) : s.card ≤ 8 := by
  by_contra! hgt
  obtain ⟨D, hsub, hsize⟩ := exists_subset_card_eq (show 9 ≤ s.card by omega)
  let F := D.orderEmbOfFin hsize
  have hmem (i : Fin 9) : F i ∈ s := hsub (D.orderEmbOfFin_mem hsize i)
  have hsp {i j : Fin 9} (hij : i < j) : (F i) ^ 3 < 4 * (F j) ^ 2 :=
    hpair _ (hmem i) _ (hmem j) (F.strictMono hij)
  have h8 : F 8 ≤ 255 := by have := hub _ (hmem 8); omega
  have h7 : F 7 ≤ 63 := by
    have := hsp (show (7 : Fin 9) < 8 by decide)
    by_contra! h; have : 64 ^ 3 ≤ (F 7) ^ 3 := Nat.pow_le_pow_left h 3; nlinarith
  have h6 : F 6 ≤ 25 := by
    have := hsp (show (6 : Fin 9) < 7 by decide)
    by_contra! h; have : 26 ^ 3 ≤ (F 6) ^ 3 := Nat.pow_le_pow_left h 3; nlinarith
  have h5 : F 5 ≤ 13 := by
    have := hsp (show (5 : Fin 9) < 6 by decide)
    by_contra! h; have : 14 ^ 3 ≤ (F 5) ^ 3 := Nat.pow_le_pow_left h 3; nlinarith
  have h4' : F 4 ≤ 8 := by
    have := hsp (show (4 : Fin 9) < 5 by decide)
    by_contra! h; have : 9 ^ 3 ≤ (F 4) ^ 3 := Nat.pow_le_pow_left h 3; nlinarith
  have h3 : F 3 ≤ 6 := by
    have := hsp (show (3 : Fin 9) < 4 by decide)
    by_contra! h; have : 7 ^ 3 ≤ (F 3) ^ 3 := Nat.pow_le_pow_left h 3; nlinarith
  have h2 : F 2 ≤ 5 := by
    have := hsp (show (2 : Fin 9) < 3 by decide)
    by_contra! h; have : 6 ^ 3 ≤ (F 2) ^ 3 := Nat.pow_le_pow_left h 3; nlinarith
  have h1 : F 1 ≤ 4 := by
    have := hsp (show (1 : Fin 9) < 2 by decide)
    by_contra! h; have : 5 ^ 3 ≤ (F 1) ^ 3 := Nat.pow_le_pow_left h 3; nlinarith
  have h0_ge4 : 4 ≤ F 0 := h4 _ (hmem 0)
  have h0_lt1 : F 0 < F 1 := F.strictMono (show (0 : Fin 9) < 1 by decide)
  omega

lemma spaced_prod_le_256_pow4_aux (k : ℕ) :
    ∀ {s : Finset ℕ} (hs : s.Nonempty),
      s.card = k →
      (∀ n ∈ s, 4 ≤ n) →
      (∀ i ∈ s, ∀ j ∈ s, i < j → i ^ 3 < 4 * j ^ 2) →
      (∏ n ∈ s, n) ≤ 256 * (s.max' hs) ^ 4 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro s hs hn_card h4 hpair
    let M := s.max' hs
    have hM_mem : M ∈ s := max'_mem s hs
    have hM_ge4 : 4 ≤ M := h4 M hM_mem
    by_cases hM256 : M < 256
    · have hub : ∀ n ∈ s, n < 256 :=
        fun n hn => lt_of_le_of_lt (le_max' s n hn) hM256
      have hcard8 : s.card ≤ 8 := spaced_card_le_eight_of_max_lt_256 h4 hpair hub
      have hw := spaced_prod_mul_min_sq_le hs hpair
      have hmin4 : 4 ≤ s.min' hs := h4 _ (min'_mem s hs)
      have h16 : 16 * (∏ n ∈ s, n) ≤ (s.min' hs) ^ 2 * (∏ n ∈ s, n) :=
        Nat.mul_le_mul_right _ (by nlinarith)
      have hpow4 : 4 ^ (s.card - 1) ≤ 4 ^ 7 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hle_1024 : 16 * (∏ n ∈ s, n) ≤ 16384 * M ^ 3 := by
        calc 16 * (∏ n ∈ s, n) ≤ 4 ^ (s.card - 1) * M ^ 3 := h16.trans hw
          _ ≤ 4 ^ 7 * M ^ 3 := Nat.mul_le_mul_right _ hpow4
          _ = 16384 * M ^ 3 := by norm_num
      have hdiv16 : (∏ n ∈ s, n) ≤ 1024 * M ^ 3 := by omega
      calc (∏ n ∈ s, n) ≤ 256 * (4 * M ^ 3) := by omega
        _ ≤ 256 * (M * M ^ 3) := Nat.mul_le_mul_left 256 (Nat.mul_le_mul_right _ hM_ge4)
        _ = 256 * M ^ 4 := by ring
    · have hM_ge256 : 256 ≤ M := not_lt.mp hM256
      let s' := s.erase M
      rcases s'.eq_empty_or_nonempty with hemp | hs'
      · have hs_eq : s = {M} := by
          ext x
          simp only [mem_singleton]
          refine ⟨fun hx => ?_, fun h => h ▸ hM_mem⟩
          by_contra hne
          have : x ∈ s' := mem_erase.mpr ⟨hne, hx⟩
          rw [hemp] at this
          exact notMem_empty x this
        have hprod_M : (∏ n ∈ s, n) = M := by rw [hs_eq, prod_singleton]
        rw [hprod_M]
        have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega)
        change M ≤ 256 * M ^ 4
        nlinarith
      · have hcard_er : s'.card < k := by
          rw [← hn_card]
          exact card_erase_lt_of_mem hM_mem
        have h4' : ∀ n ∈ s', 4 ≤ n := fun n hn => h4 n (mem_of_mem_erase hn)
        have hpair' : ∀ i ∈ s', ∀ j ∈ s', i < j → i ^ 3 < 4 * j ^ 2 :=
          fun i hi j hj hij =>
            hpair i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) hij
        have hih := ih s'.card hcard_er hs' rfl h4' hpair'
        let M' := s'.max' hs'
        have hM'_mem : M' ∈ s' := max'_mem s' hs'
        have hM'_lt : M' < M :=
          lt_of_le_of_ne (le_max' s M' (mem_of_mem_erase hM'_mem))
            (mem_erase.mp hM'_mem).1
        have hgrow : M' ^ 3 < 4 * M ^ 2 :=
          hpair M' (mem_of_mem_erase hM'_mem) M hM_mem hM'_lt
        have hprod_eq : (∏ n ∈ s, n) = (∏ n ∈ s', n) * M := by
          rw [mul_comm]
          exact (mul_prod_erase s id hM_mem).symm
        suffices hcube : (∏ n ∈ s, n) ^ 3 ≤ (256 * M ^ 4) ^ 3 by
          by_contra! hgt
          exact hcube.not_gt (Nat.pow_lt_pow_left hgt (by decide))
        calc (∏ n ∈ s, n) ^ 3
            = (∏ n ∈ s', n) ^ 3 * M ^ 3 := by rw [hprod_eq, mul_pow]
          _ ≤ (256 * M' ^ 4) ^ 3 * M ^ 3 :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hih 3)
          _ = 256 ^ 3 * (M' ^ 3) ^ 4 * M ^ 3 := by ring
          _ ≤ 256 ^ 3 * (4 * M ^ 2) ^ 4 * M ^ 3 :=
              Nat.mul_le_mul_right _
                (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgrow.le 4))
          _ = 256 ^ 3 * (256 * M ^ 11) := by ring
          _ ≤ 256 ^ 3 * (M * M ^ 11) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hM_ge256)
          _ = (256 * M ^ 4) ^ 3 := by ring

/-- **Step-Count-Independent Spaced Product Bound**:
For any nonempty finite set `s` of integers `≥ 4` satisfying `i ^ 3 < 4 * j ^ 2`,
the product of all elements of `s` is bounded by `256 * (max s) ^ 4`. -/
theorem spaced_prod_le_256_pow4 {s : Finset ℕ} (hs : s.Nonempty)
    (h4 : ∀ n ∈ s, 4 ≤ n)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i < j → i ^ 3 < 4 * j ^ 2) :
    (∏ n ∈ s, n) ≤ 256 * (s.max' hs) ^ 4 :=
  spaced_prod_le_256_pow4_aux s.card hs rfl h4 hpair

/-- **Sharp Exponent-`9/4` Single-Inert & Simultaneous Multi-Inert Height Bounds**
for all terminating rationals `x ∈ (0, 1 / 9)`, including the sharpened `< 2 * (max s) ^ 4`
(hence `< 16 * (max s) ^ 4`) amplification whenever `x < 1 / (p ^ e₀) ^ 2` (which holds
automatically for `p = 3, e₀ = 1` on the entire interval `0 < x < 1 / 9`). -/
theorem upstream_inert_height_bounds {x : ℚ} (hx : 0 < x) (hsmall : x < 1 / 9) {t : ℕ}
    (hhit : greedyUnitFractionRem {d : ℕ | IsSquare d} x t = 0) :
    ∃ (s : Finset ℕ) (hs : s.Nonempty),
      s.card ≤ t + 1 ∧
      x = ∑ n ∈ s, 1 / (n : ℚ) ^ 2 ∧
      (∀ p : ℕ, p.Prime → p % 4 = 3 → Odd (x.den.factorization p) →
        p ^ (9 * ((x.den.factorization p + 1) / 2)) < 1024 * (s.max' hs) ^ 4 ∧
        (x < 1 / ((p ^ ((x.den.factorization p + 1) / 2) : ℕ) : ℚ) ^ 2 →
          p ^ (9 * ((x.den.factorization p + 1) / 2)) < 2 * (s.max' hs) ^ 4) ∧
        x.den ^ 9 < 1024 ^ 2 * x.num.natAbs ^ 9 * (s.max' hs) ^ 8) ∧
      (1 < inertBaseDebt x.den → (inertBaseDebt x.den) ^ 9 < (128 * (s.max' hs)) ^ 16) := by
  obtain ⟨s, hs, h4, hpair, hcard, hsum, hmin_ge⟩ :=
    extract_spaced_upstream_trace hx hsmall hhit
  have hpos : ∀ n ∈ s, 0 < n := fun n hn => by have := h4 n hn; omega
  let M := s.max' hs
  refine ⟨s, hs, hcard, hsum, ?_, ?_⟩
  · intro p hp h3 hodd
    obtain ⟨⟨_, he₀_le⟩, htop3, _, _, _⟩ :=
      odd_inert_valuation_law hx hpos hsum hp h3 hodd
    let e := (s.lcm id).factorization p
    let e₀ := (x.den.factorization p + 1) / 2
    let top := s.filter (fun n => n.factorization p = e)
    change 3 ≤ top.card at htop3
    obtain ⟨D, hsub, hsize⟩ := exists_subset_card_eq htop3
    let F := D.orderEmbOfFin hsize
    have hF_top (i : Fin 3) : F i ∈ top := hsub (D.orderEmbOfFin_mem hsize i)
    have hF_s (i : Fin 3) : F i ∈ s := (mem_filter.mp (hF_top i)).1
    have hg01 : (F 0) ^ 3 < 4 * (F 1) ^ 2 :=
      hpair _ (hF_s 0) _ (hF_s 1) (F.strictMono (show (0 : Fin 3) < 1 by decide))
    have hg12 : (F 1) ^ 3 < 4 * (F 2) ^ 2 :=
      hpair _ (hF_s 1) _ (hF_s 2) (F.strictMono (show (1 : Fin 3) < 2 by decide))
    have hF0_9 : (F 0) ^ 9 < 1024 * M ^ 4 := by
      have hF2_le : F 2 ≤ M := le_max' s (F 2) (hF_s 2)
      calc (F 0) ^ 9 = ((F 0) ^ 3) ^ 3 := by ring
        _ < (4 * (F 1) ^ 2) ^ 3 := Nat.pow_lt_pow_left hg01 (by decide)
        _ = 64 * ((F 1) ^ 3) ^ 2 := by ring
        _ ≤ 64 * (4 * (F 2) ^ 2) ^ 2 :=
            Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hg12.le 2)
        _ = 1024 * (F 2) ^ 4 := by ring
        _ ≤ 1024 * M ^ 4 := Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left hF2_le 4)
    have hdvd_F0 : p ^ e₀ ∣ F 0 := by
      have hve : (F 0).factorization p = e := (mem_filter.mp (hF_top 0)).2
      rw [hp.pow_dvd_iff_le_factorization (hpos _ (hF_s 0)).ne', hve]
      exact he₀_le
    have hpe₀_le_F0 : p ^ e₀ ≤ F 0 := Nat.le_of_dvd (hpos _ (hF_s 0)) hdvd_F0
    have hbound1 : p ^ (9 * e₀) < 1024 * M ^ 4 := by
      calc p ^ (9 * e₀) = (p ^ e₀) ^ 9 := by rw [mul_comm 9 e₀, pow_mul]
        _ ≤ (F 0) ^ 9 := Nat.pow_le_pow_left hpe₀_le_F0 9
        _ < 1024 * M ^ 4 := hF0_9
    have hmin_le_F0 : s.min' hs ≤ F 0 := min'_le s (F 0) (hF_s 0)
    have hsharp : x < 1 / ((p ^ e₀ : ℕ) : ℚ) ^ 2 → p ^ (9 * e₀) < 2 * M ^ 4 := by
      intro hx_lt_pe
      have hpe_pos : 0 < p ^ e₀ := pow_pos hp.pos e₀
      have hpeQ_pos : (0 : ℚ) < ((p ^ e₀ : ℕ) : ℚ) ^ 2 := by positivity
      have hgt_pe : ((p ^ e₀ : ℕ) : ℚ) ^ 2 < 1 / x := by
        rw [lt_div_iff₀ hx]
        have := (lt_div_iff₀ hpeQ_pos).mp hx_lt_pe
        linarith
      have hlt_min : p ^ e₀ < s.min' hs := by
        have hq : ((p ^ e₀ : ℕ) : ℚ) ^ 2 < ((s.min' hs : ℕ) : ℚ) ^ 2 :=
          lt_of_lt_of_le hgt_pe hmin_ge
        have hnat_sq : (p ^ e₀) ^ 2 < (s.min' hs) ^ 2 := by exact_mod_cast hq
        by_contra! hle
        have := Nat.pow_le_pow_left hle 2
        omega
      have hlt_F0 : p ^ e₀ < F 0 := lt_of_lt_of_le hlt_min hmin_le_F0
      obtain ⟨q, hq⟩ := hdvd_F0
      have h2_le_q : 2 ≤ q := by nlinarith [hlt_F0, hq, hpe_pos]
      have h2pe_le : 2 * p ^ e₀ ≤ F 0 := by rw [hq]; nlinarith
      have h512 : 512 * p ^ (9 * e₀) < 1024 * M ^ 4 := by
        calc 512 * p ^ (9 * e₀) = (2 * p ^ e₀) ^ 9 := by
              rw [mul_pow, ← pow_mul, mul_comm e₀ 9]; norm_num
          _ ≤ (F 0) ^ 9 := Nat.pow_le_pow_left h2pe_le 9
          _ < 1024 * M ^ 4 := hF0_9
      omega
    have hden_le : x.den ≤ x.num.natAbs * (F 0) ^ 2 := by
      have hx_div := rat_eq_natAbs_div_den hx
      have h1 : (x.den : ℚ) ≤ ((x.num.natAbs : ℕ) : ℚ) * ((s.min' hs : ℕ) : ℚ) ^ 2 := by
        have h2 := (div_le_iff₀ hx).mp hmin_ge
        rw [hx_div] at h2
        have hb_pos : (0 : ℚ) < x.den := Nat.cast_pos.mpr x.den_pos
        have h3' := mul_le_mul_of_nonneg_left h2 hb_pos.le
        have hcancel : (x.den : ℚ) *
            (((x.num.natAbs : ℕ) : ℚ) / (x.den : ℚ) * ((s.min' hs : ℕ) : ℚ) ^ 2) =
            ((x.num.natAbs : ℕ) : ℚ) * ((s.min' hs : ℕ) : ℚ) ^ 2 := by
          calc (x.den : ℚ) *
              (((x.num.natAbs : ℕ) : ℚ) / (x.den : ℚ) * ((s.min' hs : ℕ) : ℚ) ^ 2)
              = (((x.num.natAbs : ℕ) : ℚ) / (x.den : ℚ) * (x.den : ℚ)) *
                  ((s.min' hs : ℕ) : ℚ) ^ 2 := by ring
            _ = ((x.num.natAbs : ℕ) : ℚ) * ((s.min' hs : ℕ) : ℚ) ^ 2 := by
                rw [div_mul_cancel₀ _ hb_pos.ne']
        linarith
      have hmin_nat : x.den ≤ x.num.natAbs * (s.min' hs) ^ 2 := by exact_mod_cast h1
      exact hmin_nat.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmin_le_F0 2))
    have ha_pos : 0 < x.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hx).ne'
    have hbound2 : x.den ^ 9 < 1024 ^ 2 * x.num.natAbs ^ 9 * M ^ 8 := by
      calc x.den ^ 9
          ≤ (x.num.natAbs * (F 0) ^ 2) ^ 9 := Nat.pow_le_pow_left hden_le 9
        _ = x.num.natAbs ^ 9 * ((F 0) ^ 9) ^ 2 := by ring
        _ < x.num.natAbs ^ 9 * (1024 * M ^ 4) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.pow_lt_pow_left hF0_9 (by decide)) (pow_pos ha_pos 9)
        _ = 1024 ^ 2 * x.num.natAbs ^ 9 * M ^ 8 := by ring
    exact ⟨hbound1, hsharp, hbound2⟩
  · intro hI_gt1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : inertBaseDebt x.den ≠ 1)
    have hp_val : 1 ≤ (inertBaseDebt x.den).factorization p :=
      (hp.dvd_iff_one_le_factorization (inertBaseDebt_pos x.den).ne').mp hpdvd
    rw [inertBaseDebt_factorization hp] at hp_val
    have hcond : p % 4 = 3 ∧ Odd (x.den.factorization p) := by
      by_contra hnc
      rw [if_neg hnc] at hp_val
      omega
    have htop3 := (odd_inert_valuation_law hx hpos hsum hp hcond.1 hcond.2).2.1
    have hscard3 : 3 ≤ s.card := htop3.trans (card_filter_le _ _)
    let s₁ := s.erase M
    have hM_mem : M ∈ s := max'_mem s hs
    have hs₁_card : 2 ≤ s₁.card := by
      have h1 := card_erase_add_one hM_mem
      change s₁.card + 1 = s.card at h1
      omega
    have hs₁ : s₁.Nonempty := card_pos.mp (by omega)
    let M₁ := s₁.max' hs₁
    have hM₁_mem : M₁ ∈ s₁ := max'_mem s₁ hs₁
    let s₂ := s₁.erase M₁
    have hs₂_card : 1 ≤ s₂.card := by
      have h2 := card_erase_add_one hM₁_mem
      change s₂.card + 1 = s₁.card at h2
      omega
    have hs₂ : s₂.Nonempty := card_pos.mp hs₂_card
    let M₂ := s₂.max' hs₂
    have hM₂_mem : M₂ ∈ s₂ := max'_mem s₂ hs₂
    have hM₁_lt_M : M₁ < M :=
      lt_of_le_of_ne (le_max' s M₁ (mem_of_mem_erase hM₁_mem)) (mem_erase.mp hM₁_mem).1
    have hM₂_lt_M₁ : M₂ < M₁ :=
      lt_of_le_of_ne (le_max' s₁ M₂ (mem_of_mem_erase hM₂_mem)) (mem_erase.mp hM₂_mem).1
    have hg1 : M₁ ^ 3 < 4 * M ^ 2 :=
      hpair M₁ (mem_of_mem_erase hM₁_mem) M hM_mem hM₁_lt_M
    have hg2 : M₂ ^ 3 < 4 * M₁ ^ 2 :=
      hpair M₂ (mem_of_mem_erase (mem_of_mem_erase hM₂_mem))
        M₁ (mem_of_mem_erase hM₁_mem) hM₂_lt_M₁
    have hM₂_9 : M₂ ^ 9 < 1024 * M ^ 4 := by
      calc M₂ ^ 9 = (M₂ ^ 3) ^ 3 := by ring
        _ < (4 * M₁ ^ 2) ^ 3 := Nat.pow_lt_pow_left hg2 (by decide)
        _ = 64 * (M₁ ^ 3) ^ 2 := by ring
        _ ≤ 64 * (4 * M ^ 2) ^ 2 :=
            Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hg1.le 2)
        _ = 1024 * M ^ 4 := by ring
    have hdvd_lcm : inertBaseDebt x.den ∣ s₂.lcm id :=
      (multi_inert_divisibility_of_sum hx hpos hsum).2.2 M M₁
    have hlcm_dvd_prod : s₂.lcm id ∣ ∏ n ∈ s₂, n :=
      Finset.lcm_dvd fun a ha => Finset.dvd_prod_of_mem id ha
    have hprod_pos : 0 < ∏ n ∈ s₂, n :=
      prod_pos fun n hn => hpos n (mem_of_mem_erase (mem_of_mem_erase hn))
    have hI_le_prod : inertBaseDebt x.den ≤ ∏ n ∈ s₂, n :=
      Nat.le_of_dvd hprod_pos (dvd_trans hdvd_lcm hlcm_dvd_prod)
    have h4_s₂ : ∀ n ∈ s₂, 4 ≤ n :=
      fun n hn => h4 n (mem_of_mem_erase (mem_of_mem_erase hn))
    have hpair_s₂ : ∀ i ∈ s₂, ∀ j ∈ s₂, i < j → i ^ 3 < 4 * j ^ 2 :=
      fun i hi j hj hij =>
        hpair i (mem_of_mem_erase (mem_of_mem_erase hi))
          j (mem_of_mem_erase (mem_of_mem_erase hj)) hij
    have hI_le_256 : inertBaseDebt x.den ≤ 256 * M₂ ^ 4 :=
      hI_le_prod.trans (spaced_prod_le_256_pow4 hs₂ h4_s₂ hpair_s₂)
    calc (inertBaseDebt x.den) ^ 9
        ≤ (256 * M₂ ^ 4) ^ 9 := Nat.pow_le_pow_left hI_le_256 9
      _ = 256 ^ 9 * (M₂ ^ 9) ^ 4 := by ring
      _ < 256 ^ 9 * (1024 * M ^ 4) ^ 4 :=
          Nat.mul_lt_mul_of_pos_left
            (Nat.pow_lt_pow_left hM₂_9 (by decide)) (by norm_num)
      _ = (128 * M) ^ 16 := by ring

/-- **Sharpened Small-Input (`0 < x < 1 / 16`, covering `0 < x < 1 / 25`) Exponent-`9/4`
Amplification**: upgrades the leading constant from `1024` (`4^5`) to `243` (`3^5`),
and proves `2 * p ^ (9 * e₀) < (max s) ^ 4` (hence `p ^ (9 * e₀) < 16 * (max s) ^ 4`)
whenever `x < 1 / (p ^ e₀) ^ 2`. -/
theorem upstream_inert_tight_height_bounds {x : ℚ} (hx : 0 < x) (hsmall : x < 1 / 16)
    {t : ℕ} (hhit : greedyUnitFractionRem {d : ℕ | IsSquare d} x t = 0) :
    ∃ (s : Finset ℕ) (hs : s.Nonempty),
      s.card ≤ t + 1 ∧
      x = ∑ n ∈ s, 1 / (n : ℚ) ^ 2 ∧
      ∀ p : ℕ, p.Prime → p % 4 = 3 → Odd (x.den.factorization p) →
        p ^ (9 * ((x.den.factorization p + 1) / 2)) < 243 * (s.max' hs) ^ 4 ∧
        (x < 1 / ((p ^ ((x.den.factorization p + 1) / 2) : ℕ) : ℚ) ^ 2 →
          2 * p ^ (9 * ((x.den.factorization p + 1) / 2)) < (s.max' hs) ^ 4) := by
  obtain ⟨s, hs, h5, hpair3, hcard, hsum, hmin_ge⟩ :=
    extract_tight_spaced_upstream_trace hx hsmall hhit
  have hpos : ∀ n ∈ s, 0 < n := fun n hn => by have := h5 n hn; omega
  let M := s.max' hs
  refine ⟨s, hs, hcard, hsum, ?_⟩
  intro p hp h3 hodd
  obtain ⟨⟨_, he₀_le⟩, htop3, _, _, _⟩ :=
    odd_inert_valuation_law hx hpos hsum hp h3 hodd
  let e := (s.lcm id).factorization p
  let e₀ := (x.den.factorization p + 1) / 2
  let top := s.filter (fun n => n.factorization p = e)
  change 3 ≤ top.card at htop3
  obtain ⟨D, hsub, hsize⟩ := exists_subset_card_eq htop3
  let F := D.orderEmbOfFin hsize
  have hF_top (i : Fin 3) : F i ∈ top := hsub (D.orderEmbOfFin_mem hsize i)
  have hF_s (i : Fin 3) : F i ∈ s := (mem_filter.mp (hF_top i)).1
  have hg01 : (F 0) ^ 3 < 3 * (F 1) ^ 2 :=
    hpair3 _ (hF_s 0) _ (hF_s 1) (F.strictMono (show (0 : Fin 3) < 1 by decide))
  have hg12 : (F 1) ^ 3 < 3 * (F 2) ^ 2 :=
    hpair3 _ (hF_s 1) _ (hF_s 2) (F.strictMono (show (1 : Fin 3) < 2 by decide))
  have hF0_9 : (F 0) ^ 9 < 243 * M ^ 4 := by
    have hF2_le : F 2 ≤ M := le_max' s (F 2) (hF_s 2)
    calc (F 0) ^ 9 = ((F 0) ^ 3) ^ 3 := by ring
      _ < (3 * (F 1) ^ 2) ^ 3 := Nat.pow_lt_pow_left hg01 (by decide)
      _ = 27 * ((F 1) ^ 3) ^ 2 := by ring
      _ ≤ 27 * (3 * (F 2) ^ 2) ^ 2 :=
          Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hg12.le 2)
      _ = 243 * (F 2) ^ 4 := by ring
      _ ≤ 243 * M ^ 4 := Nat.mul_le_mul_left 243 (Nat.pow_le_pow_left hF2_le 4)
  have hdvd_F0 : p ^ e₀ ∣ F 0 := by
    have hve : (F 0).factorization p = e := (mem_filter.mp (hF_top 0)).2
    rw [hp.pow_dvd_iff_le_factorization (hpos _ (hF_s 0)).ne', hve]
    exact he₀_le
  have hpe₀_le : p ^ e₀ ≤ F 0 := Nat.le_of_dvd (hpos _ (hF_s 0)) hdvd_F0
  have hb1 : p ^ (9 * e₀) < 243 * M ^ 4 := by
    calc p ^ (9 * e₀) = (p ^ e₀) ^ 9 := by rw [mul_comm 9 e₀, pow_mul]
      _ ≤ (F 0) ^ 9 := Nat.pow_le_pow_left hpe₀_le 9
      _ < 243 * M ^ 4 := hF0_9
  refine ⟨hb1, ?_⟩
  intro hx_lt_pe
  have hpe_pos : 0 < p ^ e₀ := pow_pos hp.pos e₀
  have hpeQ_pos : (0 : ℚ) < ((p ^ e₀ : ℕ) : ℚ) ^ 2 := by positivity
  have hgt_pe : ((p ^ e₀ : ℕ) : ℚ) ^ 2 < 1 / x := by
    rw [lt_div_iff₀ hx]
    have := (lt_div_iff₀ hpeQ_pos).mp hx_lt_pe
    linarith
  have hlt_min : p ^ e₀ < s.min' hs := by
    have hq : ((p ^ e₀ : ℕ) : ℚ) ^ 2 < ((s.min' hs : ℕ) : ℚ) ^ 2 :=
      lt_of_lt_of_le hgt_pe hmin_ge
    have hnat_sq : (p ^ e₀) ^ 2 < (s.min' hs) ^ 2 := by exact_mod_cast hq
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have hlt_F0 : p ^ e₀ < F 0 := lt_of_lt_of_le hlt_min (min'_le s (F 0) (hF_s 0))
  obtain ⟨q, hq⟩ := hdvd_F0
  have h2_le_q : 2 ≤ q := by nlinarith [hlt_F0, hq, hpe_pos]
  have h2pe_le : 2 * p ^ e₀ ≤ F 0 := by rw [hq]; nlinarith
  have h512 : 512 * p ^ (9 * e₀) < 243 * M ^ 4 := by
    calc 512 * p ^ (9 * e₀) = (2 * p ^ e₀) ^ 9 := by
          rw [mul_pow, ← pow_mul, mul_comm e₀ 9]; norm_num
      _ ≤ (F 0) ^ 9 := Nat.pow_le_pow_left h2pe_le 9
      _ < 243 * M ^ 4 := hF0_9
  change 2 * p ^ (9 * e₀) < M ^ 4
  omega

/-- **Simultaneous Coupled Dyadic `7 mod 8` + Multi-Inert Amplification Theorem**
directly on `greedyUnitFractionRem {d | IsSquare d} x t = 0` for `x ∈ (0, 1 / 9)` with
`x.den.factorization 2 = 2 * e₂₀` (`1 ≤ e₂₀`) and `(x.num.natAbs : ZMod 8) * (ordCompl[2] x.den) = 7`:
1. `2 ^ (4 * e₂₀ - 1) * (inertBaseDebt x.den) ^ 3` divides `∏ n ∈ s, n`;
2. `2 ^ (e₂₀ - 1) * inertBaseDebt x.den` divides `((s.erase u).erase v).lcm id` for all `u, v`;
3. Exponent-`27/8` dyadic 4-collision height bound `(2 ^ (e₂₀ - 1)) ^ 27 < 4 ^ 19 * (max s) ^ 8`;
4. Joint dyadic + multi-inert height bound
   `(2 ^ (e₂₀ - 1) * inertBaseDebt x.den) ^ 9 < (128 * max s) ^ 16`. -/
theorem upstream_dyadic_inert_coupled_bounds {x : ℚ} (hx : 0 < x) (hsmall : x < 1 / 9)
    {e₂₀ : ℕ} (he₂₀ : 1 ≤ e₂₀) (heven : x.den.factorization 2 = 2 * e₂₀)
    (h7 : (x.num.natAbs : ZMod 8) * ((ordCompl[2] x.den : ℕ) : ZMod 8) = 7)
    {t : ℕ} (hhit : greedyUnitFractionRem {d : ℕ | IsSquare d} x t = 0) :
    ∃ (s : Finset ℕ) (hs : s.Nonempty),
      s.card ≤ t + 1 ∧
      x = ∑ n ∈ s, 1 / (n : ℚ) ^ 2 ∧
      2 ^ (4 * e₂₀ - 1) * (inertBaseDebt x.den) ^ 3 ∣ (∏ n ∈ s, n) ∧
      (∀ u v : ℕ, 2 ^ (e₂₀ - 1) * inertBaseDebt x.den ∣ ((s.erase u).erase v).lcm id) ∧
      (2 ^ (e₂₀ - 1)) ^ 27 < 4 ^ 19 * (s.max' hs) ^ 8 ∧
      (2 ^ (e₂₀ - 1) * inertBaseDebt x.den) ^ 9 < (128 * (s.max' hs)) ^ 16 := by
  obtain ⟨s, hs, h4, hpair, hcard, hsum, _⟩ :=
    extract_spaced_upstream_trace hx hsmall hhit
  have hpos : ∀ n ∈ s, 0 < n := fun n hn => by have := h4 n hn; omega
  obtain ⟨hscard4, _, hdy_pos⟩ := dyadic_seven_mod_eight_law hx hpos hsum heven h7
  obtain ⟨htier4, hdvd2_prod, her3⟩ := hdy_pos he₂₀
  obtain ⟨_, hdvd_inert_prod, her2_inert⟩ := multi_inert_divisibility_of_sum hx hpos hsum
  have hcop_base : Nat.Coprime 2 (inertBaseDebt x.den) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (inertBaseDebt_odd x.den)
  have hcop_prod : Nat.Coprime (2 ^ (4 * e₂₀ - 1)) ((inertBaseDebt x.den) ^ 3) :=
    (hcop_base.pow_left _).pow_right 3
  have hcop_lcm : Nat.Coprime (2 ^ (e₂₀ - 1)) (inertBaseDebt x.den) :=
    hcop_base.pow_left _
  have hjoint_prod : 2 ^ (4 * e₂₀ - 1) * (inertBaseDebt x.den) ^ 3 ∣ ∏ n ∈ s, n :=
    hcop_prod.mul_dvd_of_dvd_of_dvd hdvd2_prod hdvd_inert_prod
  have hjoint_er2 : ∀ u v : ℕ,
      2 ^ (e₂₀ - 1) * inertBaseDebt x.den ∣ ((s.erase u).erase v).lcm id := by
    intro u v
    have h2_er2 : 2 ^ (e₂₀ - 1) ∣ ((s.erase u).erase v).lcm id := by
      have her_zero := her3 u v 0
      have h0_eq : (((s.erase u).erase v).erase 0) = (s.erase u).erase v := by
        apply erase_eq_of_notMem
        intro hmem0
        exact (hpos 0 (mem_of_mem_erase (mem_of_mem_erase hmem0))).ne' rfl
      rw [h0_eq] at her_zero
      exact her_zero
    exact hcop_lcm.mul_dvd_of_dvd_of_dvd h2_er2 (her2_inert u v)
  let M := s.max' hs
  -- 4-collision exponent-27/8 dyadic height bound
  let tier := s.filter (fun n => 2 ^ (e₂₀ - 1) ∣ n)
  change 4 ≤ tier.card at htier4
  obtain ⟨D, hsub, hsize⟩ := exists_subset_card_eq htier4
  let F := D.orderEmbOfFin hsize
  have hF_tier (i : Fin 4) : F i ∈ tier := hsub (D.orderEmbOfFin_mem hsize i)
  have hF_s (i : Fin 4) : F i ∈ s := (mem_filter.mp (hF_tier i)).1
  have hg01 : (F 0) ^ 3 < 4 * (F 1) ^ 2 :=
    hpair _ (hF_s 0) _ (hF_s 1) (F.strictMono (show (0 : Fin 4) < 1 by decide))
  have hg12 : (F 1) ^ 3 < 4 * (F 2) ^ 2 :=
    hpair _ (hF_s 1) _ (hF_s 2) (F.strictMono (show (1 : Fin 4) < 2 by decide))
  have hg23 : (F 2) ^ 3 < 4 * (F 3) ^ 2 :=
    hpair _ (hF_s 2) _ (hF_s 3) (F.strictMono (show (2 : Fin 4) < 3 by decide))
  have h2_le_F0 : 2 ^ (e₂₀ - 1) ≤ F 0 :=
    Nat.le_of_dvd (hpos _ (hF_s 0)) (mem_filter.mp (hF_tier 0)).2
  have hdy_27 : (2 ^ (e₂₀ - 1)) ^ 27 < 4 ^ 19 * M ^ 8 := by
    have hF3_le : F 3 ≤ M := le_max' s (F 3) (hF_s 3)
    calc (2 ^ (e₂₀ - 1)) ^ 27 ≤ (F 0) ^ 27 := Nat.pow_le_pow_left h2_le_F0 27
      _ = ((F 0) ^ 3) ^ 9 := by ring
      _ < (4 * (F 1) ^ 2) ^ 9 := Nat.pow_lt_pow_left hg01 (by decide)
      _ = 4 ^ 9 * ((F 1) ^ 3) ^ 6 := by ring
      _ ≤ 4 ^ 9 * (4 * (F 2) ^ 2) ^ 6 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg12.le 6)
      _ = 4 ^ 15 * ((F 2) ^ 3) ^ 4 := by ring
      _ ≤ 4 ^ 15 * (4 * (F 3) ^ 2) ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg23.le 4)
      _ = 4 ^ 19 * (F 3) ^ 8 := by ring
      _ ≤ 4 ^ 19 * M ^ 8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF3_le 8)
  -- Coupled double-erase product bound on s₂ = (s.erase M).erase M₁
  let s₁ := s.erase M
  have hM_mem : M ∈ s := max'_mem s hs
  have hs₁_card : 3 ≤ s₁.card := by
    have h1 := card_erase_add_one hM_mem
    change s₁.card + 1 = s.card at h1
    omega
  have hs₁ : s₁.Nonempty := card_pos.mp (by omega)
  let M₁ := s₁.max' hs₁
  have hM₁_mem : M₁ ∈ s₁ := max'_mem s₁ hs₁
  let s₂ := s₁.erase M₁
  have hs₂_card : 2 ≤ s₂.card := by
    have h2 := card_erase_add_one hM₁_mem
    change s₂.card + 1 = s₁.card at h2
    omega
  have hs₂ : s₂.Nonempty := card_pos.mp (by omega)
  let M₂ := s₂.max' hs₂
  have hM₂_mem : M₂ ∈ s₂ := max'_mem s₂ hs₂
  have hM₁_lt_M : M₁ < M :=
    lt_of_le_of_ne (le_max' s M₁ (mem_of_mem_erase hM₁_mem)) (mem_erase.mp hM₁_mem).1
  have hM₂_lt_M₁ : M₂ < M₁ :=
    lt_of_le_of_ne (le_max' s₁ M₂ (mem_of_mem_erase hM₂_mem)) (mem_erase.mp hM₂_mem).1
  have hM₂_9 : M₂ ^ 9 < 1024 * M ^ 4 := by
    have hg1 : M₁ ^ 3 < 4 * M ^ 2 :=
      hpair M₁ (mem_of_mem_erase hM₁_mem) M hM_mem hM₁_lt_M
    have hg2 : M₂ ^ 3 < 4 * M₁ ^ 2 :=
      hpair M₂ (mem_of_mem_erase (mem_of_mem_erase hM₂_mem))
        M₁ (mem_of_mem_erase hM₁_mem) hM₂_lt_M₁
    calc M₂ ^ 9 = (M₂ ^ 3) ^ 3 := by ring
      _ < (4 * M₁ ^ 2) ^ 3 := Nat.pow_lt_pow_left hg2 (by decide)
      _ = 64 * (M₁ ^ 3) ^ 2 := by ring
      _ ≤ 64 * (4 * M ^ 2) ^ 2 :=
          Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hg1.le 2)
      _ = 1024 * M ^ 4 := by ring
  have hdvd_s₂ : 2 ^ (e₂₀ - 1) * inertBaseDebt x.den ∣ s₂.lcm id := hjoint_er2 M M₁
  have hlcm_dvd_prod : s₂.lcm id ∣ ∏ n ∈ s₂, n :=
    Finset.lcm_dvd fun a ha => Finset.dvd_prod_of_mem id ha
  have hprod_pos : 0 < ∏ n ∈ s₂, n :=
    prod_pos fun n hn => hpos n (mem_of_mem_erase (mem_of_mem_erase hn))
  have hJI_le_prod : 2 ^ (e₂₀ - 1) * inertBaseDebt x.den ≤ ∏ n ∈ s₂, n :=
    Nat.le_of_dvd hprod_pos (dvd_trans hdvd_s₂ hlcm_dvd_prod)
  have h4_s₂ : ∀ n ∈ s₂, 4 ≤ n :=
    fun n hn => h4 n (mem_of_mem_erase (mem_of_mem_erase hn))
  have hpair_s₂ : ∀ i ∈ s₂, ∀ j ∈ s₂, i < j → i ^ 3 < 4 * j ^ 2 :=
    fun i hi j hj hij =>
      hpair i (mem_of_mem_erase (mem_of_mem_erase hi))
        j (mem_of_mem_erase (mem_of_mem_erase hj)) hij
  have hJI_le_256 : 2 ^ (e₂₀ - 1) * inertBaseDebt x.den ≤ 256 * M₂ ^ 4 :=
    hJI_le_prod.trans (spaced_prod_le_256_pow4 hs₂ h4_s₂ hpair_s₂)
  have hjoint_ht : (2 ^ (e₂₀ - 1) * inertBaseDebt x.den) ^ 9 < (128 * M) ^ 16 := by
    calc (2 ^ (e₂₀ - 1) * inertBaseDebt x.den) ^ 9
        ≤ (256 * M₂ ^ 4) ^ 9 := Nat.pow_le_pow_left hJI_le_256 9
      _ = 256 ^ 9 * (M₂ ^ 9) ^ 4 := by ring
      _ < 256 ^ 9 * (1024 * M ^ 4) ^ 4 :=
          Nat.mul_lt_mul_of_pos_left
            (Nat.pow_lt_pow_left hM₂_9 (by decide)) (by norm_num)
      _ = (128 * M) ^ 16 := by ring
  exact ⟨s, hs, hcard, hsum, hjoint_prod, hjoint_er2, hdy_27, hjoint_ht⟩

/-- **Upper Erdős-Graham Window (`1 < x < 10 / 9 ⊂ [1, π²/6)`) Exponent-`9/4` & Multi-Inert
Amplification**: peels the initial root `1` at step `0` and transfers the full `(0, 1 / 9)`
inert-prime and multi-inert height bounds directly to `x ∈ (1, 10 / 9)`. -/
theorem upstream_upper_window_inert_bounds {x : ℚ} (hlo : 1 < x) (hhi : x < 10 / 9)
    {t : ℕ} (hhit : greedyUnitFractionRem {d : ℕ | IsSquare d} x t = 0) :
    ∃ r : ℕ, t = r + 1 ∧
      ∃ (s : Finset ℕ) (hs : s.Nonempty),
        s.card ≤ r + 1 ∧
        x = 1 + ∑ n ∈ s, 1 / (n : ℚ) ^ 2 ∧
        (∀ p : ℕ, p.Prime → p % 4 = 3 → Odd (x.den.factorization p) →
          p ^ (9 * ((x.den.factorization p + 1) / 2)) < 1024 * (s.max' hs) ^ 4) ∧
        (1 < inertBaseDebt x.den →
          (inertBaseDebt x.den) ^ 9 < (128 * (s.max' hs)) ^ 16) := by
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < x - 1 := by linarith
  have hy_small : x - 1 < 1 / 9 := by linarith
  rw [← sqAvail_empty] at hhit
  obtain ⟨m, hm_pos, _, hpick, _, hmin⟩ := least_sqAvail_root ∅ hx_pos
  have hm1 : m = 1 := by
    by_contra hne
    have hgt1 : 1 < m := by omega
    have hlt := hmin 1 hgt1 (notMem_empty 1)
    have h1_lt : 1 / x < 1 := by
      rw [div_lt_iff₀ hx_pos]
      linarith
    rw [Nat.cast_one, one_pow] at hlt
    linarith
  subst hm1
  cases t with
  | zero =>
    rw [greedyUnitFractionRem, if_neg (not_le.mpr hx_pos)] at hhit
    dsimp only at hhit
    rw [hpick] at hhit
    norm_num at hhit
    linarith
  | succ r =>
    rw [greedyUnitFractionRem, if_neg (not_le.mpr hx_pos)] at hhit
    dsimp only at hhit
    rw [hpick, sqAvail_diff] at hhit
    have h1_one : (1 / ((1 ^ 2 : ℕ) : ℚ)) = 1 := by norm_num
    rw [h1_one] at hhit
    -- Since `x - 1 < 1 / 9`, every root chosen from `SqAvail {1}` is `≥ 4`, matching `SqAvail ∅`!
    have hsame : ∀ (u : ℕ) (U₁ U₂ : Finset ℕ) (y : ℚ),
        0 ≤ y → y < 1 / 9 → (∀ k : ℕ, 4 ≤ k → (k ∈ U₁ ↔ k ∈ U₂)) →
        greedyUnitFractionRem (SqAvail U₁) y u =
          greedyUnitFractionRem (SqAvail U₂) y u := by
      intro u
      induction u with
      | zero =>
        intro U₁ U₂ y hy0 hys hUeq
        rcases hy0.eq_or_lt with rfl | hyp
        · simp [greedyUnitFractionRem]
        · obtain ⟨m₁, _, hm1_not, hp1, hge1, hmin1⟩ := least_sqAvail_root U₁ hyp
          obtain ⟨m₂, _, hm2_not, hp2, hge2, hmin2⟩ := least_sqAvail_root U₂ hyp
          have hm1_4 : 4 ≤ m₁ := by
            by_contra! hlt
            have hle3 : (m₁ : ℚ) ≤ 3 := by exact_mod_cast (show m₁ ≤ 3 by omega)
            have : (9 : ℚ) < 1 / y := by rw [lt_div_iff₀ hyp]; linarith
            nlinarith
          have hm2_4 : 4 ≤ m₂ := by
            by_contra! hlt
            have hle3 : (m₂ : ℚ) ≤ 3 := by exact_mod_cast (show m₂ ≤ 3 by omega)
            have : (9 : ℚ) < 1 / y := by rw [lt_div_iff₀ hyp]; linarith
            nlinarith
          have hm_eq : m₁ = m₂ := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hnot2 : m₁ ∉ U₂ := fun hm => hm1_not ((hUeq m₁ hm1_4).mpr hm)
              exact (hmin2 m₁ hlt hnot2).not_ge hge1
            · have hnot1 : m₂ ∉ U₁ := fun hm => hm2_not ((hUeq m₂ hm2_4).mp hm)
              exact (hmin1 m₂ hgt hnot1).not_ge hge2
          subst hm_eq
          rw [greedyUnitFractionRem, if_neg (not_le.mpr hyp),
            greedyUnitFractionRem, if_neg (not_le.mpr hyp)]
          dsimp only
          rw [hp1, hp2]
      | succ u' ih =>
        intro U₁ U₂ y hy0 hys hUeq
        rcases hy0.eq_or_lt with rfl | hyp
        · simp [greedyUnitFractionRem]
        · obtain ⟨m₁, _, hm1_not, hp1, hge1, hmin1⟩ := least_sqAvail_root U₁ hyp
          obtain ⟨m₂, _, hm2_not, hp2, hge2, hmin2⟩ := least_sqAvail_root U₂ hyp
          have hm1_4 : 4 ≤ m₁ := by
            by_contra! hlt
            have hle3 : (m₁ : ℚ) ≤ 3 := by exact_mod_cast (show m₁ ≤ 3 by omega)
            have : (9 : ℚ) < 1 / y := by rw [lt_div_iff₀ hyp]; linarith
            nlinarith
          have hm2_4 : 4 ≤ m₂ := by
            by_contra! hlt
            have hle3 : (m₂ : ℚ) ≤ 3 := by exact_mod_cast (show m₂ ≤ 3 by omega)
            have : (9 : ℚ) < 1 / y := by rw [lt_div_iff₀ hyp]; linarith
            nlinarith
          have hm_eq : m₁ = m₂ := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hnot2 : m₁ ∉ U₂ := fun hm => hm1_not ((hUeq m₁ hm1_4).mpr hm)
              exact (hmin2 m₁ hlt hnot2).not_ge hge1
            · have hnot1 : m₂ ∉ U₁ := fun hm => hm2_not ((hUeq m₂ hm2_4).mp hm)
              exact (hmin1 m₂ hgt hnot1).not_ge hge2
          subst hm_eq
          rw [greedyUnitFractionRem, if_neg (not_le.mpr hyp),
            greedyUnitFractionRem, if_neg (not_le.mpr hyp)]
          dsimp only
          rw [hp1, hp2, sqAvail_diff, sqAvail_diff, Nat.cast_pow]
          have hm2_pos : (0 : ℚ) < (m₁ : ℚ) ^ 2 := by positivity
          have hy'_nonneg : 0 ≤ y - 1 / (m₁ : ℚ) ^ 2 := by
            rw [sub_nonneg, div_le_iff₀ hm2_pos]
            have := (div_le_iff₀ hyp).mp hge1
            linarith
          have hy'_small : y - 1 / (m₁ : ℚ) ^ 2 < 1 / 9 := by
            have : (0 : ℚ) < 1 / (m₁ : ℚ) ^ 2 := by positivity
            linarith
          refine ih (insert m₁ U₁) (insert m₁ U₂) _ hy'_nonneg hy'_small fun k hk => ?_
          simp only [mem_insert]
          rw [hUeq k hk]
    have hhit_y : greedyUnitFractionRem {d : ℕ | IsSquare d} (x - 1) r = 0 := by
      rw [← sqAvail_empty, ← hsame r {1} ∅ (x - 1) hy_pos.le hy_small]
      · exact hhit
      · intro k hk
        simp only [mem_singleton, notMem_empty, iff_false]
        omega
    have hden_eq : (x - 1).den = x.den := by
      let y := x - 1
      have hx_div := rat_eq_natAbs_div_den hx_pos
      have hy_div := rat_eq_natAbs_div_den hy_pos
      have hb0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_pos.ne'
      have hb1 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_pos.ne'
      have hden_lt_num : x.den < x.num.natAbs := by
        have hq : (x.den : ℚ) < (x.num.natAbs : ℚ) := by
          have h1' : (1 : ℚ) < ((x.num.natAbs : ℕ) : ℚ) / (x.den : ℚ) := hx_div ▸ hlo
          have hb_pos : (0 : ℚ) < x.den := Nat.cast_pos.mpr x.den_pos
          have := (lt_div_iff₀ hb_pos).mp h1'
          linarith
        exact_mod_cast hq
      have hcross_q :
          ((y.num.natAbs : ℕ) : ℚ) * (x.den : ℚ) =
            ((x.num.natAbs - x.den : ℕ) : ℚ) * (y.den : ℚ) := by
        have hcast_sub : ((x.num.natAbs - x.den : ℕ) : ℚ) =
            ((x.num.natAbs : ℕ) : ℚ) - (x.den : ℚ) :=
          Nat.cast_sub hden_lt_num.le
        have heq_y : ((y.num.natAbs : ℕ) : ℚ) / (y.den : ℚ) =
            ((x.num.natAbs - x.den : ℕ) : ℚ) / (x.den : ℚ) := by
          rw [← hy_div, hcast_sub, sub_div, div_self hb0, ← hx_div]
        exact (div_eq_div_iff hb1 hb0).mp heq_y
      have hcross_nat : y.num.natAbs * x.den = (x.num.natAbs - x.den) * y.den := by
        exact_mod_cast hcross_q
      have hdvd1 : y.den ∣ x.den := by
        refine y.reduced.symm.dvd_of_dvd_mul_left ⟨x.num.natAbs - x.den, ?_⟩
        linarith
      have hcop2 : Nat.Coprime (x.num.natAbs - x.den) x.den := by
        rw [Nat.coprime_iff_gcd_eq_one]
        apply Nat.eq_one_of_dvd_one
        rw [← x.reduced.gcd_eq_one]
        have hg_sub : Nat.gcd (x.num.natAbs - x.den) x.den ∣ (x.num.natAbs - x.den) :=
          Nat.gcd_dvd_left _ _
        have hg_den : Nat.gcd (x.num.natAbs - x.den) x.den ∣ x.den :=
          Nat.gcd_dvd_right _ _
        have hg_num : Nat.gcd (x.num.natAbs - x.den) x.den ∣ x.num.natAbs := by
          have hadd := Nat.dvd_add hg_sub hg_den
          rw [Nat.sub_add_cancel hden_lt_num.le] at hadd
          exact hadd
        exact Nat.dvd_gcd hg_num hg_den
      have hdvd2 : x.den ∣ y.den := by
        refine hcop2.symm.dvd_of_dvd_mul_left ⟨y.num.natAbs, ?_⟩
        linarith
      exact Nat.dvd_antisymm hdvd1 hdvd2
    obtain ⟨s, hs, hcard, hsum, hsingle, hmulti⟩ :=
      upstream_inert_height_bounds hy_pos hy_small hhit_y
    rw [hden_eq] at hsingle hmulti
    refine ⟨r, rfl, s, hs, hcard, ?_, fun p hp h3 hodd => (hsingle p hp h3 hodd).1, hmulti⟩
    linarith

end SqInertUpstream

#print axioms SqInertUpstream.sqAvail_empty
#print axioms SqInertUpstream.mem_sqAvail_iff
#print axioms SqInertUpstream.sqAvail_diff
#print axioms SqInertUpstream.least_sqAvail_root
#print axioms SqInertUpstream.greedy_sqAvail_rem_nonneg
#print axioms SqInertUpstream.upstream_sq_rem_nonneg
#print axioms SqInertUpstream.extract_sqAvail_trace
#print axioms SqInertUpstream.extract_upstream_trace
#print axioms SqInertUpstream.extract_spaced_sqAvail
#print axioms SqInertUpstream.extract_spaced_upstream_trace
#print axioms SqInertUpstream.extract_tight_spaced_sqAvail
#print axioms SqInertUpstream.extract_tight_spaced_upstream_trace
#print axioms SqInertUpstream.rat_eq_natAbs_div_den
#print axioms SqInertUpstream.clear_rat_sum_squares
#print axioms SqInertUpstream.binary_anisotropic_mod_p
#print axioms SqInertUpstream.odd_valuation_two_copy_law
#print axioms SqInertUpstream.odd_inert_valuation_law
#print axioms SqInertUpstream.escalated_three_mod_nine_rigidity
#print axioms SqInertUpstream.upstream_odd_inert_pos_zero_one
#print axioms SqInertUpstream.upstream_odd_inert_three_top_roots
#print axioms SqInertUpstream.upstream_odd_inert_pos_two
#print axioms SqInertUpstream.odd_natCast_sq_mod8
#print axioms SqInertUpstream.natCast_sq_mod4
#print axioms SqInertUpstream.dyadic_seven_mod_eight_law
#print axioms SqInertUpstream.upstream_dyadic_seven_pos_two
#print axioms SqInertUpstream.upstream_odd_seven_pos_three
#print axioms SqInertUpstream.inertBaseDebt_pos
#print axioms SqInertUpstream.inertBaseDebt_odd
#print axioms SqInertUpstream.inertBaseDebt_factorization
#print axioms SqInertUpstream.fullOddValProductDebt_pos
#print axioms SqInertUpstream.fullOddValProductDebt_factorization
#print axioms SqInertUpstream.multi_inert_divisibility_of_sum
#print axioms SqInertUpstream.upstream_multi_inert_divisibility
#print axioms SqInertUpstream.spaced_prod_mul_min_sq_le_aux
#print axioms SqInertUpstream.spaced_prod_mul_min_sq_le
#print axioms SqInertUpstream.spaced_card_le_eight_of_max_lt_256
#print axioms SqInertUpstream.spaced_prod_le_256_pow4_aux
#print axioms SqInertUpstream.spaced_prod_le_256_pow4
#print axioms SqInertUpstream.upstream_inert_height_bounds
#print axioms SqInertUpstream.upstream_inert_tight_height_bounds
#print axioms SqInertUpstream.upstream_dyadic_inert_coupled_bounds
#print axioms SqInertUpstream.upstream_upper_window_inert_bounds
