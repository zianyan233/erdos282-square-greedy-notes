import InertDebt
import ResidueDebt

/-! # Old inert debts are included in the reduced remainder charge

If one or two roots attain an inert record at a cut, the full squared
power persists in the denominator of the remainder. A solitary record
also forces the local nonsquare test. Thus the two debt bounds already
overlap, and their products must not be charged independently.
-/

namespace OMA.DebtBridge

open OMA.TerminalLCM OMA.InertDebt Finset

variable {ι : Type*} {s : Finset ι} {n : ι → ℕ}
    {P q a b p L S : ℕ}

/-- The maximum defined by unit weights equals the maximum defined by
the root factorization. -/
theorem maxima_eq (hp : p.Prime) (hn : ∀ j ∈ s, n j ≠ 0) :
    maxima s n (s.lcm n) p = copies s n p (level s n p) := by
  have hL := lcm_ne_zero_iff.mpr hn
  ext j
  simp only [maxima, copies, mem_filter]
  refine and_congr_right fun hj => ?_
  have hd : n j ∣ s.lcm n := dvd_lcm hj
  have hz : s.lcm n / n j ≠ 0 := by
    intro h
    have he := Nat.mul_div_cancel' hd
    rw [h, mul_zero] at he
    exact hL he.symm
  rw [hp.dvd_iff_one_le_factorization hz, Nat.factorization_div hd, Finsupp.tsub_apply]
  unfold level
  omega

/-- The prefix contributes a sum of squares S at scale L². -/
theorem identity (hq : q ≠ 0) (hb : b ≠ 0) (hn : ∀ j ∈ s, n j ≠ 0)
    (heq : (P:ℚ)/q = (∑ j ∈ s, 1/(n j:ℚ)^2) + (a:ℚ)/b) :
    q * b * (∑ j ∈ s, (s.lcm n / n j)^2) + q * a * (s.lcm n)^2 =
      P * b * (s.lcm n)^2 := by
  let L := s.lcm n
  have hscale : (∑ j ∈ s, ((L / n j : ℕ):ℚ)^2) =
      (L:ℚ)^2 * ∑ j ∈ s, 1/(n j:ℚ)^2 := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro j hj
    have hd : n j ∣ L := dvd_lcm hj
    have hnj := hn _ hj
    rw [Nat.cast_div hd (by positivity : (n j:ℚ) ≠ 0)]
    ring
  have hi : (q:ℚ) * b * (∑ j ∈ s, ((L / n j : ℕ):ℚ)^2) + q * a * (L:ℚ)^2 =
      P * b * (L:ℚ)^2 := by
    rw [hscale]
    field_simp at heq
    linear_combination - (L:ℚ)^2 * heq
  exact_mod_cast hi

/-- An uncanceled prefix sum at p makes the reduced denominator carry
exactly twice the exponent in the prefix LCM. -/
theorem full (hq : q ≠ 0) (hb : b ≠ 0)
    (hL : L ≠ 0) (hc : a.Coprime b) (hpq : ¬ p ∣ q) (hS : ¬ p ∣ S)
    (h : q * b * S + q * a * L^2 = P * b * L^2) :
    b.factorization p = 2 * L.factorization p := by
  have hd : b ∣ q * L^2 := by
    apply hc.symm.dvd_of_dvd_mul_right
    rw [mul_right_comm q]
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_left b q) S)).mp
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hu := (Nat.factorization_le_iff_dvd hb
    (mul_ne_zero hq (pow_ne_zero 2 hL))).mpr hd p
  simp [Nat.factorization_mul hq (pow_ne_zero 2 hL),
    Nat.factorization_eq_zero_of_not_dvd hpq] at hu
  have hd' : L^2 ∣ q * b * S := by
    apply (Nat.dvd_add_left (dvd_mul_left (L^2) (q*a))).mp
    rw [h]
    exact dvd_mul_left _ _
  have hS' : S ≠ 0 := fun hzero => hS (hzero ▸ dvd_zero _)
  have hl := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hL)
    (mul_ne_zero (mul_ne_zero hq hb) hS')).mpr hd' p
  simp [Nat.factorization_mul (mul_ne_zero hq hb) hS', Nat.factorization_mul hq hb,
    Nat.factorization_eq_zero_of_not_dvd hpq,
    Nat.factorization_eq_zero_of_not_dvd hS] at hl
  exact le_antisymm hu hl

/-- Dividing the identity by p^(2e) gives a relation in the unit parts. -/
theorem units (p : ℕ) (hf : b.factorization p = 2 * L.factorization p)
    (h : q * b * S + q * a * L^2 = P * b * L^2) :
    q * ordCompl[p] b * S + q * a * (ordCompl[p] L)^2 =
      P * b * (ordCompl[p] L)^2 := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.ordProj_pos b p)
  have hL : ordProj[p] b * (ordCompl[p] L)^2 = L^2 := by
    conv_rhs => rw [← Nat.ordProj_mul_ordCompl_eq_self L p]
    rw [mul_pow]
    have he : ordProj[p] b = (ordProj[p] L)^2 := by
      rw [hf, ← pow_mul, mul_comm]
    rw [he]
  calc
    _ = q * (ordProj[p] b * ordCompl[p] b) * S +
        q * a * (ordProj[p] b * (ordCompl[p] L)^2) := by ring
    _ = P * b * (ordProj[p] b * (ordCompl[p] L)^2) := by
        rw [Nat.ordProj_mul_ordCompl_eq_self, hL, h]
    _ = _ := by ring

/-- The residue of the remainder is minus a nonzero square at a solitary
inert record, hence cannot itself be a square. -/
theorem nonsquare (hp : p.Prime) (h3 : p % 4 = 3) (hpq : ¬ p ∣ q)
    (hb : b ≠ 0) (hd : p ∣ b) (hf : b.factorization p = 2 * L.factorization p)
    (h : q * b * (∑ j ∈ s, (L / n j)^2) + q * a * L^2 = P * b * L^2)
    (hc : (maxima s n L p).card = 1) :
    ¬ IsSquare ((a : ZMod p) * (ordCompl[p] b : ℕ)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hb0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hq0 : (q : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hpq
  have hm : (q : ZMod p) * (ordCompl[p] b : ℕ) *
      (∑ j ∈ s, (↑(L / n j : ℕ) : ZMod p)^2) +
      q * a * (↑(ordCompl[p] L : ℕ) : ZMod p)^2 = 0 := by
    simpa [hb0] using congrArg (Nat.cast : ℕ → ZMod p) (units p hf h)
  rw [mul_assoc, mul_assoc, ← mul_add] at hm
  have hm' := (mul_eq_zero.mp hm).resolve_left hq0
  have hs : (∑ j ∈ s, (↑(L / n j : ℕ) : ZMod p)^2) =
      ∑ j ∈ maxima s n L p, (↑(L / n j : ℕ) : ZMod p)^2 := by
    unfold maxima
    rw [sum_filter]
    refine sum_congr rfl ?_
    intro j _
    by_cases hd' : p ∣ L / n j
    · simp [hd', (ZMod.natCast_eq_zero_iff _ _).mpr hd']
    · simp [hd']
  obtain ⟨i,hi⟩ := card_eq_one.mp hc
  rw [hs, hi, sum_singleton] at hm'
  have hi' : i ∈ maxima s n L p := by rw [hi]; simp
  have hu : (↑(L / n i : ℕ) : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (mem_filter.mp hi').2
  have hv : (↑(ordCompl[p] b : ℕ) : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_ordCompl hp hb)
  rintro ⟨w,hw⟩
  apply mul_ne_zero hv hu
  apply binary (y := w * (↑(ordCompl[p] L : ℕ) : ZMod p)) hp h3
  rw [mul_pow w, pow_two w, ← hw]
  linear_combination (↑(ordCompl[p] b : ℕ) : ZMod p) * hm'

/-- Exact local bridge for a positive solitary or paired record. -/
theorem preserved (hq : q ≠ 0) (hb : b ≠ 0) (hc : a.Coprime b)
    (hn : ∀ j ∈ s, n j ≠ 0)
    (heq : (P:ℚ)/q = (∑ j ∈ s, 1/(n j:ℚ)^2) + (a:ℚ)/b)
    (hp : p.Prime) (h3 : p % 4 = 3) (hpq : ¬ p ∣ q)
    (he : 0 < level s n p) (hcount : count s n p ≤ 2) :
    b.factorization p = 2 * level s n p ∧
      (count s n p = 1 → ¬ IsSquare ((a : ZMod p) * (ordCompl[p] b : ℕ))) := by
  have hL := lcm_ne_zero_iff.mpr hn
  have hd := (hp.dvd_iff_one_le_factorization hL).mpr he
  have hm : (maxima s n (s.lcm n) p).card = count s n p := by
    rw [maxima_eq hp hn]; rfl
  have hS : ¬ p ∣ ∑ j ∈ s, (s.lcm n / n j)^2 := by
    intro hs
    have hh := (maxima_many hp hL rfl hd hs).2 h3
    omega
  have h := identity hq hb hn heq
  have hf := full hq hb hL hc hpq hS h
  refine ⟨hf, fun hsol => nonsquare hp h3 hpq hb ?_ hf h (hm.trans hsol)⟩
  rw [hp.dvd_iff_one_le_factorization hb, hf]
  unfold level at he
  omega

/-- The charge of a reduced remainder contains every prefix debt. -/
theorem dominates (hq : q ≠ 0) (hb : b ≠ 0) (hc : a.Coprime b)
    (hn : ∀ j ∈ s, n j ≠ 0)
    (heq : (P:ℚ)/q = (∑ j ∈ s, 1/(n j:ℚ)^2) + (a:ℚ)/b) :
    D₂ q s n ^ 2 * D₁ q s n ∣ OMA.ResidueDebt.debt a b := by
  have h2 : D₂ q s n ≠ 0 := debt_ne _ _ _ _
  have h1 : D₁ q s n ≠ 0 := debt_ne _ _ _ _
  have hd : OMA.ResidueDebt.debt a b ≠ 0 := build_ne _ _
  apply (Nat.factorization_prime_le_iff_dvd
    (mul_ne_zero (pow_ne_zero 2 h2) h1) hd).mp
  intro p hp
  rw [Nat.factorization_mul (pow_ne_zero 2 h2) h1, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    debt_exp _ _ _ _ hp, debt_exp _ _ _ _ hp, OMA.ResidueDebt.debt_exp _ _ hp]
  by_cases hh : p % 4 = 3 ∧ ¬ p ∣ q ∧ 0 < level s n p ∧ count s n p ≤ 2
  · obtain ⟨h3, hpq, he, hcount⟩ := hh
    obtain ⟨hf, hns⟩ := preserved hq hb hc hn heq hp h3 hpq he hcount
    have hheight : OMA.ResidueDebt.height b p = level s n p := by
      unfold OMA.ResidueDebt.height
      omega
    have heven : ¬ b.factorization p % 2 = 1 := by omega
    have hp2 : p ≠ 2 := by omega
    rw [hheight, OMA.ResidueDebt.copies, if_neg heven, if_neg hp2]
    by_cases hsol : count s n p = 1
    · simp [if_neg (hns hsol), hsol, h3, hpq]
    · split_ifs <;> omega
  · split_ifs <;> omega

/-- The prefix obligation and the extra cost of higher powers in the
suffix are compatible factors of one product. -/
theorem with_growth {t : Finset ι} (hq : q ≠ 0) (hb : b ≠ 0) (hc : a.Coprime b)
    (hn : ∀ j ∈ s, n j ≠ 0) (ht : ∀ j ∈ t, n j ≠ 0)
    (heq : (P:ℚ)/q = (∑ j ∈ s, 1/(n j:ℚ)^2) + (a:ℚ)/b)
    (hrem : (a:ℚ)/b = ∑ j ∈ t, 1/(n j:ℚ)^2) :
    D₂ q s n ^ 2 * D₁ q s n * OMA.ResidueDebt.growth b (t.lcm n) ∣ t.prod n :=
  (mul_dvd_mul (dominates hq hb hc hn heq) (dvd_refl _)).trans
    (OMA.ResidueDebt.product hb hc ht hrem)

end OMA.DebtBridge
