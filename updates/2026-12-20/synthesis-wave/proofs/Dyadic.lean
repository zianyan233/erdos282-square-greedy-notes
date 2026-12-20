import ResidueDebt

/-! # A four-term lower bound from the dyadic residue

If the reduced denominator has 2-adic exponent 2e and the scaled unit is
7 modulo 8, then at least four roots are needed. Their product contains
at least 4e-1 factors of 2. For e = 6 this gives the exponent 23.
-/

namespace OMA.Dyadic
open OMA.TerminalLCM OMA.ResidueDebt Finset

variable {ι : Type*} {s : Finset ι} {n : ι → ℕ} {a b L e : ℕ}

theorem odd_sq {x : ℕ} (h : ¬ 2 ∣ x) : (x : ZMod 8)^2 = 1 := by
  have hu : ∀ z : ZMod 8, (2*z+1)^2 = 1 := by decide
  rw [show x = 2*(x/2)+1 by omega]
  push_cast
  exact hu _

/-- At the minimum exponent the sum of cleared squares is 7 modulo 8,
so the number of terms with maximal dyadic exponent is 3 modulo 4. -/
theorem at_minimum (hb : b ≠ 0) (hL : L ≠ 0)
    (h : b * (∑ j ∈ s, (L / n j)^2) = a * L^2)
    (hf : b.factorization 2 = 2 * L.factorization 2)
    (hu : (a:ZMod 8) * (ordCompl[2] b : ℕ) = 7) :
    (∑ j ∈ s, (↑(L / n j : ℕ) : ZMod 8)^2) = 7 ∧
      3 ≤ (maxima s n L 2).card := by
  have hz := scale 2 h hf.le
  rw [← hf, Nat.sub_self, pow_zero, mul_one] at hz
  have hz' := congrArg (Nat.cast : ℕ → ZMod 8) hz
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    odd_sq (Nat.not_dvd_ordCompl Nat.prime_two hL), mul_one] at hz'
  have hsum : (↑(∑ j ∈ s, (L / n j)^2 : ℕ) : ZMod 8) = 7 := by
    rw [← hu, ← hz', mul_right_comm, ← sq,
      odd_sq (Nat.not_dvd_ordCompl Nat.prime_two hb), one_mul]
  refine ⟨by simpa using hsum, ?_⟩
  have h4 := congrArg (ZMod.castHom (show 4 ∣ 8 by decide) (ZMod 4)) hsum
  rw [map_natCast, map_ofNat, dyadic_count] at h4
  by_contra! hsmall
  interval_cases (maxima s n L 2).card <;> revert h4 <;> decide

/-- With only three maximal terms, a fourth must reach the preceding
level to account for the extra 4 modulo 8. -/
theorem fourth (hn : ∀ j ∈ s, n j ≠ 0) (hL : s.lcm n = L)
    (hs : (∑ j ∈ s, (↑(L / n j : ℕ) : ZMod 8)^2) = 7)
    (hm : (maxima s n L 2).card = 3) :
    ∃ j ∈ s, j ∉ maxima s n L 2 ∧ L.factorization 2 ≤ (n j).factorization 2 + 1 := by
  by_contra! hno
  have hsum : (∑ j ∈ s, (↑(L / n j : ℕ) : ZMod 8)^2) =
      ((maxima s n L 2).card : ZMod 8) := by
    calc
      _ = ∑ _j ∈ maxima s n L 2, (1:ZMod 8) := by
        unfold maxima
        rw [sum_filter]
        refine sum_congr rfl ?_
        intro j hj
        split_ifs with h
        · have hh := hno j hj (fun hm => (mem_filter.mp hm).2 h)
          have hd : n j ∣ L := hL ▸ dvd_lcm hj
          have hz : L / n j ≠ 0 := by
            have hne : L ≠ 0 := hL ▸ lcm_ne_zero_iff.mpr hn
            intro hzero
            have hel := Nat.mul_div_cancel' hd
            rw [hzero, mul_zero] at hel
            exact hne hel.symm
          have hd4 : 2^2 ∣ L / n j := by
            rw [Nat.prime_two.pow_dvd_iff_le_factorization hz,
              Nat.factorization_div hd, Finsupp.tsub_apply]
            omega
          obtain ⟨u, hu⟩ := hd4
          rw [hu, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow,
            show ((2:ZMod 8)^2)^2 = 0 by decide, zero_mul]
        · exact odd_sq h
      _ = _ := by simp
  rw [hs,hm] at hsum
  exact (by decide : (7:ZMod 8) ≠ (↑(3:ℕ):ZMod 8)) hsum

/-- A uniform obstruction for every finite suffix whose reduced residue
is seven modulo eight after scaling out the squared dyadic denominator. -/
theorem four (hb : b ≠ 0) (hc : a.Coprime b) (hn : ∀ j ∈ s, n j ≠ 0)
    (heq : (a:ℚ)/b = ∑ j ∈ s, 1/(n j:ℚ)^2)
    (heven : b.factorization 2 = 2*e)
    (hu : (a:ZMod 8) * (ordCompl[2] b : ℕ) = 7) :
    4 ≤ s.card ∧ 2^(4*e-1) ∣ s.prod n := by
  classical
  let L := s.lcm n
  let M := maxima s n L 2
  have hL : L ≠ 0 := lcm_ne_zero_iff.mpr hn
  have hd : ∀ j ∈ s, n j ∣ L := fun _ hj => dvd_lcm hj
  have h := OMA.TerminalLCM.clear hb hL hd heq
  have hle : b.factorization 2 ≤ 2 * L.factorization 2 := by
    simpa using (Nat.factorization_le_iff_dvd hb (pow_ne_zero 2 hL)).mpr
      (denominator_dvd hb hL hc hd heq) 2
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (prod_ne_zero_iff.mpr hn)]
  have hsub : M ⊆ s := filter_subset ..
  have hm4 (hm : 4 ≤ M.card) :
      4 ≤ s.card ∧ 4*e-1 ≤ (s.prod n).factorization 2 := by
    refine ⟨hm.trans (card_le_card hsub), ?_⟩
    exact (Nat.sub_le _ _).trans ((Nat.mul_le_mul hm (show e ≤ L.factorization 2 by omega)).trans
      (charge 2 hL rfl))
  rcases hle.eq_or_lt with hf | hlt
  · obtain ⟨hs, hm⟩ := at_minimum hb hL h hf hu
    have he : L.factorization 2 = e := by omega
    change 3 ≤ M.card at hm
    rcases hm.eq_or_lt with h3 | h4
    · obtain ⟨j,hj,hjM,hv⟩ := fourth hn rfl hs h3.symm
      have hsub' : insert j M ⊆ s := insert_subset hj hsub
      have hsize := card_le_card hsub'
      rw [card_insert_of_notMem hjM, ← h3] at hsize
      refine ⟨hsize, ?_⟩
      have hw : 3*e ≤ ∑ i ∈ M, (n i).factorization 2 := by
        calc
          _ = ∑ _i ∈ M, e := by simp [← h3]
          _ ≤ _ := by
            apply sum_le_sum
            intro i hi
            obtain ⟨hi,hu'⟩ := mem_filter.mp hi
            have hz := Nat.factorization_eq_zero_of_not_dvd hu'
            rw [Nat.factorization_div (hd i hi), Finsupp.tsub_apply] at hz
            omega
      rw [Nat.factorization_prod_apply hn]
      apply le_trans _ (sum_le_sum_of_subset hsub')
      rw [sum_insert hjM]
      change L.factorization 2 ≤ (n j).factorization 2 + 1 at hv
      change 4*e-1 ≤ (n j).factorization 2 + ∑ i ∈ M, (n i).factorization 2
      omega
    · exact hm4 h4
  · exact hm4 (raised Nat.prime_two hb hL rfl h (by unfold height; omega))

end OMA.Dyadic
