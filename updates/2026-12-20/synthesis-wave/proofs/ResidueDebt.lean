import TerminalLCM

/-!
# Obligations visible from a reduced remainder

Given a finite reciprocal-square sum a/b, the unit part of the denominator
and the numerator determine how many roots must carry each prime power.
Any increase beyond the minimum exponent has its own cost. The indices
here may be the suffix after any cut, with no greedy hypotheses.
-/

namespace OMA.ResidueDebt

open OMA.TerminalLCM

variable {ι : Type*} {s : Finset ι} {n : ι → ℕ} {a b L p S : ℕ}

/-- The cleared sum after removing all factors of p from b and L. -/
theorem scale (p : ℕ) (h : b * S = a * L^2)
    (hle : b.factorization p ≤ 2 * L.factorization p) :
    ordCompl[p] b * S =
      a * (ordCompl[p] L)^2 * p^(2 * L.factorization p - b.factorization p) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.ordProj_pos b p)
  calc
    _ = b * S := by rw [← mul_assoc, Nat.ordProj_mul_ordCompl_eq_self]
    _ = a * (ordProj[p] L * ordCompl[p] L)^2 := by
      rw [Nat.ordProj_mul_ordCompl_eq_self,h]
    _ = a * (ordCompl[p] L)^2 * p^(L.factorization p * 2) := by
      rw [mul_pow, pow_mul]; ring
    _ = _ := by
      have hex : p^(L.factorization p * 2) =
          p^(b.factorization p) * p^(2 * L.factorization p - b.factorization p) := by
        rw [← pow_add, Nat.add_sub_of_le hle, mul_comm]
      rw [hex]
      ring

/-- A solitary maximizing root forces a square residue. -/
theorem solitary_square (hp : p.Prime) (hL : L ≠ 0)
    (h : b * (∑ i ∈ s, (L / n i)^2) = a * L^2)
    (hf : b.factorization p = 2 * L.factorization p)
    (hc : (maxima s n L p).card = 1) :
    IsSquare ((a : ZMod p) * (ordCompl[p] b : ℕ)) := by
  let : Fact p.Prime := ⟨hp⟩
  have he := scale p h hf.le
  rw [← hf, Nat.sub_self, pow_zero, mul_one] at he
  have hm : (↑(ordCompl[p] b : ℕ) : ZMod p) *
      (∑ i ∈ s, (↑(L / n i : ℕ) : ZMod p)^2) =
        (a : ZMod p) * (↑(ordCompl[p] L : ℕ) : ZMod p)^2 := by
    simpa using congrArg (Nat.cast : ℕ → ZMod p) he
  have hs : (∑ i ∈ s, (↑(L / n i : ℕ) : ZMod p)^2) =
      ∑ i ∈ maxima s n L p, (↑(L / n i : ℕ) : ZMod p)^2 := by
    unfold maxima
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hd : p ∣ L / n i
    · simp [hd, (ZMod.natCast_eq_zero_iff _ _).mpr hd]
    · simp [hd]
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
  rw [hs,hi,Finset.sum_singleton] at hm
  have hu : (↑(ordCompl[p] L : ℕ) : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_ordCompl hp hL)
  refine ⟨↑(ordCompl[p] b : ℕ) * ↑(L / n i : ℕ) / ↑(ordCompl[p] L : ℕ), ?_⟩
  rw [← pow_two,div_pow,eq_div_iff (pow_ne_zero _ hu)]
  linear_combination - (↑(ordCompl[p] b : ℕ) : ZMod p) * hm

theorem dyadic_square (x : ℕ) : (x : ZMod 4)^2 = if ¬ 2 ∣ x then 1 else 0 := by
  by_cases hd : 2 ∣ x
  · rw [if_neg (not_not.mpr hd)]
    obtain ⟨y,hy⟩ := hd
    rw [hy]
    push_cast
    rw [mul_pow, show (2:ZMod 4)^2 = 0 by decide, zero_mul]
  · have ho : ∃ y, x = 2*y+1 := ⟨x/2, by omega⟩
    obtain ⟨y,hy⟩ := ho
    rw [if_pos hd,hy]
    push_cast
    calc
      _ = (4:ZMod 4) * ((y:ZMod 4)^2 + y) + 1 := by ring
      _ = 1 := by rw [show (4:ZMod 4) = 0 by decide, zero_mul, zero_add]

/-- Every maximal dyadic term contributes one modulo four. -/
theorem dyadic_count (s : Finset ι) (n : ι → ℕ) (L : ℕ) :
    ((∑ i ∈ s, (L / n i)^2 : ℕ) : ZMod 4) = ((maxima s n L 2).card : ZMod 4) := by
  rw [Nat.cast_sum]
  simp_rw [Nat.cast_pow, dyadic_square]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- Counting maximal roots modulo four also sees the first two bits
of cancellation. -/
theorem dyadic_formula (hb : b ≠ 0) (hL : L ≠ 0)
    (h : b * (∑ i ∈ s, (L / n i)^2) = a * L^2)
    (hle : b.factorization 2 ≤ 2 * L.factorization 2) :
    ((maxima s n L 2).card : ZMod 4) =
      (a : ZMod 4) * (ordCompl[2] b : ℕ) * 2^(2 * L.factorization 2 - b.factorization 2) := by
  have hs := congrArg (Nat.cast : ℕ → ZMod 4) (scale 2 h hle)
  rw [Nat.cast_mul,dyadic_count,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
    dyadic_square,if_pos (Nat.not_dvd_ordCompl Nat.prime_two hL),mul_one,Nat.cast_pow,
    Nat.cast_ofNat] at hs
  have hu := dyadic_square (ordCompl[2] b)
  rw [if_pos (Nat.not_dvd_ordCompl Nat.prime_two hb)] at hu
  calc
    _ = (↑(ordCompl[2] b : ℕ) : ZMod 4) *
          (↑(ordCompl[2] b : ℕ) * ((maxima s n L 2).card : ZMod 4)) := by
      rw [← mul_assoc, ← sq, hu, one_mul]
    _ = _ := by rw [hs]; ring

/-- Minimum exponent in the least common multiple. -/
def height (b p : ℕ) := (b.factorization p + 1) / 2

/-- Multiplicity bound when exponents increase beyond that minimum. -/
def fresh (p : ℕ) := if p = 2 then 4 else if p % 4 = 3 then 3 else 2

/-- Required number of roots carrying the minimum power at primes of b. -/
noncomputable def copies (a b p : ℕ) : ℕ := by
  classical
  exact if b.factorization p % 2 = 1 then (if p % 4 = 3 then 3 else 2)
    else if p = 2 then (if (a : ZMod 4) * (ordCompl[2] b : ℕ) = 3 then 3 else 1)
    else if IsSquare ((a : ZMod p) * (ordCompl[p] b : ℕ)) then 1 else 2

theorem copies_le (a b p : ℕ) : copies a b p ≤ fresh p := by
  unfold copies fresh
  split_ifs <;> omega

/-- A higher power in the suffix requires a full set of new maxima. -/
theorem raised (hp : p.Prime) (hb : b ≠ 0) (hL : L ≠ 0)
    (hmin : s.lcm n = L) (h : b * (∑ i ∈ s, (L / n i)^2) = a * L^2)
    (hlt : height b p < L.factorization p) :
    fresh p ≤ (maxima s n L p).card := by
  unfold height at hlt
  have hd := (hp.dvd_iff_one_le_factorization hL).mpr (by omega)
  have hmany := maxima_many hp hL hmin hd (cancelled hp hb hL h (by omega))
  unfold fresh
  split
  · subst p
    have h4 := dyadic_formula hb hL h (by omega)
    obtain ⟨k,hk⟩ : ∃ k, 2 * L.factorization 2 - b.factorization 2 = 2+k :=
      ⟨2 * L.factorization 2 - b.factorization 2 - 2,by omega⟩
    rw [hk,pow_add,show (2:ZMod 4)^2 = 0 by decide,zero_mul,mul_zero] at h4
    have hc := (ZMod.natCast_eq_zero_iff _ _).mp h4
    have := hmany.1
    omega
  · split
    · exact hmany.2 (by assumption)
    · exact hmany.1

/-- The unit test applies whenever the prime occurs in the suffix LCM.
In particular, the required copies occur on distinct indices. -/
theorem multiplicity (hp : p.Prime) (hb : b ≠ 0) (hL : L ≠ 0)
    (hmin : s.lcm n = L) (hd : p ∣ L)
    (h : b * (∑ i ∈ s, (L / n i)^2) = a * L^2)
    (hle : b.factorization p ≤ 2 * L.factorization p) :
    copies a b p ≤ (maxima s n L p).card := by
  have hpos := Finset.card_pos.mpr (maxima_nonempty hp hL hmin hd)
  by_cases hlt : b.factorization p < 2 * L.factorization p
  · have hmany := maxima_many hp hL hmin hd (cancelled hp hb hL h hlt)
    by_cases hodd : b.factorization p % 2 = 1
    · rw [copies,if_pos hodd]
      split
      · exact hmany.2 (by assumption)
      · exact hmany.1
    · exact (copies_le _ _ _).trans (raised hp hb hL hmin h (by unfold height; omega))
  have hf := hle.eq_of_not_lt hlt
  rw [copies, if_neg (show ¬ b.factorization p % 2 = 1 by omega)]
  split
  · subst p
    split
    · rename_i h3
      have hm := dyadic_formula hb hL h hle
      rw [h3, ← hf, Nat.sub_self, pow_zero, mul_one] at hm
      by_contra hsmall
      interval_cases (maxima s n L 2).card <;> revert hm <;> decide
    · exact hpos
  · split
    · exact hpos
    · rename_i hns
      by_contra hsmall
      exact hns (solitary_square hp hL h hf (by omega))

/-- Initial charge from a reduced remainder. -/
noncomputable def debt (a b : ℕ) := build b fun p => copies a b p * height b p

/-- Extra charge for powers introduced in completing the remainder. -/
def growth (b L : ℕ) := build L fun p => fresh p * (L.factorization p - height b p)

theorem debt_exp (a b : ℕ) (hp : p.Prime) :
    (debt a b).factorization p = copies a b p * height b p :=
  build_exp hp (by intro h; simp [height,h])

theorem growth_exp (b L : ℕ) (hp : p.Prime) :
    (growth b L).factorization p = fresh p * (L.factorization p - height b p) :=
  build_exp hp (by intro h; simp [h])

/-- The product charges every old debt and every higher layer simultaneously. -/
theorem product (hb : b ≠ 0) (hc : a.Coprime b) (hn : ∀ i ∈ s, n i ≠ 0)
    (heq : (a:ℚ)/b = ∑ i ∈ s, 1/(n i:ℚ)^2) :
    debt a b * growth b (s.lcm n) ∣ s.prod n := by
  have hL := Finset.lcm_ne_zero_iff.mpr hn
  have hdiv : ∀ i ∈ s, n i ∣ s.lcm n := fun _ hi => Finset.dvd_lcm hi
  have hd := denominator_dvd hb hL hc hdiv heq
  have h := OMA.TerminalLCM.clear hb hL hdiv heq
  have hd0 : debt a b ≠ 0 := build_ne _ _
  have hg0 : growth b (s.lcm n) ≠ 0 := build_ne _ _
  apply (Nat.factorization_prime_le_iff_dvd (mul_ne_zero hd0 hg0)
    (Finset.prod_ne_zero_iff.mpr hn)).mp
  intro p hp
  rw [Nat.factorization_mul hd0 hg0, Finsupp.add_apply, debt_exp _ _ hp, growth_exp _ _ hp]
  have hle : b.factorization p ≤ 2 * (s.lcm n).factorization p := by
    simpa using (Nat.factorization_le_iff_dvd hb (pow_ne_zero 2 hL)).mpr hd p
  have hh : height b p ≤ (s.lcm n).factorization p := by unfold height; omega
  apply le_trans _ (charge p hL rfl)
  by_cases hpL : p ∣ s.lcm n
  · have h1 := multiplicity hp hb hL rfl hpL h hle
    rcases hh.eq_or_lt with h0 | h0
    · rw [h0,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
      exact Nat.mul_le_mul_right _ h1
    · have h2 := raised hp hb hL rfl h h0
      refine (Nat.add_le_add (Nat.mul_le_mul_right _ h1)
        (Nat.mul_le_mul_right _ h2)).trans ?_
      rw [← Nat.mul_add,Nat.add_sub_of_le hh]
  · have hz := Nat.factorization_eq_zero_of_not_dvd hpL
    rw [show height b p = 0 by omega,hz]
    simp

end OMA.ResidueDebt
