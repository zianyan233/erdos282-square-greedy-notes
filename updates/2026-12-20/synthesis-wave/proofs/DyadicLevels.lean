import Dyadic

/-! # Two-level rigidity of high dyadic powers

A residue 7 at square dyadic scale forces at least four high roots.
A residue 6 forces at least three. The equality cases pin down the two
top levels, even when the expansion has arbitrarily many lower roots.
-/

namespace OMA.DyadicLevels
open Finset TerminalLCM

variable {ι : Type*} {s : Finset ι} {n : ι → ℕ} {e f u L : ℕ}

/-- All indices divisible by the indicated power, including higher levels. -/
def high (s : Finset ι) (n : ι → ℕ) (k : ℕ) :=
  s.filter fun i => 2^k ∣ n i

theorem mono (s : Finset ι) (n : ι → ℕ) {k j : ℕ} (h : k ≤ j) :
    high s n j ⊆ high s n k := by
  intro i hi
  obtain ⟨hi',hd⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi',(Nat.pow_dvd_pow 2 h).trans hd⟩

theorem weight {x : ℕ} (hx : 0 < x)  {a : ℕ} (ha : a ≤ f) (he : x.factorization 2 = f-a) :
    (4:ZMod 8)*(if f-1 ≤ a then 1 else 0) =
      (x:ZMod 8)^2 + 3*(if f ≤ a then 1 else 0) := by
  by_cases ht : f ≤ a
  · have h2 : ¬ 2 ∣ x := by
      rw [Nat.prime_two.dvd_iff_one_le_factorization hx.ne']
      omega
    rw [if_pos ht,if_pos (show f-1 ≤ a by omega), Dyadic.odd_sq h2]
    decide
  rw [if_neg ht]
  by_cases hm : f-1 ≤ a
  · rw [if_pos hm]
    have h2 := Nat.ordProj_mul_ordCompl_eq_self x 2
    rw [show x.factorization 2 = 1 by omega,pow_one] at h2
    have hu := Dyadic.odd_sq (Nat.not_dvd_ordCompl Nat.prime_two hx.ne')
    rw [show x.factorization 2 = 1 by omega,pow_one] at hu
    have hc := congrArg (Nat.cast : ℕ → ZMod 8) h2
    rw [Nat.cast_mul,Nat.cast_ofNat] at hc
    rw [← hc,mul_pow,hu]
    decide
  rw [if_neg hm]
  obtain ⟨v,hv⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) hx.ne').mpr
    (by omega)
  rw [hv,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,
    show ((2:ZMod 8)^2)^2 = 0 by decide,zero_mul]
  decide

/-- Every complementary square contributes either 1, 4, or 0 modulo 8. -/
theorem levels (hL : L ≠ 0) (hf : L.factorization 2 = f)
    (hd : ∀ i ∈ s, n i ∣ L) :
    (4:ZMod 8)*(high s n (f-1)).card =
      (∑ i ∈ s, (↑(L/n i:ℕ):ZMod 8)^2)+3*(high s n f).card := by
  have hterm (i : ι) (hi : i ∈ s) :
      (4:ZMod 8)*(if 2^(f-1) ∣ n i then 1 else 0) =
        (↑(L/n i:ℕ):ZMod 8)^2+3*(if 2^f ∣ n i then 1 else 0) := by
    have hn := ne_zero_of_dvd_ne_zero hL (hd i hi)
    have hx : 0 < L/n i := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL) (hd i hi))
      (Nat.pos_of_ne_zero hn)
    have ha := (Nat.factorization_le_iff_dvd hn hL).mpr (hd i hi) 2
    simp only [Nat.prime_two.pow_dvd_iff_le_factorization hn]
    apply weight hx (by omega)
    rw [Nat.factorization_div (hd i hi),Finsupp.tsub_apply,hf]
  have h := sum_congr (s₁:=s) (s₂:=s) rfl hterm
  rw [← mul_sum,sum_add_distrib,← mul_sum] at h
  simpa only [high,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using h

/-- No reduction assumption on u/4^e. The mask is allowed to be 6. -/
theorem scale (hu : u%8 = 7 ∨ u%8 = 6)
    (hL : L ≠ 0) (hf : L.factorization 2 = f)
    (h : (2^e)^2*(∑ i ∈ s, (L/n i)^2) = u*L^2) :
    e ≤ f ∧ (∑ i ∈ s, (↑(L/n i:ℕ):ZMod 8)^2) =
      (u:ZMod 8)*4^(f-e) := by
  have he' : e ≤ f := by
    have hu0 : u ≠ 0 := by omega
    have hv : u.factorization 2 < 2 := by
      by_contra! hh
      have := (Nat.prime_two.pow_dvd_iff_le_factorization hu0).mpr hh
      omega
    have hd : (2^e)^2 ∣ u*L^2 := ⟨_,h.symm⟩
    have hl := (Nat.factorization_le_iff_dvd (by positivity)
      (mul_ne_zero hu0 (pow_ne_zero 2 hL))).mpr hd 2
    rw [Nat.factorization_mul hu0 (pow_ne_zero 2 hL),Finsupp.add_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hf] at hl
    omega
  refine ⟨he',?_⟩
  have hodd := Dyadic.odd_sq (Nat.not_dvd_ordCompl Nat.prime_two hL)
  have hl : L = 2^e * (2^(f-e) * ordCompl[2] L) := by
    rw [← mul_assoc,← pow_add, Nat.add_sub_of_le he', ← hf,
      Nat.ordProj_mul_ordCompl_eq_self]
  have hs : (∑ i ∈ s, (L/n i)^2) = u*(2^(f-e)*ordCompl[2] L)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (2^e:ℕ)^2 by positivity)
    rw [h]
    conv_lhs => rw [hl]
    ring
  have hc := congrArg (Nat.cast : ℕ → ZMod 8) hs
  push_cast at hc
  rw [mul_pow,hodd,mul_one,← pow_mul,mul_comm (f-e),pow_mul,
    show (2:ZMod 8)^2 = 4 by decide] at hc
  exact hc

/-- Classification by A maximal roots, B roots at the top two levels,
and C roots carrying at least 2^(e-1). -/
theorem classify {A B C : ℕ}
    (ha : 0 < A) (hb : A ≤ B) (hc : B ≤ C) (he : e ≤ f)
    (hm : (4:ZMod 8)*B = (u:ZMod 8)*4^(f-e)+3*A) :
    (u%8 = 7 → 4 ≤ C ∧ (C = 4 →
       (f=e ∧ A=3 ∧ B=4) ∨ (f=e+1 ∧ A=4 ∧ B=4))) ∧
    (u%8 = 6 → 3 ≤ C ∧ (C = 3 → f=e ∧ A=2 ∧ B=3)) ∧
    (e+2 ≤ f → 5 ≤ C) := by
  have step (z : ℕ) (hz : (u:ZMod 8)*4^(f-e) = (z:ZMod 8)) :
      (4*B)%8 = (z+3*A)%8 := by
    rw [hz] at hm
    exact (ZMod.natCast_eq_natCast_iff _ _ 8).mp (by push_cast; exact hm)
  have hu : (u:ZMod 8) = ((u%8:ℕ):ZMod 8) :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (by unfold Nat.ModEq; simp)
  by_cases hC : 5 ≤ C
  · omega
  have hA : A ≤ 4 := by omega
  by_cases hf : f = e
  · have := step (u%8) (by rw [hf,Nat.sub_self,pow_zero,mul_one,hu])
    interval_cases A <;> omega
  by_cases hf' : f = e+1
  · have hh := step (4*(u%8)) (by rw [show f-e = 1 by omega,pow_one,hu,
                                         Nat.cast_mul,Nat.cast_ofNat,mul_comm])
    interval_cases A <;> omega
  have hh := step 0 (by
    rw [show f-e = 2+(f-e-2) by omega, pow_add,show (4:ZMod 8)^2 = 0 by decide]
    simp)
  interval_cases A <;> omega

/-- Exact two-level obstruction for a finite expansion of u/4^e. -/
theorem rigid (he : 0 < e) (hu : u%8 = 7 ∨ u%8 = 6)
    (hn : ∀ i ∈ s, n i ≠ 0)
    (hs : (u:ℚ)/((2:ℚ)^e)^2 = ∑ i ∈ s, 1/(n i:ℚ)^2) :
    let f := (s.lcm n).factorization 2
    let A := (high s n f).card
    let B := (high s n (f-1)).card
    let C := (high s n (e-1)).card
    (u%8 = 7 → 4 ≤ C ∧ (C = 4 →
       (f=e ∧ A=3 ∧ B=4) ∨ (f=e+1 ∧ A=4 ∧ B=4))) ∧
    (u%8 = 6 → 3 ≤ C ∧ (C = 3 → f=e ∧ A=2 ∧ B=3)) ∧
    (e+2 ≤ f → 5 ≤ C) := by
  let L := s.lcm n
  have hL : L ≠ 0 := lcm_ne_zero_iff.mpr hn
  have hd : ∀ i ∈ s, n i ∣ L := fun i hi => dvd_lcm hi
  have h := TerminalLCM.clear (a:=u) (q:=(2^e)^2) (by positivity) hL hd (by simpa using hs)
  obtain ⟨hle,h₁⟩ := scale hu hL (f:=L.factorization 2) rfl h
  have hpos : 0 < (high s n (L.factorization 2)).card := by
    obtain ⟨i,hi⟩ := maxima_nonempty Nat.prime_two hL rfl
      ((Nat.prime_two.dvd_iff_one_le_factorization hL).mpr (by omega))
    obtain ⟨hi,hm⟩ := mem_filter.mp hi
    refine card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,?_⟩⟩
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (hn i hi)]
    have hh := Nat.factorization_eq_zero_of_not_dvd hm
    rw [Nat.factorization_div (hd i hi),Finsupp.tsub_apply] at hh
    omega
  have hz := levels hL rfl hd
  rw [h₁] at hz
  exact classify hpos (card_le_card (mono _ _ (Nat.sub_le ..)))
    (card_le_card (mono _ _ (Nat.sub_le_sub_right hle 1))) hle hz

end OMA.DyadicLevels
