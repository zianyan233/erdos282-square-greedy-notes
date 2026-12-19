import FormalConjectures.ErdosProblems.«282»

/-!
# Clearing a pair of rational square gaps

Here n,m are consecutive selected roots, p/q and t/z the corresponding
gap roots in lowest terms. The next gap root after t/z has denominator w.
-/

namespace OMA.RationalGap

theorem step {n m p q t z : ℕ} (hn : 0 < n) (hp : 0 < p) (hq : 0 < q)
    (hd : (n : ℚ)^2 ≠ ((p : ℚ)/q)^2)
    (he : (1 / ((n : ℚ)^2 - ((p : ℚ)/q)^2) - 1 / (n : ℚ)^2)⁻¹ =
      (m : ℚ)^2 - ((t : ℚ)/z)^2) :
    (m : ℚ)^2 + n^2 = ((n : ℚ)^2*q/p)^2 + ((t : ℚ)/z)^2 := by
  have hh : (1 / ((n : ℚ)^2 - ((p : ℚ)/q)^2) - 1 / (n : ℚ)^2)⁻¹ =
      ((n : ℚ)^2*q/p)^2 - n^2 := by
    rw [inv_eq_iff_eq_inv]
    have ne : (n : ℚ)^2 * q^2 - p^2 ≠ 0 := by
      intro heq
      apply hd
      rw [div_pow]
      exact (eq_div_iff (by positivity)).mpr (sub_eq_zero.mp heq)
    have hne : ((n : ℚ)^2*q/p)^2 - n^2 ≠ 0 := by
      rw [show ((n : ℚ)^2*q/p)^2 - n^2 =
        n^2 * ((n : ℚ)^2 * q^2 - p^2) / (p:ℚ)^2 by field_simp]
      exact div_ne_zero (mul_ne_zero (by positivity) ne) (by positivity)
    have hd' := sub_ne_zero.mpr hd
    rw [← one_div, div_sub_div _ _ hd' (by positivity)]
    apply (div_eq_div_iff (by positivity) hne).mpr
    field_simp
    ring
  linarith only [he,hh]

theorem denominators {n m p q t z : ℕ} (hp : 0 < p) (hz : 0 < z)
    (hc : p.Coprime q) (hc' : t.Coprime z)
    (he : (m : ℚ)^2 + n^2 = ((n : ℚ)^2*q/p)^2 + ((t : ℚ)/z)^2) :
    p ∣ z*n^2 ∧ z ∣ p := by
  have eq : p^2 * (z^2*(m^2+n^2)) = (z*n^2*q)^2 + (p*t)^2 := by
    have h : (p:ℚ)^2 * (z^2*((m:ℚ)^2+n^2)) = (z*(n:ℚ)^2*q)^2 + (p*(t:ℚ))^2 := by
      rw [he]
      field_simp
    exact_mod_cast h
  constructor
  · apply hc.dvd_of_dvd_mul_right
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    apply (Nat.dvd_add_iff_left (show p^2 ∣ (p*t)^2 by rw [mul_pow]; exact dvd_mul_right _ _)).mpr
    rw [← eq]
    exact dvd_mul_right _ _
  · apply hc'.symm.dvd_of_dvd_mul_right
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    have h : z^2 ∣ (z*n^2*q)^2 := by
      rw [mul_assoc, mul_pow]
      exact dvd_mul_right _ _
    apply (Nat.dvd_add_iff_right h).mpr
    rw [← eq]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem coefficient {n m p q t z : ℚ} (hp : p ≠ 0) (hz : z ≠ 0)
    (he : m^2 + n^2 = (n^2*q/p)^2 + (t/z)^2)
    (k : ℚ) (hk : n^2*q*z = p*k) :
    let C := p*z + 2*m*q*z - 2*q*k
    4*C*m*q*z = 4*t^2*q^2 - p^2*z^2 + C^2 := by
  dsimp only
  rw [show k = n^2*q*z/p from (eq_div_iff hp).mpr (by rw [hk, mul_comm])]
  field_simp at he ⊢
  linear_combination 4*q^2 * he

theorem charge {m p q t z w C : ℤ} (ht : t ∣ w*m^2)
    (he : 4*C*m*q*z = 4*t^2*q^2 - p^2*z^2 + C^2) :
    t ∣ w*(p^2*z^2-C^2)^2 := by
  have h : p^2*z^2-C^2 = 4*t^2*q^2-4*C*m*q*z := by linarith only [he]
  rw [h, sub_sq, mul_add, mul_sub]
  refine dvd_add (dvd_sub ?_ ?_) ?_
  · exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self t (by decide : 2 ≠ 0)) _) _) (by decide : 2 ≠ 0)) _
  · have hd : t ∣ 4*t^2*q^2 := dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self t (by decide : 2 ≠ 0)) _) _
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _
  · rw [show w*(4*C*m*q*z)^2 = w*m^2*(4*C*q*z)^2 by ring]
    exact dvd_mul_of_dvd_left ht _

theorem halving {n m p q : ℕ} (hc : p.Coprime q)
    (he : p^2 + 2*m*p*q = 2*n^2*q^2) :
    q = 1 ∧ Even p := by
  have hd : q ∣ p^2 := by
    apply (Nat.dvd_add_iff_left (dvd_mul_left q (2*m*p))).mpr
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  have hq := (hc.pow_left 2).symm.eq_one_of_dvd hd
  have hp : 2 ∣ p^2 := by
    have he' : 2 ∣ 2*m*p*q := by simp [mul_assoc]
    apply (Nat.dvd_add_iff_left he').mpr
    rw [he]
    simp [mul_assoc]
  exact ⟨hq,even_iff_two_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow hp)⟩

end OMA.RationalGap
