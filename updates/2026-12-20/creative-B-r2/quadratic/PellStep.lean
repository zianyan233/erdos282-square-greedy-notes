import FormalConjectures.ErdosProblems.«282»
import Mathlib.NumberTheory.Pell

/-!
# Congruent Pell extensions of positive squareclass states

The construction preserves the squareclass of a positive selected state at the
end of a finite extension. This file proves the unbounded step and the invariant
needed to continue it. All variables in the construction are natural numbers.
-/

namespace OMA.PellExtension

private theorem nonsquare_scaled {a h : ℕ} (ha : ¬IsSquare a) (hh : 0 < h) :
    ¬IsSquare (a*h^2) := by
  rintro ⟨r, hr⟩
  rw [← pow_two] at hr
  have hd : h^2 ∣ r^2 := by rw [← hr]; exact dvd_mul_left _ _
  obtain ⟨v,rfl⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).mp hd
  apply ha
  refine ⟨v, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right (show 0 < h^2 by positivity)
  rw [hr]
  ring

/-- For any modulus and any bound there is a positive Pell unit reducing to
the identity whose second coordinate exceeds the bound. -/
theorem congruent_pell {a H : ℕ} (ha : 0 < a) (hn : ¬IsSquare a) (hH : 0 < H)
    (K : ℕ) :
    ∃ X Y : ℕ, X^2 = 1+a*Y^2 ∧ K < Y ∧ X ≡ 1 [MOD H] ∧ Y ≡ 0 [MOD H] := by
  let h := H*(K+1)
  have hh : 0 < h := by unfold h; positivity
  have hn' : ¬IsSquare (↑(a*h^2) : ℤ) :=
    fun e => nonsquare_scaled hn hh (Int.isSquare_natCast_iff.mp e)
  obtain ⟨p, hx, hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare (by positivity) hn'
  let u := p.x.toNat
  let v := p.y.toNat
  have hu : 0 < u := by unfold u; omega
  have hv : 0 < v := by unfold v; omega
  have he : u^2 = 1+a*h^2*v^2 := by
    zify
    unfold u v
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ p.x), Int.toNat_of_nonneg hy.le]
    simpa only [Nat.cast_mul, Nat.cast_pow] using p.prop_x
  refine ⟨1+2*a*h^2*v^2, 2*h*u*v, ?_, ?_, ?_, ?_⟩
  · rw [show a*(2*h*u*v)^2 = 4*a*h^2*u^2*v^2 by ring, he]
    ring
  · have h1 : K+1 ≤ h := by simpa [h] using Nat.mul_le_mul_right (K+1) hH
    have h2 : 1 ≤ 2*u*v := Nat.succ_le_of_lt (by positivity)
    have h3 := Nat.mul_le_mul_left h h2
    rw [mul_one, show h*(2*u*v) = 2*h*u*v by ring] at h3
    omega
  · rw [show 1+2*a*h^2*v^2 = H*(2*a*H*(K+1)^2*v^2)+1 by unfold h; ring]
    exact Nat.ModEq.modulus_mul_add
  · apply Nat.modEq_zero_iff_dvd.mpr
    exact ⟨2*(K+1)*u*v, by unfold h; ring⟩

private theorem sq_gap {r s d : ℕ} (hd : 0 < d) (hr : d < r)
    (he : r^2 = s+d) : ¬IsSquare s := by
  rintro ⟨t,rfl⟩
  have htr : t < r := by nlinarith
  have hrt : t+1 ≤ r := by omega
  nlinarith [Nat.mul_le_mul_left r hrt, Nat.mul_le_mul_right t htr.le]

/-- One exact extension. Starting at A/L², appending the root LT gives
(AT²+1)/(LT)². The defect j+1 drops to j in the displayed Pell equation,
and the next Pell parameter stays nonsquare as long as the defect is positive. -/
theorem extend {c A W j H : ℕ} (hc : 0 < c) (hA : 0 < A)
    (hn : ¬IsSquare (c*A)) (he : c*W^2 = A+(j+1)) (hH : 0 < H) (K : ℕ) :
    ∃ T V : ℕ, K < T ∧ T ≡ 1 [MOD H] ∧ V ≡ W [MOD H] ∧
      c*V^2 = (A*T^2+1)+j ∧ (0 < j → ¬IsSquare (c*(A*T^2+1))) := by
  have hW : 0 < W := by
    by_contra! h
    simp [show W = 0 by omega] at he
  obtain ⟨X,Y,hp,hY,hX1,hY0⟩ := congruent_pell (show 0 < c*A by positivity) hn hH (K+j)
  let T := X+c*W*Y
  let V := W*X+A*Y
  have hmain : c*V^2 = (A*T^2+1)+j := by
    have heq : c*V^2 + A*X^2 + c^2*A*W^2*Y^2 =
        A*T^2 + c*W^2*X^2 + c*A^2*Y^2 := by unfold V T; ring
    rw [hp] at heq
    nlinarith only [heq, he]
  refine ⟨T,V,?_,?_,?_,hmain,?_⟩
  · have ht : 1 ≤ c*W := Nat.succ_le_of_lt (by positivity)
    have := Nat.mul_le_mul_right Y ht
    unfold T
    omega
  · simpa [T] using hX1.add (hY0.mul_left (c*W))
  · simpa [V] using (hX1.mul_left W).add (hY0.mul_left A)
  · intro hj
    have hv : j < V := by
      have := Nat.mul_le_mul_right Y hA
      unfold V
      omega
    apply sq_gap (show 0 < c*j by positivity) (Nat.mul_lt_mul_of_pos_left hv hc)
    rw [mul_pow, pow_two c, mul_assoc, hmain, mul_add]

#print axioms congruent_pell
#print axioms extend

end OMA.PellExtension
