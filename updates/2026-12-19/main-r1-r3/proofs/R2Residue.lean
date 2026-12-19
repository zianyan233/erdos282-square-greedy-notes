import FormalConjectures.ErdosProblems.«282»

/-!
# Short products after partial disclosure

Two solutions of (a+t)h ≡ b modulo M give equal nonzero integer
products (s+l*t)h after a common small lift s of l*a. We supply the
approximation bounds and the nondivisibility condition as hypotheses.
-/

namespace OMA.ShortProducts

theorem lifted {M a b h s l t : ℤ}
    (ha : s ≡ l*a [ZMOD M]) (hc : (a+t)*h ≡ b [ZMOD M]) :
    (s+l*t)*h ≡ l*b [ZMOD M] := by
  calc
    _ ≡ (l*a+l*t)*h [ZMOD M] := (ha.add_right _).mul_right _
    _ = l*((a+t)*h) := by ring
    _ ≡ _ [ZMOD M] := hc.mul_left _

theorem small_product {M a b h s l t : ℤ}
    (ha : s ≡ l*a [ZMOD M]) (hc : (a+t)*h ≡ b [ZMOD M])
    (hn : ¬ M ∣ l*b) :
    (s+l*t)*h ≠ 0 := by
  intro he
  exact hn ((lifted ha hc).dvd_iff.mp (by rw [he]; exact dvd_zero M))

theorem same_product {M a b h H s l t u : ℤ}
    (hp : 0 < M) (ha : s ≡ l*a [ZMOD M])
    (hc : (a+t)*h ≡ b [ZMOD M]) (hd : (a+u)*H ≡ b [ZMOD M])
    (hx : 2*|(s+l*t)*h| < M) (hy : 2*|(s+l*u)*H| < M) :
    (s+l*t)*h = (s+l*u)*H := by
  have hm := (lifted ha hc).trans (lifted ha hd).symm
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp hm
  have h1 := le_abs_self ((s+l*t)*h)
  have h2 := neg_le_abs ((s+l*t)*h)
  have h3 := le_abs_self ((s+l*u)*H)
  have h4 := neg_le_abs ((s+l*u)*H)
  rcases lt_trichotomy z 0 with h | h | h
  · have he : z ≤ -1 := by omega
    linarith [mul_le_mul_of_nonneg_left he hp.le]
  · subst z; linarith
  · have he : 1 ≤ z := by omega
    linarith [mul_le_mul_of_nonneg_left he hp.le]

/-- In particular the second multiplier is a divisor of the first product
and fixing the multiplier also fixes t. -/
theorem divisor_and_unique {s l h H t u : ℤ}
    (hl : 0 < l) (hh : 0 < h) (he : (s+l*t)*h = (s+l*u)*H) :
    H ∣ (s+l*t)*h ∧ (H = h → u = t) := by
  constructor
  · exact ⟨s+l*u,by rw [he,mul_comm]⟩
  intro eq
  subst H
  have h1 := mul_right_cancel₀ hh.ne' he
  exact (mul_left_cancel₀ hl.ne' (add_left_cancel h1)).symm

end OMA.ShortProducts

#print axioms OMA.ShortProducts.lifted
#print axioms OMA.ShortProducts.small_product
#print axioms OMA.ShortProducts.same_product
#print axioms OMA.ShortProducts.divisor_and_unique
