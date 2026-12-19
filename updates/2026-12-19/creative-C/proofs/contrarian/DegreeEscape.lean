import FormalConjectures.ErdosProblems.«282»

/-!
# Odd parts of degrees in a chain of quadratic extensions

Arithmetic and polynomial identities used in the conditional argument in odd-resets.md.
The height comparison and the exceptional-locus reduction are external hypotheses.
-/

namespace OMA.DegreeEscape

theorem odd_factor (d : ℕ → ℕ) (L : ℕ)
    (hr : ∀ i < L, 2 * d (i+1) = 3 * d i ∨ 2 * d (i+1) = 5 * d i) :
    ∃ r, Nat.Coprime r 2 ∧ 3^L ≤ r ∧ r ∣ d L := by
  induction L with
  | zero => exact ⟨1, Nat.coprime_one_left _, le_rfl, one_dvd _⟩
  | succ L ih =>
    obtain ⟨s, hs, hsize, hd⟩ := ih fun i hi => hr i (by omega)
    obtain ⟨a, ha, hb, he⟩ : ∃ a : ℕ, Nat.Coprime a 2 ∧ 3 ≤ a ∧ 2 * d (L+1) = a * d L := by
      rcases hr L (by omega) with h | h
      · exact ⟨3, by decide, le_rfl, h⟩
      · exact ⟨5, by decide, by decide, h⟩
    have hc := ha.mul_left hs
    refine ⟨a*s, hc, ?_, hc.dvd_of_dvd_mul_left ?_⟩
    · rw [pow_succ']
      exact Nat.mul_le_mul hb hsize
    · rw [he]
      exact mul_dvd_mul_left _ hd

/-- A chain of ratios 3/2 or 5/2 whose last degree comes from a plane
curve of degree at most C by a tower of quadratic extensions has bounded length. -/
theorem degree_bound (d : ℕ → ℕ) (L C : ℕ)
    (hr : ∀ i < L, 2 * d (i+1) = 3 * d i ∨ 2 * d (i+1) = 5 * d i)
    (hp : 0 < d L)
    (ht : ∃ k b : ℕ, d L = 2^k * b ∧ b ≤ C) :
    3^L ≤ C := by
  obtain ⟨r, hc, hr, hd⟩ := odd_factor d L hr
  obtain ⟨k,b,he,hb⟩ := ht
  rw [he] at hd hp
  have hpos : 0 < b := Nat.pos_of_mul_pos_left hp
  have hd' : r ∣ b := (hc.pow_right k).dvd_of_dvd_mul_left hd
  exact hr.trans ((Nat.le_of_dvd hpos hd').trans hb)

theorem quartic {v A z : ℚ} (hv : 0 < v)
    (he : z^2 = A^2 / v + ((v-1)/2)^2) :
    A^2 + v*(v-1)^2/4 = v*z^2 := by
  rw [he]
  field_simp
  ring

theorem octic {v A z : ℚ} (hv : 0 < v)
    (he : z^2 = (A^2 / (2*v) - v)^2 / v + ((v-1)/2)^2) :
    (A^2-2*v^2)^2 + v^3*(v-1)^2 = 4*v^3*z^2 := by
  rw [he]
  field_simp
  ring

theorem octic_node (v A : ℚ) :
    (A^2-2*v^2)^2 + v^3*(v-1)^2 = A^4 - 4*v^2*A^2 + v^3*(v+1)^2 := by
  ring

end OMA.DegreeEscape

#print axioms OMA.DegreeEscape.odd_factor
#print axioms OMA.DegreeEscape.degree_bound
#print axioms OMA.DegreeEscape.quartic
#print axioms OMA.DegreeEscape.octic
#print axioms OMA.DegreeEscape.octic_node
