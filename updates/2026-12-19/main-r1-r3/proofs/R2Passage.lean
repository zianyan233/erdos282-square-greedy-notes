import FormalConjectures.ErdosProblems.«282»

/-!
# Denominator bounds beyond the last inert multiple

The inputs are logarithmic weights. In the first inequality D is the
valuation in the product of the roots through the cut and B the valuation
of the reduced denominator of the positive residual fraction.
-/

namespace OMA.Passage

/-- A local valuation loss for each distinguished prefix prime. -/
theorem valuation_loss {D B : ℕ} (hc : B ≤ 2*D) (hi : B ≤ 1 → 3 ≤ D) :
    (if B = 0 then (3 : ℝ) else 0) ≤ D - (B:ℝ)/2 ∧
    (if B ≤ 1 then (5/2 : ℝ) else 0) ≤ D - (B:ℝ)/2 := by
  have hc' : (B:ℝ) ≤ 2*(D:ℝ) := by exact_mod_cast hc
  by_cases h : B ≤ 1
  · have hi' : (3:ℝ) ≤ D := by exact_mod_cast hi h
    have h' : (B:ℝ) ≤ 1 := by exact_mod_cast h
    by_cases hz : B = 0
    · subst B
      norm_num
      exact ⟨hi h,by linarith⟩
    simp only [if_neg hz,if_pos h]
    constructor <;> linarith
  · have hz : B ≠ 0 := by omega
    simp only [if_neg hz,if_neg h]
    constructor <;> linarith

theorem weighted_loss {ι : Type*} (s : Finset ι) (m : ι → ℝ) (D B : ι → ℕ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hc : ∀ i ∈ s, B i ≤ 2*D i)
    (hi : ∀ i ∈ s, B i ≤ 1 → 3 ≤ D i) :
    (∑ i ∈ s, m i * (if B i = 0 then (3 : ℝ) else 0)) ≤
      ∑ i ∈ s, m i * (D i - (B i:ℝ)/2) ∧
    (∑ i ∈ s, m i * (if B i ≤ 1 then (5/2 : ℝ) else 0)) ≤
      ∑ i ∈ s, m i * (D i - (B i:ℝ)/2) := by
  constructor
  · exact Finset.sum_le_sum fun i h => mul_le_mul_of_nonneg_left
      (valuation_loss (hc i h) (hi i h)).1 (hm i h)
  exact Finset.sum_le_sum fun i h => mul_le_mul_of_nonneg_left
    (valuation_loss (hc i h) (hi i h)).2 (hm i h)

/-- The finite linear estimate with an explicit error allowance.
X is the log height of the last prime multiple. -/
theorem four {X a P A D E₁ E₂ ε : ℝ}
    (hα : 16*X/81 ≤ a) (ha : 2*a - ε ≤ A) (hp : A - ε ≤ P)
    (hd : D ≤ A + a + 19*X/9 + ε)
    (h1 : 3*X/2 + 3*(P-E₁) ≤ D-3+ε)
    (h2 : 3*X/2 + (5/2)*(P-E₂) ≤ D-3+ε) :
    1-X/162 - 7*ε/3 ≤ E₁ ∧ 6/5 - 7*X/81 - 12*ε/5 ≤ E₂ := by
  constructor <;> linarith

theorem four_margin {X ε E₁ E₂ : ℝ} (h : X ≤ 1539/376) (he : ε ≤ 1/1000)
    (h1 : 1-X/162 - 7*ε/3 ≤ E₁) (h2 : 6/5 - 7*X/81 - 12*ε/5 ≤ E₂) :
    97/100 < E₁ ∧ 84/100 < E₂ := by
  constructor <;> linarith

theorem five_margin {X P A D E₁ E₂ ε : ℝ}
    (hx : X ≤ 301/100) (he : ε ≤ 1/1000)
    (ha : 79294/100000 - ε ≤ A) (hp : A - 1/10000 ≤ P)
    (hd : D ≤ A + 9916/10000 + 19*X/9 + ε)
    (h1 : 3*X/2 + 3*(P-E₁) ≤ D-3+ε)
    (h2 : 3*X/2 + (5/2)*(P-E₂) ≤ D-3+ε) :
    58/100 < E₁ ∧ 54/100 < E₂ := by
  constructor <;> linarith

end OMA.Passage

#print axioms OMA.Passage.valuation_loss
#print axioms OMA.Passage.weighted_loss
#print axioms OMA.Passage.four
#print axioms OMA.Passage.four_margin
#print axioms OMA.Passage.five_margin
