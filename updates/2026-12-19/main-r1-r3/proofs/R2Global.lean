import FormalConjectures.ErdosProblems.«282»

/-!
# Global count using the last three roots

These lemmas check spacing with a prescribed divisor, the two arithmetic
recovery steps after clearing denominators, and the exponent budget.
The passage from greedy words to the hypotheses is a paper proof.
-/

namespace OMA.ThreeRoots

/-- The common divisor of two denominators gives the extra spacing factor. -/
theorem divisor_spacing {a b c d h : ℕ} {Q : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hbQ : (b : ℝ) ≤ Q) (hdQ : (d : ℝ) ≤ Q)
    (h1 : h ∣ b) (h2 : h ∣ d) (hlt : (a : ℝ) / b < (c : ℝ) / d) :
    (h : ℝ) ≤ (c / (d : ℝ) - a / (b : ℝ)) * Q^2 := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hi : a*d < c*b := by exact_mod_cast (div_lt_div_iff₀ hbr hdr).mp hlt
  have hnat : h ≤ c*b - a*d :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hi)
      (Nat.dvd_sub (dvd_mul_of_dvd_right h1 c) (dvd_mul_of_dvd_right h2 a))
  have hreal : (h : ℝ) ≤ c*(b : ℝ) - a*(d : ℝ) := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show h + a*d ≤ c*b by omega)
  calc
    _ ≤ c*(b : ℝ) - a*(d : ℝ) := hreal
    _ = (c / (d : ℝ) - a / (b : ℝ)) * (b*d : ℝ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_mul hbQ hdQ hdr.le (hbr.le.trans hbQ))
      (sub_nonneg.mpr hlt.le)

/-- In the last pair, F divides the sum of squares, including its powers.
The reduced denominator after subtracting all known terms divides F*B. -/
theorem pair_dvd {F B a b : ℕ} (hF : 0 < F) (hB : F.Coprime B)
    (h : F^2 ∣ F*B*(a^2+b^2)) : F ∣ a^2+b^2 := by
  apply hB.dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_left hF).mp
  rwa [← mul_assoc, ← sq]

/-- Two candidates for the pivot have the same square modulo M² after
removing the singleton primes. D is a unit and Z is fixed by earlier terms. -/
theorem pivot_square {M D Z x y : ℕ} (hu : (M^2).Coprime D)
    (hx : M^2 ∣ D + Z*x^2) (hy : M^2 ∣ D + Z*y^2) :
    x^2 ≡ y^2 [MOD M^2] := by
  have h := (hy.modEq_zero_nat.mul_right (x^2)).trans
    (by simpa only [zero_mul] using (hx.zero_modEq_nat.mul_right (y^2)) :
      0 * x^2 ≡ (D + Z*x^2)*y^2 [MOD M^2])
  rw [add_mul, add_mul, mul_right_comm Z] at h
  exact Nat.ModEq.cancel_left_of_coprime hu.gcd_eq_one
    (Nat.ModEq.add_right_cancel' _ h)

/-- All three candidate orders cannot cost too much. P is the log product
of the earlier roots, T the good simple part of this product. D and Z record
double and triple marks. R is the weight of simple denominator primes.
Each signed cost omits the initial P and the disclosed square part. -/
theorem pivot_budget {a b c P T D Z R u v w δ : ℝ}
    (hd : 0 ≤ δ)
    (hab : a + b ≤ 4 - 18*δ) (hp : P ≤ 2 - 2*δ)
    (hs : 2*c - δ ≤ P) (ht : P - 4*δ ≤ T) (hr : 1 - 6*δ ≤ R)
    (hc : 2*R + T + D + 2*Z ≤ a+b+c) (hz : 0 ≤ Z)
    (hu : u+v+w ≤ a+b+c - 3*T + D) :
    P + δ + max 0 (min u (min v w)) ≤ 2 - δ := by
  have h : 3 * min u (min v w) ≤ u+v+w := by
    have h1 := min_le_left u (min v w)
    have h2 := (min_le_right u (min v w)).trans (min_le_left v w)
    have h3 := (min_le_right u (min v w)).trans (min_le_right v w)
    linarith
  rcases max_choice (0 : ℝ) (min u (min v w)) with e | e <;> rw [e] <;> linarith

end OMA.ThreeRoots

#print axioms OMA.ThreeRoots.divisor_spacing
#print axioms OMA.ThreeRoots.pair_dvd
#print axioms OMA.ThreeRoots.pivot_square
#print axioms OMA.ThreeRoots.pivot_budget
