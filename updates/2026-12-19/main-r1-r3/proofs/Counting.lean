import FormalConjectures.ErdosProblems.«282»

/-!
# Finite inequalities for the inert-prime and global counts

The mask is the support of a single positive valuation layer, with the final
three flags denoting groups of earlier vertices. Each group may have more
than one marked vertex. The second part gives real inequalities for the
weighted graph proof. Converting words to these numerical inputs and counting
the encodings are separate paper arguments.
-/

namespace OMA.Counting

/-- For one row, the weight of an occupied lcm layer is one. Subtract two
when vertex zero occurs and no other mark is outside the row. The arguments
give occurrence of zero, a mark inside the row, and a mark outside it. -/
def row (zero inside outside : Bool) : ℤ :=
  (if zero || inside then 1 else 0) - (if zero && !outside then 2 else 0)

/-- The twelve weighted rows. Positions 7 to 9 are the three equal-capacity
groups, and 3 to 6 are singleton earlier vertices. -/
def rows (a b c d e f g h i j : Bool) : ℤ :=
  6 * row a (c || d) (b || e || f || g || h || i || j)
  + 3 * row a (c || e || f) (b || d || g || h || i || j)
  + row a (c || e || g || h) (b || d || f || i || j)
  + row a (c || e || g || i) (b || d || f || h || j)
  + row a (c || e || g || j) (b || d || f || h || i)
  + row a (c || f || g || h || i) (b || d || e || j)
  + row a (c || f || g || h || j) (b || d || e || i)
  + row a (c || f || g || i || j) (b || d || e || h)
  + 8 * row a (b || c) (d || e || f || g || h || i || j)
  + 4 * row a (b || c || h) (d || e || f || g || i || j)
  + 4 * row a (b || c || i) (d || e || f || g || h || j)
  + 4 * row a (b || c || j) (d || e || f || g || h || i)

def cost (a b c d e f g h i j : Bool) : ℤ :=
  9 * (a.toNat : ℤ) + 12 * b.toNat + 23 * c.toNat
  + 14 * ((d.toNat : ℤ) + e.toNat + f.toNat + g.toNat)
  + 12 * ((h.toNat : ℤ) + i.toNat + j.toNat)

/-- A singleton in the first seven positions cannot be the entire support
of a layer with repeated maximum. For a group-only singleton the table
already works without the additional contribution of the repeated mark. -/
def valid (a b c d e f g h i j : Bool) : Prop :=
  (h || i || j) = true ∨
    a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat ≠ 1

instance (a b c d e f g h i j : Bool) : Decidable (valid a b c d e f g h i j) := by
  unfold valid
  infer_instance

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem layer :
    ∀ a b c d e f g h i j : Bool, valid a b c d e f g h i j →
      rows a b c d e f g h i j ≤ cost a b c d e f g h i j := by
  decide +kernel

-- A late layer intersecting a special vertex may lose at most 35.
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem late_layer :
    ∀ a b c d e f g h i j : Bool,
      rows a b c d e f g h i j ≤ cost a b c d e f g h i j +
        (if a || b || c then 35 else 0) := by
  decide +kernel

end OMA.Counting

#print axioms OMA.Counting.layer
#print axioms OMA.Counting.late_layer

namespace OMA.Counting

theorem layers {ι : Type} (s : Finset ι) (m : ι → ℝ)
    (a b c d e f g h i j : ι → Bool)
    (hm : ∀ t ∈ s, 0 ≤ m t)
    (hv : ∀ t ∈ s, valid (a t) (b t) (c t) (d t) (e t) (f t) (g t) (h t) (i t) (j t)) :
    (∑ t ∈ s, m t * rows (a t) (b t) (c t) (d t) (e t) (f t) (g t) (h t) (i t) (j t))
      ≤ ∑ t ∈ s, m t * cost (a t) (b t) (c t) (d t) (e t) (f t) (g t) (h t) (i t) (j t) := by
  apply Finset.sum_le_sum
  intro t ht
  apply mul_le_mul_of_nonneg_left _ (hm t ht)
  exact Int.cast_le.mpr (layer _ _ _ _ _ _ _ _ _ _ (hv t ht))

theorem inert_budget {x a b c u v ρ δ L : ℝ}
    (ha : a ≤ x - 1) (hb : b ≤ 2*x/3 - 1) (hc : c ≤ 4*x/9 - 1)
    (hu : u ≤ x * ((2/3)^3 + (2/3)^4 + (2/3)^5 + (2/3)^6))
    (hv : v ≤ 3*x*(2/3)^7)
    (hl : L ≤ 9*a + 12*b + 23*c + 14*u + 12*v + 35*ρ)
    (hrows : 55 - 35*δ ≤ L) :
    72171 ≤ 28661*x + 25515*(δ + ρ) := by
  linarith

theorem inert_row {x ρ δ : ℝ} {ι : Type} (s : Finset ι) (w K digit : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = 35) (hdigit : ∑ i ∈ s, w i * digit i = 20)
    (h : ∑ i ∈ s, w i * K i ≤ 28661*x/729 - 44 + 35*ρ)
    (hslack : 28661*x + 25515*(δ + ρ) < 72171) :
    ∃ i ∈ s, K i - digit i < 1 - δ := by
  by_contra! hc
  have htot : (∑ i ∈ s, w i * (1 - δ + digit i)) ≤ ∑ i ∈ s, w i * K i :=
    Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (by linarith [hc i hi]) (hw i hi)
  simp_rw [mul_add (w _) (1 - δ)] at htot
  rw [Finset.sum_add_distrib, hdigit, ← Finset.sum_mul, hsum] at htot
  linarith

theorem triangle_dvd {X Y Z d u k s t : ℤ} (hcop : IsCoprime Z (Y^2))
    (hcon : Z ∣ s^2 * Y^2 + t^2 * X^2) (hline : d*Z = u*X + k*Y^2) :
    Z ∣ s^2 * u^2 + t^2 * k^2 * Y^2 := by
  apply hcop.dvd_of_dvd_mul_left
  have h₁ := dvd_mul_of_dvd_left hcon (u^2)
  have h₂ : Z ∣ u*X + k*Y^2 := by rw [← hline]; exact dvd_mul_left _ _
  have h₃ := dvd_mul_of_dvd_left h₂ (t^2 * (u*X-k*Y^2))
  convert dvd_sub h₁ h₃ using 1
  ring

theorem three_bins {a x l r t : ℝ} (hl : a/2 < l+x) (hr : a/2 < r+x)
    (hm : x ≤ t) (h : l+r+t+x ≤ a) : False := by linarith

theorem global_volume {ξ w T V D σ ε s : ℝ}
    (h : 2*w + 2*T + 3*V + 4*D ≤ 3*ξ + ε)
    (hs : T/3 ≤ s) :
    σ + w/2 + T - s + V + D ≤ σ + ξ - w/6 - D/3 + ε/3 := by linarith

end OMA.Counting

#print axioms OMA.Counting.layers
#print axioms OMA.Counting.inert_budget
#print axioms OMA.Counting.inert_row
#print axioms OMA.Counting.triangle_dvd
#print axioms OMA.Counting.three_bins
#print axioms OMA.Counting.global_volume
