import FormalConjectures.ErdosProblems.«282»

/-!
# Exact checks from the true denominator analysis

The first results give a family of two-step greedy words, directly for
the upstream recursion, with a cubic jump and no denominator loss.
The last result checks the three-step contraction from a lower bound
on primitive coefficient height supplied as an explicit hypothesis.
-/

open Erdos282

namespace OMA.TrueHeight

/-- A denominator one unit below an exact multiple has a prescribed
least admissible denominator, provided that candidate is available. -/
theorem first_denominator {a b d : ℕ} (A : Set ℕ)
    (ha : 1 < a) (hd : d ∈ A) (h : a*d = b+1) :
    sInf {n : ℕ | n ∈ A ∧ 1/((a:ℚ)/b) ≤ (n:ℚ)} = d := by
  have hpa : 0 < a := by omega
  have he (n : ℕ) : 1/((a:ℚ)/b) ≤ (n:ℚ) ↔ b ≤ a*n := by
    rw [one_div, inv_div, div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast Iff.rfl
  apply IsLeast.csInf_eq
  refine ⟨⟨hd,(he d).mpr (by omega)⟩, ?_⟩
  intro n hn
  have hbn := (he n).mp hn.2
  by_contra! hlt
  have hle := Nat.mul_le_mul_left a (show n+1 ≤ d by omega)
  rw [mul_add, mul_one] at hle
  omega

/-- This identity makes the fraction reduced and rules out common
prime divisors of the current denominator and the chosen square. -/
theorem coprime_pair {a L x : ℕ} (h : a*x^2 = L^2+1) :
    a.Coprime (L^2) ∧ (L^2).Coprime (x^2) := by
  have hcop : (a*x^2).Coprime (L^2) := by
    rw [h]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  exact ⟨Nat.Coprime.of_dvd_left (dvd_mul_right a (x^2)) hcop,
         (Nat.Coprime.of_dvd_left (dvd_mul_left (x^2) a) hcop).symm⟩

/-- The first two choices are the distinct squares x² and (x L)². -/
theorem two_step {a L x : ℕ} (ha : 1 < a) (hL : 1 < L) (hx : 0 < x)
    (h : a*x^2 = L^2+1) :
    greedyUnitFractionRem {n | IsSquare n} ((a:ℚ)/(L^2:ℕ)) 0 =
        1/(((x*L)^2:ℕ):ℚ) ∧
    greedyUnitFractionRem {n | IsSquare n} ((a:ℚ)/(L^2:ℕ)) 1 = 0 := by
  let A := {n : ℕ | IsSquare n}
  have hLp : 0 < L := by omega
  have hap : 0 < a := by omega
  have hr : 0 < (a:ℚ)/(L^2:ℕ) := by positivity
  have hfirst := first_denominator A ha
    (show x^2 ∈ A from ⟨x, pow_two x⟩) h
  have heq : (a:ℚ)/(L^2:ℕ) - 1/((x^2:ℕ):ℚ) = 1/(((x*L)^2:ℕ):ℚ) := by
    have hrat : (a:ℚ)*x^2 = (L:ℚ)^2+1 := by exact_mod_cast h
    push_cast
    field_simp
    linarith
  have hcomp : (x*L)^2 ∈ A \ {x^2} := by
    refine ⟨⟨x*L, pow_two (x*L)⟩,?_⟩
    change (x*L)^2 ≠ x^2
    have hlt : x < x*L := by simpa using (Nat.mul_lt_mul_of_pos_left hL hx)
    nlinarith
  have hlast : sInf {n : ℕ | n ∈ A \ {x^2} ∧ 1/(1/(((x*L)^2:ℕ):ℚ)) ≤ (n:ℚ)}
      = (x*L)^2 := by
    simp only [one_div, inv_inv, Nat.cast_le]
    exact IsLeast.csInf_eq ⟨⟨hcomp,le_rfl⟩,fun n hn => hn.2⟩
  have hp : 0 < 1/(((x*L)^2:ℕ):ℚ) := by positivity
  change greedyUnitFractionRem A _ 0 = _ ∧ greedyUnitFractionRem A _ 1 = 0
  constructor
  · rw [greedyUnitFractionRem, if_neg hr.not_ge]
    exact hfirst ▸ heq
  · rw [greedyUnitFractionRem, if_neg hr.not_ge]
    dsimp only
    rw [hfirst,heq,greedyUnitFractionRem,if_neg hp.not_ge]
    dsimp only
    rw [hlast, sub_self]

/-- Taking t = 2s gives x = t²+1 and L = x²+(t³+3t)/2.
In particular the second root lies between x³ and 2x³. -/
theorem cubic_family (s : ℕ) (hs : 0 < s) :
    let x := 4*s^2+1
    let u := 4*s^3+3*s
    let L := x^2+u
    let a : ℕ := x^2+2*u+s^2+1
    a.Coprime (L^2) ∧ (L^2).Coprime (x^2) ∧
    x^3 < x*L ∧ x*L < 2*x^3 ∧
    greedyUnitFractionRem {n | IsSquare n} ((a:ℚ)/(L^2:ℕ)) 0 =
        1/(((x*L)^2:ℕ):ℚ) ∧
    greedyUnitFractionRem {n | IsSquare n} ((a:ℚ)/(L^2:ℕ)) 1 = 0 := by
  intro x u L a
  have hx : 0 < x := by unfold x; positivity
  have hu : 0 < u := by unfold u; positivity
  have hx2 : 0 < x^2 := by positivity
  have hL : 1 < L := by unfold L; omega
  have ha : 1 < a := by unfold a; omega
  have h : a*x^2 = L^2+1 := by unfold a L u x; ring
  have hlu : u < x^2 := by
    unfold u x
    have h1 : s^3 ≤ s^4 := Nat.pow_le_pow_right hs (by omega)
    have h2 : s ≤ s^2 := by nlinarith
    nlinarith
  refine ⟨(coprime_pair h).1,(coprime_pair h).2,?_,?_,two_step ha hL hx h⟩
  · unfold L
    nlinarith [Nat.mul_pos hx hu]
  · unfold L
    nlinarith [Nat.mul_lt_mul_of_pos_left hlu hx]

/-- The linear loss terms control all three primitive coefficients.
Here a,b,c are their individual log numerators before accumulated losses. -/
theorem primitive_bound {a b c l m d e f : ℝ}
    (he : 0 ≤ e) (hf : 0 ≤ f)
    (ha : a+2*l ≤ 2*d) (hb : b+2*m ≤ 2*e) (hc : c ≤ 2*f)
    (hl : l ≤ d) (hm : m ≤ e) (hl0 : 0 ≤ l) (hm0 : 0 ≤ m) :
    max a (max (b+2*l) (c+2*(l+m))) ≤ 2*(d+e+f) := by
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

/-- The lower bound for a failed quartering is an explicit premise.
U,V,W,X are four consecutive shifted denominator scales. -/
theorem triple_contraction {U V W X w η C : ℝ}
    (hp : 0 < η) (hC : 0 ≤ η*U + 2*C)
    (hw : U-w ≤ 2*U-V) (hd : 0 ≤ 2*U-V)
    (he : 0 ≤ 2*V-W) (hf : 0 ≤ 2*W-X)
    (h : η*w+C ≤ 2*((2*U-V)+(2*V-W)+(2*W-X))) :
    X ≤ (8-η/(4+2*η))*U := by
  have hsmall : U-w ≤ (2*U-V)+(2*V-W)+(2*W-X) := by linarith
  have hcost := mul_le_mul_of_nonneg_left hsmall hp.le
  have hsum : η*U ≤ (4+2*η)*((2*U-V)+(2*V-W)+(2*W-X)) := by
    linarith
  have hsum' : (2*U-V)+(2*V-W)+(2*W-X) ≤ 8*U-X := by linarith
  rw [sub_mul,le_sub_iff_add_le,div_mul_eq_mul_div]
  have hp' : 0 < 4+2*η := by linarith
  linarith [(div_le_iff₀ hp').mpr (show η*U ≤ ((2*U-V)+(2*V-W)+(2*W-X))*(4+2*η)
    by rwa [mul_comm _ (4+2*η)])]

end OMA.TrueHeight

#print axioms OMA.TrueHeight.first_denominator
#print axioms OMA.TrueHeight.coprime_pair
#print axioms OMA.TrueHeight.two_step
#print axioms OMA.TrueHeight.cubic_family
#print axioms OMA.TrueHeight.primitive_bound
#print axioms OMA.TrueHeight.triple_contraction
