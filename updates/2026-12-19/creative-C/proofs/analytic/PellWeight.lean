import FormalConjectures.ErdosProblems.«282»

/-!
# Unbounded inverse-edge ratios for numerator weights

The witness is a two-term Pell word. Both inputs terminate under the
upstream recursion. This result rules out a proposed summation method.
-/

open Erdos282 Filter

namespace OMA.AnalyticTransfer

noncomputable def weight (f : ℤ → ℝ) (s : ℝ) (x : ℚ) : ℝ :=
  f x.num / (x.den : ℝ) ^ s

theorem pell (B : ℕ) :
    ∃ n u : ℕ, B < n ∧ n < u ∧ u^2 + 1 = 2*n^2 := by
  induction B with
  | zero => exact ⟨5, 7, by decide⟩
  | succ B ih =>
    obtain ⟨n,u,hn,hu,h⟩ := ih
    exact ⟨2*u+3*n,3*u+4*n,by omega,by omega,by nlinarith only [h]⟩

theorem reduced (a b : ℕ) (hb : 0 < b) (hc : Nat.Coprime a b) :
    ((a : ℚ)/b).num = (a : ℤ) ∧ ((a : ℚ)/b).den = b := by
  have hc' : Nat.Coprime (a : ℤ).natAbs (b : ℤ).natAbs := by simpa using hc
  have hb' : 0 < (b : ℤ) := by exact_mod_cast hb
  constructor
  · simpa using Rat.num_div_eq_of_coprime hb' hc'
  · apply Int.ofNat_inj.mp
    simpa only [Int.cast_natCast] using Rat.den_div_eq_of_coprime hb' hc'

theorem unbounded (f : ℤ → ℝ) (hf : 0 < f 2) (s : ℝ) (hs : 0 < s)
    (C : ℝ) (B : ℕ) :
    ∃ x y : ℚ, 0 < y ∧ y < x ∧ x < 1 / ((B : ℚ)+1)^2 ∧
      x.num = 2 ∧ y.num = 1 ∧
      greedyUnitFractionRem {d | IsSquare d} x 0 = y ∧
      greedyUnitFractionRem {d | IsSquare d} x 1 = 0 ∧
      greedyUnitFractionRem {d | IsSquare d} y 0 = 0 ∧
      C * weight f s y < weight f s x := by
  have lim : Tendsto (fun k : ℕ => (k : ℝ)^s) atTop atTop :=
    (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  obtain ⟨k,hk⟩ := eventually_atTop.1
    (lim.eventually (eventually_gt_atTop (C * f 1 / f 2)))
  obtain ⟨n,u,hn,hu,hpell⟩ := pell (k+B+1)
  have hn0 : 0 < n := by omega
  have hu0 : 0 < u := by omega
  have hnsq : k ≤ n^2 := by nlinarith
  have hcmp : C * f 1 < ((n^2 : ℕ) : ℝ)^s * f 2 := (div_lt_iff₀ hf).mp (hk _ hnsq)
  have hq : (u : ℚ)^2 + 1 = 2*(n : ℚ)^2 := by exact_mod_cast hpell
  let x : ℚ := 2/(u : ℚ)^2
  let y : ℚ := 1/((n*u : ℕ) : ℚ)^2
  have odd : Odd (u^2) := ⟨n^2 - 1, by omega⟩
  have hredx : x.num = 2 ∧ x.den = u^2 := by
    simpa [x] using reduced 2 (u^2) (by positivity) (Nat.coprime_two_left.mpr odd)
  have hredy : y.num = 1 ∧ y.den = (n*u)^2 := by
    have hy0 := reduced 1 ((n*u)^2) (by positivity) (by simp)
    rw [Nat.cast_pow] at hy0
    simpa only [y, Nat.cast_one] using hy0
  have hy : 0 < y := by unfold y; positivity
  have hx : 0 < x := by unfold x; positivity
  have hsub : x - 1/(n : ℚ)^2 = y := by
    unfold x y
    push_cast
    field_simp
    linarith only [hq]
  have hix : 1/x = (n : ℚ)^2 - 1/2 := by
    unfold x
    field_simp
    linarith only [hq]
  have hiy : 1/y = (((n*u)^2 : ℕ) : ℚ) := by simp [y]
  let A : Set ℕ := {d | IsSquare d}
  have first : sInf {d : ℕ | d ∈ A ∧ 1/x ≤ d} = n^2 := by
    apply IsLeast.csInf_eq
    refine ⟨⟨⟨n,pow_two n⟩, ?_⟩, ?_⟩
    · rw [hix, Nat.cast_pow]
      linarith
    · rintro j ⟨_, hj⟩
      rw [hix] at hj
      by_contra! hlt
      have : (j : ℚ) + 1 ≤ (n : ℚ)^2 := by exact_mod_cast hlt
      linarith
  have last (S : Set ℕ) (hS : (n*u)^2 ∈ S) :
      sInf {d : ℕ | d ∈ S ∧ 1/y ≤ d} = (n*u)^2 := by
    simp only [hiy]
    apply IsLeast.csInf_eq
    refine ⟨⟨hS, le_rfl⟩, ?_⟩
    rintro j ⟨_, hj⟩
    exact_mod_cast hj
  have hA : (n*u)^2 ∈ A := ⟨n*u,pow_two _⟩
  have hD : (n*u)^2 ∈ A \ {n^2} := by
    have hnlt : n < n*u := by nlinarith
    exact ⟨hA, (Nat.pow_lt_pow_left hnlt (by decide : 2 ≠ 0)).ne'⟩
  refine ⟨x,y,hy,?_,?_,hredx.1,hredy.1,?_,?_,?_,?_⟩
  · linarith only [hsub, show (0 : ℚ) < 1/(n : ℚ)^2 by positivity]
  · unfold x
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : (B : ℚ) + 2 ≤ n := by exact_mod_cast (show B + 2 ≤ n by omega)
    nlinarith
  · change greedyUnitFractionRem A x 0 = y
    simp only [greedyUnitFractionRem, if_neg hx.not_ge, first, Nat.cast_pow, hsub]
  · change greedyUnitFractionRem A x 1 = 0
    simp only [greedyUnitFractionRem, if_neg hx.not_ge, first, Nat.cast_pow, hsub,
      if_neg hy.not_ge, last _ hD]
    exact sub_self y
  · change greedyUnitFractionRem A y 0 = 0
    simp only [greedyUnitFractionRem, if_neg hy.not_ge, last _ hA, Nat.cast_pow]
    exact sub_self y
  · unfold weight
    rw [hredx.1, hredx.2, hredy.1, hredy.2, mul_pow n u, Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity), ← mul_div_assoc,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_right hcmp
      (show 0 < ((u^2 : ℕ) : ℝ)^s by positivity)]

#print axioms pell
#print axioms reduced
#print axioms unbounded

end OMA.AnalyticTransfer

