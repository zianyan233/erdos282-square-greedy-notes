import GridPricing
import WholeWord

/-!
# Families with shared prime support, at arbitrary outside multiplicity

A finite Euler product pays for all allowed roots. In a whole-word family
the necessary primes occur in q or in the gain product of the integral
matrix. The support may depend on the family.
-/

open Finset Real
noncomputable section
namespace SquareProbe

variable {D A : Finset ℕ} {σ : ℝ} {Y q r K : ℕ}

def euler (D : Finset ℕ) (σ : ℝ) : ℝ := ∏ p ∈ D, 1 / (1 - (p : ℝ) ^ (-σ))

theorem prime_factor_lt (hs : 0 < σ) {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ (-σ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hs)

theorem euler_one (hD : ∀ p ∈ D, Nat.Prime p) (hs : 0 < σ) : 1 ≤ euler D σ := by
  refine one_le_prod ?_
  intro p hp
  rw [one_le_div (sub_pos.mpr (prime_factor_lt hs (hD p hp)))]
  exact sub_le_self _ (by positivity)

theorem recover {n : ℕ} (hn : n ≠ 0) (hd : n.primeFactors ⊆ D) :
    ∏ p : D, (p : ℕ) ^ n.factorization p = n := by
  rw [prod_coe_sort D (fun p => p ^ n.factorization p)]
  refine (prod_subset hd ?_).symm.trans (Nat.prod_primeFactors_pow_factorization hn).symm
  intro p _ hp
  rw [← Nat.support_factorization] at hp
  rw [Finsupp.notMem_support_iff.mp hp, pow_zero]

/-- Rankin's bound for an arbitrary finite alphabet of positive integers.
Use a finite box of exponent vectors, then bound each geometric series. -/
theorem root_moment (hD : ∀ p ∈ D, Nat.Prime p) (hs : 0 < σ)
    (hA : ∀ n ∈ A, n ≠ 0 ∧ n.primeFactors ⊆ D) :
    ∑ n ∈ A, (n : ℝ) ^ (-σ) ≤ euler D σ := by
  classical
  let F (n : ℕ) (p : D) := n.factorization p
  let k (p : D) := (A.sup fun n => F n p) + 1
  let w (p : D) (i : ℕ) := ((p.val : ℝ) ^ (-σ)) ^ i
  let box := Fintype.piFinset fun p : D => range (k p)
  have hj : Set.InjOn F A := by
    intro n hn m hm h
    have h₁ : ∏ p : D, (p : ℕ) ^ F n p = n := recover (hA n hn).1 (hA n hn).2
    have h₂ : ∏ p : D, (p : ℕ) ^ F m p = m := recover (hA m hm).1 (hA m hm).2
    rw [h] at h₁
    exact h₁.symm.trans h₂
  have hsub : A.image F ⊆ box := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    exact Fintype.mem_piFinset.mpr fun p => mem_range.mpr
      (Nat.lt_succ_of_le (le_sup (f := fun m => F m p) hn))
  calc
    _ = ∑ x ∈ A.image F, ∏ p : D, w p (x p) := by
      rw [sum_image hj]
      refine sum_congr rfl fun n hn => ?_
      have he := recover (hA n hn).1 (hA n hn).2
      conv_lhs => rw [← he, Nat.cast_prod, ← Real.finsetProd_rpow _ _ (by intros; positivity)]
      apply prod_congr rfl
      intro p _
      rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm,
        Real.rpow_mul_natCast (by positivity)]
    _ ≤ ∑ x ∈ box, ∏ p : D, w p (x p) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => prod_nonneg fun _ _ => by
        unfold w; positivity
    _ = ∏ p : D, ∑ j ∈ range (k p), w p j := (prod_univ_sum _ w).symm
    _ ≤ _ := by
      unfold euler
      rw [← prod_coe_sort D (fun p => 1 / (1 - (p : ℝ) ^ (-σ)))]
      apply prod_le_prod
      · intro p _
        exact sum_nonneg fun j _ => by unfold w; positivity
      intro p _
      rw [le_div_iff₀ (sub_pos.mpr (prime_factor_lt hs (hD p p.property)))]
      unfold w
      rw [geom_sum_mul_neg]
      exact sub_le_self _ (by positivity)

theorem small_roots (hY : 0 < Y) (hD : ∀ p ∈ D, Nat.Prime p) (hs : 0 < σ)
    (hA : ∀ n ∈ A, n ≠ 0 ∧ n.primeFactors ⊆ D) :
    ((A.filter (· ≤ Y)).card : ℝ) ≤ (Y : ℝ) ^ σ * euler D σ := by
  have hy : (0 : ℝ) < Y := by positivity
  have h := root_moment (A := A.filter (· ≤ Y)) hD hs (fun n hn => hA n (mem_filter.mp hn).1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [Finset.mul_sum, Finset.cast_card]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (hA n h₁).1
  rw [Real.rpow_neg hn'.le, ← div_eq_mul_inv, one_le_div (by positivity)]
  exact Real.rpow_le_rpow hn'.le (by exact_mod_cast h₂) hs.le

/-- Explicit height-free upper bound on the number of distinct inputs. -/
def supportPrice (q Y K : ℕ) (D : Finset ℕ) (σ : ℝ) :=
  ((q : ℝ) / 12) ^ σ *
    ((Y : ℝ) ^ σ * euler D σ + (q : ℝ) / Y ^ 2 + 1) ^ (1 - σ) *
    (euler D σ ^ K * exp ((4 : ℝ) ^ σ))

theorem price_le_support (q K : ℕ) (hY : 0 < Y) (hD : ∀ p ∈ D, Nat.Prime p) (hs : 0 < σ)
    (ht : σ ≤ 1) (hA : ∀ n ∈ A, n ≠ 0 ∧ n.primeFactors ⊆ D) :
    price q Y K A σ (euler D σ) ≤ supportPrice q Y K D σ := by
  have hz : 0 < euler D σ := zero_lt_one.trans_le (euler_one hD hs)
  unfold price supportPrice
  refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (add_le_add_left (add_le_add_left (small_roots hY hD hs hA) _) _) (sub_nonneg.mpr ht))
    (by positivity)) (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity) (by positivity)
  let v (n : ℕ) := (4 / (n : ℝ)) ^ σ / euler D σ
  have hv : ∑ n ∈ A, v n ≤ (4 : ℝ) ^ σ := by
    have he (n : ℕ) : (4 / (n : ℝ)) ^ σ = (4 : ℝ) ^ σ * (n : ℝ) ^ (-σ) := by
      rw [Real.div_rpow (by norm_num) (by positivity), Real.rpow_neg (by positivity),
        div_eq_mul_inv]
    simp only [v, he, ← sum_div, ← Finset.mul_sum]
    rw [div_le_iff₀ hz]
    exact mul_le_mul_of_nonneg_left (root_moment hD hs hA) (by positivity)
  apply le_trans _ (Real.exp_le_exp.mpr hv)
  rw [Real.exp_sum]
  refine prod_le_prod (fun _ _ => by positivity) fun n _ => ?_
  rw [add_comm]
  exact Real.add_one_le_exp _

end SquareProbe
