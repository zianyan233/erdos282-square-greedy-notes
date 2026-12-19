import FormalConjectures.ErdosProblems.«282»

/-!
# The dimension and divisibility argument for odd square gaps

This file checks the finite dimension comparison, the geometric estimate and
the integer auxiliary relation in OddGapPolynomial.md. The construction of
the reduction vectors by polynomial division and the independence proof for
the actual moving blocks remain separate inputs.
-/

open Filter

namespace OMA.PolynomialGap

def width (b : ℕ) := (8 * (3^(32-b) * 5^b)) / 2^32

abbrev Columns (b : ℕ) := Fin (width b) × Fin (width b) × (Fin 32 → Bool)

abbrev Rows (b : ℕ) := Fin (1600 * 4^32 * 2^b)

theorem count (b : ℕ) (hb : b ≤ 32) :
    1600 * 4^32 * 2^b < width b * (width b * 2^32) := by
  interval_cases b <;> decide

theorem dimensions (b : ℕ) (hb : b ≤ 32) :
    Fintype.card (Rows b) < Fintype.card (Columns b) := by
  simpa only [Rows, Columns, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool] using count b hb

theorem degree_sum (w : ℕ → ℚ) (h : ∀ i, 3*w i ≤ 2*w (i+1))
    (hp : 0 ≤ w 0) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), w i ≤ 3*w n := by
  induction n with
  | zero => simpa using (show w 0 ≤ 3*w 0 by linarith)
  | succ i ih =>
    rw [Finset.sum_range_succ]
    linarith only [h i, ih]

theorem budget (b : ℕ) :
    2 * width b * 2^32 + 3 * (3^(32-b) * 5^b) ≤ 19 * (3^(32-b) * 5^b) := by
  unfold width
  linarith only [Nat.div_mul_le_self (8 * (3^(32-b) * 5^b)) (2^32)]

variable {I J : Type} [Fintype I] [Fintype J]

theorem integer_kernel (V : I → J → ℤ) (h : Fintype.card J < Fintype.card I) :
    ∃ c : I → ℤ, (∑ i, c i • V i) = 0 ∧ ∃ i, c i ≠ 0 := by
  apply Fintype.not_linearIndependent_iff.mp
  intro hi
  have hle := hi.fintype_card_le_finrank
  rw [Module.finrank_pi] at hle
  exact h.not_ge hle

theorem charge (V : I → J → ℤ) (c x : I → ℤ) (r : J → ℤ)
    (a q : ℤ) (hc : ∑ i, c i • V i = 0)
    (h : ∀ i, q ∣ a*x i - ∑ j, V i j * r j) :
    q ∣ a * ∑ i, c i * x i := by
  have hvanish : ∑ i, c i * ∑ j, V i j * r j = 0 := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have hz := congrFun hc j
    simp only [Finset.sum_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hz
    rw [← Finset.sum_mul, hz, zero_mul]
  have hd := Finset.dvd_sum (s := Finset.univ) (fun i _ => dvd_mul_of_dvd_right (h i) (c i))
  simp only [mul_sub, Finset.sum_sub_distrib, hvanish, sub_zero] at hd
  simp_rw [mul_left_comm _ a] at hd
  rwa [← Finset.mul_sum] at hd

/-- A common matrix of congruences, with fewer rows than columns, forces
a fixed nonzero integer relation eventually. Each individual evaluation
may use its own modulus and its own values of the reduced monomials. -/
theorem eventual_relation (V : I → J → ℤ) (h : Fintype.card J < Fintype.card I)
    (x : ℕ → I → ℤ) (r : ℕ → J → ℤ) (a : ℤ) (ha : a ≠ 0)
    (q H : ℕ → ℤ)
    (hr : ∀ᶠ t in atTop, ∀ i, q t ∣ a*x t i - ∑ j, V i j * r t j)
    (hx : ∀ᶠ t in atTop, ∀ i, |x t i| ≤ H t)
    (hg : ∀ C : ℤ, ∀ᶠ t in atTop, C * H t < q t) :
    ∃ c : I → ℤ, (∃ i, c i ≠ 0) ∧ ∀ᶠ t in atTop, ∑ i, c i * x t i = 0 := by
  obtain ⟨c,hc,hne⟩ := integer_kernel V h
  refine ⟨c,hne,?_⟩
  filter_upwards [hr,hx,hg (|a| * ∑ i, |c i|)] with t ht hxt hgt
  have hd := charge V c (x t) (r t) a (q t) hc ht
  have hb : |∑ i, c i * x t i| ≤ (∑ i, |c i|) * H t := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hxt i) (abs_nonneg _))
  rw [mul_assoc] at hgt
  have he := Int.eq_zero_of_abs_lt_dvd hd
    (by rw [abs_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (abs_nonneg a)) hgt)
  exact (mul_eq_zero.mp he).resolve_left ha

theorem block_contradiction (b : ℕ) (hb : b ≤ 32)
    (V : Columns b → Rows b → ℤ) (x : ℕ → Columns b → ℤ)
    (r : ℕ → Rows b → ℤ) (a : ℤ) (ha : a ≠ 0) (z H : ℕ → ℤ)
    (hr : ∀ᶠ t in atTop, ∀ i, (z t)^20 ∣ a*x t i - ∑ j, V i j * r t j)
    (hx : ∀ᶠ t in atTop, ∀ i, |x t i| ≤ H t)
    (hg : ∀ C : ℤ, ∀ᶠ t in atTop, C * H t < (z t)^20)
    (hi : ∀ c : Columns b → ℤ, (∃ i, c i ≠ 0) →
      ∀ᶠ t in atTop, ∑ i, c i * x t i ≠ 0) : False := by
  obtain ⟨c,hc,he⟩ := eventual_relation V (dimensions b hb) x r a ha (fun t => (z t)^20) H hr hx hg
  obtain ⟨_, heq, hne⟩ := (he.and (hi c hc)).exists
  exact hne heq

end OMA.PolynomialGap
