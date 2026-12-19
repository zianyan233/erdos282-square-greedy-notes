import FormalConjectures.ErdosProblems.«282»

/-!
# A uniform divisor bound for counting shifted greedy square expansions

Bernoulli's inequality controls the factors for the finitely many small primes.
All larger primes absorb their divisor counts with no constant loss.
-/

namespace OMA.Checkpoint

private theorem small_factor_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p e : ℕ, 2 ≤ p →
      (e : ℝ) + 1 ≤ K * ((p : ℝ) ^ δ) ^ e := by
  let u : ℝ := (2:ℝ) ^ δ - 1
  have hu : 0 < u := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hδ)
  let K := max 1 u⁻¹
  have hK : 1 ≤ K := le_max_left ..
  have huK : 1 ≤ K * u :=
    (inv_mul_cancel₀ hu.ne').symm.le.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hu.le)
  refine ⟨K, hK, ?_⟩
  intro p e hp
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hu' : 1 + u = (2:ℝ) ^ δ := by unfold u; ring
  have hpow : 1 + e * u ≤ ((p : ℝ) ^ δ) ^ e := by
    refine (one_add_mul_le_pow (by linarith : -2 ≤ u) e).trans ?_
    rw [hu']
    exact pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_rpow (by norm_num) hp' hδ.le) e
  calc
    (e : ℝ) + 1 ≤ K * (1 + e * u) := by
      nlinarith [mul_le_mul_of_nonneg_left huK (Nat.cast_nonneg (α := ℝ) e)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by linarith)

theorem divisor_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  obtain ⟨K,hK,hsmall⟩ := small_factor_bound hδ
  obtain ⟨M,hM⟩ := exists_nat_ge ((2:ℝ) ^ δ⁻¹)
  refine ⟨K ^ M, one_le_pow₀ hK, ?_⟩
  intro n hn
  let c (p : ℕ) := if p < M then K else 1
  have hc : (∏ p ∈ n.primeFactors, c p) ≤ K ^ M := by
    unfold c
    rw [← Finset.prod_filter, Finset.prod_const]
    apply pow_le_pow_right₀ hK
    have hsub : {p ∈ n.primeFactors | p < M} ⊆ Finset.range M :=
      fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
    simpa using Finset.card_le_card hsub
  have hfac (p : ℕ) (hp : p ∈ n.primeFactors) (e : ℕ) :
      (e : ℝ) + 1 ≤ c p * ((p:ℝ)^e) ^ δ := by
    have hp0 : (0:ℝ) ≤ p := by positivity
    rw [← Real.rpow_natCast_mul hp0, mul_comm (e : ℝ), Real.rpow_mul_natCast hp0]
    unfold c
    split_ifs with hs
    · exact hsmall p e (Nat.prime_of_mem_primeFactors hp).two_le
    rw [one_mul]
    have hp' : (2:ℝ)^δ⁻¹ ≤ p := hM.trans (Nat.cast_le.mpr (le_of_not_gt hs))
    have hlarge : (2:ℝ) ≤ (p:ℝ) ^ δ := by
      simpa only [Real.rpow_inv_rpow (by norm_num : (0:ℝ) ≤ 2) hδ.ne'] using
        Real.rpow_le_rpow (by positivity) hp' hδ.le
    have hlin : (e:ℝ) + 1 ≤ (2:ℝ)^e := by exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := e)))
    exact hlin.trans (pow_le_pow_left₀ (by norm_num) hlarge e)
  have hf : (∏ p ∈ n.primeFactors, (p:ℝ) ^ n.factorization p) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  rw [Nat.card_divisors hn.ne', Nat.cast_prod]
  simp only [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, c p * ((p:ℝ) ^ n.factorization p) ^ δ :=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => hfac p hp _)
    _ = (∏ p ∈ n.primeFactors, c p) * (n:ℝ) ^ δ := by
      rw [Finset.prod_mul_distrib, Real.finsetProd_rpow _ _ (fun _ _ => by positivity), hf]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

end OMA.Checkpoint

#print axioms OMA.Checkpoint.divisor_bound
