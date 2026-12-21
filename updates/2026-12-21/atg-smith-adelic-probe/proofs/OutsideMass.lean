import RankSupport
import Normalization

/-!
# From the integer matrix to the outside log product W(S)

This bound keeps the multiplicities of all root primes. The residual term
specifies exactly which multiplicities a proposed conversion factor misses.
-/

open Finset Real Adelic
noncomputable section
namespace SquareProbe

variable {r q : ℕ} (f : Fin r → Block q) (S : Finset ℕ)

/-- Include a prime once if it occurs on any root of any orbit and lies outside S. -/
def outside := (univ.biUnion fun i => (f i).word.biUnion Nat.primeFactors) \ S

/-- The log product W(S) of one word, expanded over the joint prime set. -/
def mass (i : Fin r) : ℝ :=
  ∑ p ∈ outside f S, ∑ n ∈ (f i).word, cost n p

theorem mass_nonneg (i : Fin r) : 0 ≤ mass f S i :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => cost_nonneg _ _

/-- Agreement with the single-word definition, independent of the other orbits. -/
theorem mass_eq (i : Fin r) :
    mass f S i = ∑ n ∈ (f i).word, log ((∏ p ∈ n.primeFactors \ S,
        p ^ n.factorization p : ℕ) : ℝ) := by
  rw [mass, sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have hsub : n.primeFactors \ S ⊆ outside f S := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _,
      mem_biUnion.mpr ⟨n, hn, h₁⟩⟩, h₂⟩
  rw [Nat.cast_prod, Real.log_prod]
  · refine Eq.trans (sum_subset (f := cost n) hsub ?_).symm ?_
    · intro p hp h
      have hx : p ∉ n.primeFactors := fun h₀ => h (mem_sdiff.mpr ⟨h₀, (mem_sdiff.mp hp).2⟩)
      rw [← Nat.support_factorization] at hx
      simp [cost, Finsupp.notMem_support_iff.mp hx]
    · simp [cost, Real.log_pow]
  · intro p hp
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors
      (mem_sdiff.mp hp).1).ne_zero)

/-- Number of occurrences with multiplicity. -/
def occurrences (p : ℕ) := ∑ i, ∑ n ∈ (f i).word, n.factorization p

/-- Equivalent to the sum of u(u+1) over positive valuation layers, where
u is the number of whole words reaching the layer. -/
def demand (p : ℕ) :=
  (∑ i, 2 * (f i).L.factorization p) +
    ∑ i, ∑ j ∈ Ioi i, 2 * min ((f i).L.factorization p) ((f j).L.factorization p)

theorem demand_le (hw : ∀ i, (f i).roots = (f i).word) {p : ℕ} (hp : ¬ p ∣ q) :
    demand f p ≤ (bill f).factorization p := by
  rw [bill_depth, demand]
  simp_rw [fun i => whole_depth (hw i) hp]
  apply Nat.add_le_add_left
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  omega

theorem mass_sum :
    ∑ i, mass f S i = ∑ p ∈ outside f S, (occurrences f p : ℝ) * log p := by
  unfold mass
  rw [sum_comm]
  simp only [occurrences, cost, Nat.cast_sum, Finset.sum_mul]

/-- Height left after removing the exact determinant valuations at S. -/
def remaining : ℝ :=
  log (arch f : ℝ) - ∑ p ∈ S, cost (probe f).det.natAbs p

/-- Residual multiplicities for any fixed conversion factor. -/
def excess (depth : ℕ → ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ outside f S, max ((occurrences f p : ℝ) - t * depth p) 0 * log p

theorem depth_budget (h : distinctSlopes f) (depth : ℕ → ℕ)
    (hd : ∀ p ∈ outside f S, depth p ≤ (bill f).factorization p) :
    ∑ p ∈ outside f S, (depth p : ℝ) * log p ≤ remaining f S := by
  let D := (probe f).det.natAbs
  have hD : D ≠ 0 := Int.natAbs_ne_zero.mpr (probe_ne f h)
  have he := (Nat.factorization_le_iff_dvd (bill_pos f).ne' hD).mpr (bill_dvd_abs f)
  have hdis : Disjoint (outside f S) S := disjoint_sdiff.symm
  rw [remaining, arch_eq, Rat.cast_natCast, le_sub_iff_add_le]
  have ht := partial_cost_le D (outside f S ∪ S)
  rw [sum_union hdis] at ht
  apply le_trans _ ht
  apply add_le_add_left
  refine sum_le_sum fun p hmem => ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((hd p hmem).trans (he p)))
    (log_nat_nonneg p)

/-- Simultaneous additive price for the actual W(S), without assuming any
uniform multiplicity, support, or upper height bound. -/
theorem weighted_mass (h : distinctSlopes f) {t : ℝ} (ht : 0 ≤ t)
    (depth : ℕ → ℕ) (hd : ∀ p ∈ outside f S, depth p ≤ (bill f).factorization p) :
    ∑ i, mass f S i ≤ t * remaining f S + excess f S depth t := by
  rw [mass_sum]
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left
    (depth_budget f S h depth hd) ht) (excess f S depth t))
  rw [excess, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (log_nat_nonneg p)
  exact sub_le_iff_le_add'.mp (le_max_left _ _)

/-- Use the complete mixed charge of the probe. -/
theorem outside_mass (h : distinctSlopes f) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, mass f S i ≤ t * remaining f S + excess f S (bill f).factorization t :=
  weighted_mass f S h ht _ fun _ _ => le_rfl

/-- The simpler whole-word version needs only the root maxima at each prime. -/
theorem layer_mass (hw : ∀ i, (f i).roots = (f i).word)
    (hq : q.primeFactors ⊆ S) (hp : 0 < q) (h : distinctSlopes f) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, mass f S i ≤ t * remaining f S + excess f S (demand f) t := by
  apply weighted_mass f S h ht
  intro p hmem
  obtain ⟨hu, hs⟩ := mem_sdiff.mp hmem
  obtain ⟨_, _, hi⟩ := mem_biUnion.mp hu
  obtain ⟨_, _, hn⟩ := mem_biUnion.mp hi
  have hpr := Nat.prime_of_mem_primeFactors hn
  have hq' : ¬ p ∣ q := fun hd => hs (hq (Nat.mem_primeFactors.mpr ⟨hpr, hd, hp.ne'⟩))
  exact demand_le f hw hq'

/-- Interface to the paper count for small W(S). Only the real-valued
threshold implication is used here, with explicit constants. -/
theorem threshold (hp : 1 < q) (h : distinctSlopes f)
    {t c d : ℝ} (ht : 0 ≤ t) (hc : 0 < c) (hd : d < c) (hc' : 833 * c < 2500)
    (hsmall : t * remaining f S + excess f S (bill f).factorization t ≤ r * (d * log q)) :
    833 * c / 2500 < 1 ∧ 0 < 1 - d / c ∧
    (1 - d / c) * r ≤ ((univ.filter fun i => mass f S i ≤ c * log q).card : ℝ) := by
  refine ⟨by linarith, budget_fraction (mass f S) _ c d hc
    (Real.log_pos (by exact_mod_cast hp : (1 : ℝ) < q)) hd (mass_nonneg f S) ?_⟩
  exact (outside_mass f S h ht).trans hsmall

end SquareProbe
