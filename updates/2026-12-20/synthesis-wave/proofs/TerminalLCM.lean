import FormalConjectures.ErdosProblems.«282»

/-! # Shared lemmas for finite reciprocal-square sums

Extracted from refs/main-sq/repo-latest/lean/TerminalLCM.lean in the supplied
workspace, retaining the original declaration names and proofs through
`build_exp`. Used to deduce the all-cut debt law in InertDebt.lean.
-/
namespace OMA.TerminalLCM

variable {ι : Type*} {s : Finset ι} {n : ι → ℕ} {a q L p : ℕ}

/-- The left side is an integer because the denominators are squares. -/
theorem clear (hq : q ≠ 0) (hL : L ≠ 0) (hdiv : ∀ i ∈ s, n i ∣ L)
    (heq : (a:ℚ)/q = ∑ i ∈ s, 1/(n i:ℚ)^2) :
    q * (∑ i ∈ s, (L / n i)^2) = a * L^2 := by
  have hscale : (∑ i ∈ s, ((L / n i : ℕ):ℚ)^2) = (L:ℚ)^2 * ((a:ℚ)/q) := by
    rw [heq, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hd := hdiv i hi
    have hni : n i ≠ 0 := by intro h; rw [h,zero_dvd_iff] at hd; contradiction
    rw [Nat.cast_div hd (by positivity : (n i:ℚ) ≠ 0)]
    ring
  have hcast : (q:ℚ) * (∑ i ∈ s, ((L / n i : ℕ):ℚ)^2) = a * (L:ℚ)^2 := by
    rw [hscale]
    field_simp
  exact_mod_cast hcast

/-- The full reduced denominator divides the square of any common multiple. -/
theorem denominator_dvd (hq : q ≠ 0) (hL : L ≠ 0) (hc : Nat.Coprime a q)
    (hdiv : ∀ i ∈ s, n i ∣ L) (heq : (a:ℚ)/q = ∑ i ∈ s, 1/(n i:ℚ)^2) :
    q ∣ L^2 := by
  apply hc.symm.dvd_of_dvd_mul_left
  rw [← clear hq hL hdiv heq]
  exact dvd_mul_right _ _

/-- Maximal root exponents are exactly the unit weights after clearing. -/
def maxima (s : Finset ι) (n : ι → ℕ) (L p : ℕ) :=
  s.filter fun i => ¬ p ∣ L / n i

theorem maxima_nonempty (hp : p.Prime) (hL : L ≠ 0) (hmin : s.lcm n = L)
    (hd : p ∣ L) : (maxima s n L p).Nonempty := by
  by_contra hempty
  have hvan (i) (hi : i ∈ s) : p ∣ L / n i := by
    by_contra h
    exact hempty ⟨i, Finset.mem_filter.mpr ⟨hi,h⟩⟩
  have hd' : L ∣ L / p := by
    conv_lhs => rw [← hmin]
    apply Finset.lcm_dvd
    intro i hi
    have hni : n i ∣ L := hmin ▸ Finset.dvd_lcm hi
    exact (Nat.dvd_div_iff_mul_dvd hd).mpr
      ((mul_comm (n i) p) ▸ (Nat.dvd_div_iff_mul_dvd hni).mp (hvan i hi))
  exact (Nat.div_lt_self (Nat.pos_of_ne_zero hL) hp.one_lt).not_ge
    (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL) hd) hp.pos) hd')

theorem maxima_sum (hd : p ∣ ∑ i ∈ s, (L / n i)^2) :
    ∑ i ∈ maxima s n L p, (↑(L / n i : ℕ) : ZMod p)^2 = 0 := by
  have h : (∑ i ∈ s, (↑(L / n i : ℕ) : ZMod p)^2) = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  unfold maxima
  rw [Finset.sum_filter]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h' : p ∣ L / n i
  · simp [h', (ZMod.natCast_eq_zero_iff _ _).mpr h']
  · simp [h']

theorem binary {x y : ZMod p} (hp : p.Prime) (h3 : p % 4 = 3) (h : x^2 + y^2 = 0) :
    x = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  classical
  by_cases hy : y = 0
  · simpa [hy] using h
  exfalso
  apply (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mp _ h3
  refine ⟨x/y, ?_⟩
  rw [← pow_two,div_pow,eq_div_iff (pow_ne_zero _ hy)]
  linear_combination -h

theorem maxima_many (hp : p.Prime) (hL : L ≠ 0) (hmin : s.lcm n = L)
    (hd : p ∣ L) (hzero : p ∣ ∑ i ∈ s, (L / n i)^2) :
    2 ≤ (maxima s n L p).card ∧
      (p % 4 = 3 → 3 ≤ (maxima s n L p).card) := by
  let : Fact p.Prime := ⟨hp⟩
  classical
  have hcard := Finset.card_pos.mpr (maxima_nonempty hp hL hmin hd)
  have h := maxima_sum hzero
  have hu (i) (hi : i ∈ maxima s n L p) : (↑(L / n i : ℕ) : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Finset.mem_filter.mp hi).2
  have h2 : 2 ≤ (maxima s n L p).card := by
    by_contra h'
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp
      (show (maxima s n L p).card = 1 by omega)
    apply (pow_ne_zero 2 (hu i (by rw [hi]; simp)))
    simpa only [hi, Finset.sum_singleton] using h
  refine ⟨h2,fun h3 => ?_⟩
  by_contra h'
  obtain ⟨i,j,hij,hij'⟩ := Finset.card_eq_two.mp
    (show (maxima s n L p).card = 2 by omega)
  apply hu i (by rw [hij']; simp)
  apply binary (y := ↑(L / n j : ℕ)) hp h3
  simpa [hij',hij] using h

/-- The exponent charge for the full collection of maximizing roots. -/
theorem charge (p : ℕ) (hL : L ≠ 0) (hmin : s.lcm n = L) :
    (maxima s n L p).card * L.factorization p ≤ (s.prod n).factorization p := by
  have hne : ∀ i ∈ s, n i ≠ 0 := Finset.lcm_ne_zero_iff.mp (hmin ▸ hL)
  rw [Nat.factorization_prod_apply hne]
  calc
    _ = ∑ _i ∈ maxima s n L p, L.factorization p := by simp
    _ = ∑ i ∈ maxima s n L p, (n i).factorization p := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hi, hu⟩ := Finset.mem_filter.mp hi
      have hni : n i ∣ L := hmin ▸ Finset.dvd_lcm hi
      have h0 : L / n i ≠ 0 := by intro h; rw [h] at hu; simp at hu
      calc
        _ = (n i * (L/n i)).factorization p := by rw [Nat.mul_div_cancel' hni]
        _ = _ := by simp [Nat.factorization_mul (hne _ hi) h0,
          Nat.factorization_eq_zero_of_not_dvd hu]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)

/-- At a partially canceled denominator prime, the weight sum vanishes mod p. -/
theorem cancelled {S : ℕ} (_hp : p.Prime) (hq : q ≠ 0) (hL : L ≠ 0)
    (heq : q * S = a * L^2)
    (hcancel : q.factorization p < 2 * L.factorization p) : p ∣ S := by
  by_contra h
  have hn : S ≠ 0 := by intro hz; rw [hz] at h; simp at h
  have hdiv : L^2 ∣ q*S := by rw [heq]; exact dvd_mul_left _ _
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hL) (mul_ne_zero hq hn)).mpr hdiv p
  simp [Nat.factorization_mul hq hn, Nat.factorization_eq_zero_of_not_dvd h] at hle
  omega

/-- Multiplying prescribed powers of all primes in the support. -/
def build (M : ℕ) (f : ℕ → ℕ) : ℕ := ∏ r ∈ M.primeFactors, r ^ f r

theorem build_ne (M : ℕ) (f : ℕ → ℕ) : build M f ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro r hr
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero

theorem build_exp {M : ℕ} {f : ℕ → ℕ} (hp : p.Prime)
    (hz : M.factorization p = 0 → f p = 0) : (build M f).factorization p = f p := by
  unfold build
  rw [Nat.factorization_prod_apply (fun r hr =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero)]
  rw [Finset.sum_eq_single p, Nat.factorization_pow_self hp]
  · intro r hr hne
    have hnp : ¬ p ∣ r := fun hd =>
      hne ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hr)).mp hd).symm
    simp [Nat.factorization_eq_zero_of_not_dvd hnp]
  · intro h
    have h0 : M.factorization p = 0 := by
      by_contra h'
      apply h
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr h'
    simp [hz h0]

end OMA.TerminalLCM
