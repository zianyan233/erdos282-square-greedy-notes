import FormalConjectures.ErdosProblems.«282»

/-!
# Limiting inequalities in the growing-window estimate

The three encodings in GROWING_WINDOW.md, if none saves a fixed positive
power, imply the hypotheses below. This file proves the resulting numerical
classification. It does not formalize the counting passage to these limits.
-/

namespace OMA.Checkpoint

private theorem pair_bound {a : ℕ → ℝ} {A : ℝ} (h : HasSum a A)
    (ha : ∀ i, 0 ≤ a i) {i : ℕ} (hi : i ≠ 0) : a 0 + a i ≤ A := by
  have hle := sum_le_hasSum ({0,i} : Finset ℕ) (fun j _ => ha j) h
  simpa [hi.symm] using hle

private theorem supported_zero {a : ℕ → ℝ} {A : ℝ} (h : HasSum a A)
    (ha : ∀ i, i ≠ 0 → a i = 0) : A = a 0 := by
  apply h.unique
  exact hasSum_single 0 ha

/-- All weight on the shared factors must be at the last preceding root.
The strict inequality pays for the multiplier in the quadratic norm
argument. The parameter f is the weight supported on primes of the input
denominator in the last root. -/
theorem star_profile
    (z p r d : ℕ → ℝ) (Z D M y f : ℝ)
    (hz : HasSum z Z) (hd : HasSum d D)
    (hz0 : ∀ i, 0 ≤ z i) (hd0 : ∀ i, 0 ≤ d i)
    (hcap0 : z 0 + r 0 = 1/3) (hcap1 : z 1 + r 1 = 2/9)
    (hM : M = 1/2-Z) (hf : 0 ≤ f) (hy : y+f ≤ M) (hD : 2*M-2*f ≤ D)
    (hp : ∀ i, d i/2 ≤ p i) (hpz : ∀ i, p i ≤ z i)
    (h1 : ∀ i, r i ≤ y)
    (h2 : ∀ i, 0 < z i → D - d i ≤ y)
    (h3 : ∀ i j, i ≠ j → p i + min (r j) (d j) ≤ y) (hr : ∀ i, 0 ≤ r i) :
    Z = z 0 ∧ D = d 0 ∧ y+f = M ∧ p 0 = y ∧ d 0 = 2*y ∧ 2*f < y := by
  have hdz : D ≤ 2*Z := by
    apply hasSum_le _ hd (hz.mul_left 2)
    intro i
    linarith [hp i,hpz i]
  have hu : y ≤ 1/4 := by linarith
  have hpos : 0 < z 0 := by linarith [h1 0]
  have hn : ∀ i, i ≠ 0 → z i = 0 := by
    intro i hi
    by_contra hne
    have hi' : 0 < z i := lt_of_le_of_ne (hz0 i) (Ne.symm hne)
    have h0 := h2 0 hpos
    have h' := h2 i hi'
    have hpair := pair_bound hd hd0 hi
    have hpair' := pair_bound hz hz0 hi
    have hm : y+f = M := by linarith
    have hd₀ : d 0 = y := by linarith
    have hdᵢ : d i = y := by linarith
    have hmpos : 0 < y := by
      linarith [pair_bound hz hz0 (show 1 ≠ (0:ℕ) by decide), h1 0,h1 1]
    have hr0 : r 0 ≤ y/2 := by
      have hle := h3 i 0 hi
      rcases min_choice (r 0) (d 0) with h | h <;> rw [h] at hle <;> linarith [hp i]
    have hri : r i ≤ y/2 := by
      have hle := h3 0 i hi.symm
      rcases min_choice (r i) (d i) with h | h <;> rw [h] at hle <;> linarith [hp 0]
    by_cases hi1 : i = 1
    · subst i
      linarith
    have h1zero : z 1 = 0 := by
      by_contra hn1
      have hd1 := h2 1 (lt_of_le_of_ne (hz0 1) (Ne.symm hn1))
      have ht := sum_le_hasSum ({0,1,i} : Finset ℕ) (fun j _ => hd0 j) hd
      simp [hi.symm, Ne.symm hi1] at ht
      linarith
    linarith [hp i,hpz i,h1 1]
  have hz' := supported_zero hz hn
  have hd' := supported_zero hd (fun i hi => by linarith [hp i,hpz i,hn i hi,hd0 i])
  have hle : p 0 ≤ y := by
    linarith [h3 0 1 (by decide), le_min (hr 1) (hd0 1)]
  have h0 := hp 0
  have hz1 := hn 1 (by decide)
  refine ⟨hz',hd',by linarith,by linarith,by linarith,?_⟩
  linarith [h1 1]

end OMA.Checkpoint

#print axioms OMA.Checkpoint.star_profile
