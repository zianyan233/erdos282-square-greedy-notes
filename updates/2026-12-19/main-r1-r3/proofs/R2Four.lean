import FormalConjectures.ErdosProblems.«282»

/-!
# Four roots after the controlled prefix

Numerical part of the two disclosure orders. The finite index zero here
represents the last prefix prime, of weight at most 2a/3. The passage to
greedy words and the uniform gap by compactness are given on paper.
-/

namespace OMA.FourRoots

theorem cube_lift {r x y : ℕ} (h : x ≡ y [MOD r^2]) :
    r*x ≡ r*y [MOD r^3] := by
  rw [show r^3 = r*r^2 by ring]
  exact h.mul_left' r

theorem selected_prime {r A D x y : ℕ} (hu : (r^2).Coprime D)
    (hx : r^2 ∣ A + D*x^2) (hy : r^2 ∣ A + D*y^2) :
    x^2 ≡ y^2 [MOD r^2] := by
  exact Nat.ModEq.cancel_left_of_coprime hu.gcd_eq_one
    (Nat.ModEq.add_left_cancel' A (hx.modEq_zero_nat.trans hy.zero_modEq_nat))

noncomputable def cap (a : ℝ) (i : ℕ) := (2*a/3)*(2/3)^i

theorem geom (a : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (k+1), cap a i = 2*a - 2*cap a k := by
  induction k with
  | zero => simp [cap]; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [cap, pow_succ]
    ring

/-- If a subset misses an open interval, the leftover terms cannot
extend far into a geometric sequence. -/
theorem subset_gap (s : Finset ℕ) (f : ℕ → ℝ) {a L U : ℝ}
    (ha : 0 ≤ a) (hc : ∀ i ∈ s, f i ≤ cap a i)
    (hf : ∀ i ∈ s, 0 < f i) (hu : 0 < U) (hl : L < ∑ i ∈ s, f i)
    (hmiss : ∀ t ⊆ s, L < ∑ i ∈ t, f i → U ≤ ∑ i ∈ t, f i) :
    ∑ i ∈ s, f i ≤ 2*a - 2*U + 3*L := by
  have h0 : 0 ≤ L := by
    by_contra! h
    have h' := hmiss ∅ (Finset.empty_subset _) (by simpa using h)
    simp only [Finset.sum_empty] at h'
    linarith
  let F : Finset (Finset ℕ) := s.powerset.filter fun t => ∑ i ∈ t, f i ≤ L
  have hn : F.Nonempty := ⟨∅, by simp [F,h0]⟩
  obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image F (fun t => ∑ i ∈ t, f i) hn
  obtain ⟨hts, htl⟩ := Finset.mem_filter.mp ht
  have hs := Finset.mem_powerset.mp hts
  have hh : (s \ t).Nonempty := by
    by_contra h
    have hst : s ⊆ t := by
      intro i hi
      by_contra hi'
      exact h ⟨i,Finset.mem_sdiff.mpr ⟨hi,hi'⟩⟩
    have e := Finset.Subset.antisymm hst hs
    rw [e] at hl
    exact (not_lt_of_ge htl) hl
  let k := (s \ t).max' hh
  obtain ⟨hk,hkt⟩ := Finset.mem_sdiff.mp (Finset.max'_mem (s \ t) hh)
  have hi : insert k t ⊆ s := Finset.insert_subset hk hs
  have hp := hf k hk
  have hcap : U ≤ (∑ i ∈ t, f i) + cap a k := by
    have hlt : L < ∑ i ∈ insert k t, f i := by
      by_contra! h
      have h' := hmax (insert k t)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hi,h⟩)
      rw [Finset.sum_insert hkt] at h'
      linarith
    have hm := hmiss _ hi hlt
    rw [Finset.sum_insert hkt] at hm
    linarith [hc k hk]
  have hsub : s \ t ⊆ Finset.range (k+1) := by
    intro i hi'
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' _ i hi'))
  have hsum : ∑ i ∈ s \ t, f i ≤ 2*a - 2*cap a k := by
    rw [← geom]
    exact (Finset.sum_le_sum (fun i hi' => hc i (Finset.mem_sdiff.mp hi').1)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by unfold cap; positivity))
  linarith [Finset.sum_sdiff hs (f := f)]

theorem two_orders (s : Finset ℕ) (f : ℕ → ℝ) {a b w y : ℝ}
    (ha : 0 ≤ a) (hb : 2*b < 1+a) (hw : 0 ≤ w) (hw' : w ≤ b)
    (hc : ∀ i ∈ s, f i ≤ cap a i) (hf : ∀ i ∈ s, 0 < f i)
    (hy : ∑ i ∈ s, f i = y) (hab : a+b < 2) (hcut : 10*a+6*b < 13) :
    (∃ t ⊆ s, let ρ := ∑ i ∈ t, f i
              a+b-w+ρ+max 0 (1+y-2*(a-w)-3*ρ) < 2) ∨
      max (a+b-w) (5*a-b-y+w) < 2 := by
  let L := (b+y+w-a-1)/2
  let U := 2-a-b+w
  have hl : L < ∑ i ∈ s, f i := by
    have hy0 := Finset.sum_nonneg (s := s) (fun i hi => (hf i hi).le)
    unfold L
    linarith
  have hu : 0 < U := by unfold U; linarith
  by_cases h : ∃ t ⊆ s, L < ∑ i ∈ t, f i ∧ ∑ i ∈ t, f i < U
  · obtain ⟨t,ht,h1,h2⟩ := h
    refine Or.inl ⟨t,ht,?_⟩
    dsimp
    unfold L at h1
    unfold U at h2
    rcases max_choice (0:ℝ) (1+y-2*(a-w)-3*(∑ i ∈ t, f i)) with e|e <;> rw [e] <;> linarith
  · push Not at h
    have hg := subset_gap s f ha hc hf hu hl h
    unfold L U at hg
    exact Or.inr (max_lt (by linarith) (by linarith))

theorem phase_range {x : ℝ} (hx : 4 ≤ x) (hx' : x < 1539/376) :
    ∃ a : ℝ, 16*x/81 < a ∧ a < 5/6 ∧ 2*(4*x/9-1) < 1+a ∧
      a+(4*x/9-1) < 2 ∧ 10*a+6*(4*x/9-1) < 13 := by
  refine ⟨(16*x/81 + (13-6*(4*x/9-1))/10)/2, ?_⟩
  constructor
  · linarith
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

end OMA.FourRoots

#print axioms OMA.FourRoots.cube_lift
#print axioms OMA.FourRoots.selected_prime
#print axioms OMA.FourRoots.geom
#print axioms OMA.FourRoots.subset_gap
#print axioms OMA.FourRoots.two_orders
#print axioms OMA.FourRoots.phase_range
