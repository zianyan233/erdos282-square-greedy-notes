import FormalConjectures.ErdosProblems.«282»

/-!
Finite numerical and selection lemmas for R2_SPLIT.md.
The greedy reduction, integer counting, and analytic transfer are paper arguments.
-/

namespace OMA.Split

theorem phase_range {x : ℝ} (hx : 4 ≤ x) (hx' : x < 729/173) :
    4*x/9 - 1 < 7/8 ∧
    ∃ a : ℝ, 0 < a ∧ 16*x/81 < a ∧ a < 5/6 ∧ 23*a + 9*(4*x/9-1) < 27 := by
  have h : 16*x/81 < min (5/6) ((27-9*(4*x/9-1))/23) := by
    apply lt_min <;> linarith
  obtain ⟨a, ha, hb⟩ := exists_between h
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hb
  exact ⟨by linarith, a, by linarith, ha, h₁, by linarith⟩

theorem phase_gaps {a b w : ℝ} (ha : a < 5/6) (hb : b < 7/8)
    (hw : 0 ≤ w) (hab : 23*a + 9*b < 27) :
    0 < 2-a-b+w ∧ 0 < (7-6*a-2*b)/2 ∧
    2*a/3 < (2-a-b+w)+(7-6*a-2*b) ∧ 4*a/9 < 3*((7-6*a-2*b)/2) := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Accumulating primes of weight at most s reaches any target A up to overshoot s. -/
theorem choose_partial {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (t : Finset ι)
    {A s : ℝ} (ha : 0 ≤ A) (hs : 0 ≤ s)
    (hf : ∀ i ∈ t, f i ≤ s) (hm : A ≤ ∑ i ∈ t, f i) :
    ∃ u ⊆ t, A ≤ ∑ i ∈ u, f i ∧ (∑ i ∈ u, f i) ≤ A+s := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨∅, by simp, hm, ?_⟩
    rw [Finset.sum_empty]
    linarith
  | @insert i t hi ih =>
    by_cases ht : A ≤ ∑ j ∈ t, f j
    · obtain ⟨u, hu, hu₁, hu₂⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) ht
      exact ⟨u, hu.trans (Finset.subset_insert i t), hu₁, hu₂⟩
    · refine ⟨insert i t, by simp, hm, ?_⟩
      rw [Finset.sum_insert hi]
      have hi' := hf i (Finset.mem_insert_self i t)
      linarith

/-- Cost with full groups, before the F disclosure and asymptotic errors. -/
theorem full_cost {a b w y e K s : ℝ}
    (hl : (b+(y+2*e)+w-a-1)/2+s ≤ K)
    (hu : K ≤ 2-a-b+w-s) (hs : 0 ≤ s) :
    a+b-w+K+max (1+(y+2*e)-2*(a-w)-3*K) 0 ≤ 2-s := by
  rcases le_total (1+(y+2*e)-2*(a-w)-3*K) 0 with h|h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

/-- The last group's size and the partial disclosure leave a margin for M/(H² T). -/
theorem partial_margin {a b w y e K g r s : ℝ}
    (hs : 0 < s) (hs' : 100*s < 5/36)
    (ha₀ : 0 ≤ a) (ha : a < 5/6) (hb : b < 7/8)
    (hg₁ : 2*a/3+100*s < (2-a-b+w)+(7-6*a-2*b))
    (hg₂ : 4*a/9+100*s < 3*((7-6*a-2*b)/2))
    (hbad : 2-s < 5*a-b-(y+2*e)+w) (hmass : 2-a-b+w-s < y)
    (hk : 0 ≤ K) (hk' : K ≤ (b+(y+2*e)+w-a-1)/2+s)
    (hgroup : (K=0 ∧ g ≤ 2*a/3) ∨ g ≤ 4*a/9)
    (hr : 2-a-b+w-K-3*s ≤ r) :
    80*s < 2*(a-w-e)+3*K-2*(g-r)-max (1+y-g-2*r) 0 := by
  have he : 2*e ≤ 1+2*s := by linarith only [hbad,hmass,ha]
  have hg : g ≤ 2*a/3 := by
    rcases hgroup with h|h
    · exact h.2
    · linarith only [ha₀,h]
  rcases le_total (1+y-g-2*r) 0 with h|h
  · rw [max_eq_right h]
    linarith only [hs,hs',he,ha,hb,hg,hk,hr]
  · rw [max_eq_left h]
    rcases hgroup with ⟨hk₀,hg'⟩|hg'
    · linarith only [hs,hg₁,hbad,hk₀,hg',hr]
    · linarith only [hs,hg₂,hbad,hk',hg',hr]

end OMA.Split

#print axioms OMA.Split.phase_range
#print axioms OMA.Split.phase_gaps
#print axioms OMA.Split.choose_partial
#print axioms OMA.Split.full_cost
#print axioms OMA.Split.partial_margin
