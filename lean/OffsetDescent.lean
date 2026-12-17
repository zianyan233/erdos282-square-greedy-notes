import FormalConjectures.ErdosProblems.«282»

/-!
# Consequences of halving the approximation degree

Number the offsets backwards from the last root. Interpret D m as algebraic
dependence at offset m and P m d as an approximation of degree d.
All inputs from arithmetic geometry are explicit hypotheses below.
-/

namespace OMA.OffsetDescent

structure Data (D : ℕ → Prop) (P : ℕ → ℕ → Prop) : Prop where
  base : D 0
  pos : ∀ m d, P m d → 0 < d
  start : ∀ m, D m → ∃ d, P m d
  step : ∀ m d, P m d → ¬ D (m + 1) → ∃ e, P (m + 1) e ∧ 2 * e ≤ d

variable {D : ℕ → Prop} {P : ℕ → ℕ → Prop} {m d : ℕ}

theorem transport (H : Data D P) (h : P m d) (a : ℕ)
    (hfree : ∀ i, m < i → i ≤ m + a → ¬ D i) :
    ∃ e, P (m + a) e ∧ 2 ^ a * e ≤ d := by
  induction a with
  | zero => exact ⟨d, h, by simp⟩
  | succ a ih =>
    obtain ⟨e, he, hb⟩ := ih (fun i hi hi' => hfree i hi (by omega))
    obtain ⟨f, hf, hfe⟩ := H.step _ _ he (hfree _ (by omega) (by omega))
    refine ⟨f, hf, ?_⟩
    rw [pow_succ, mul_assoc]
    exact (Nat.mul_le_mul_left _ hfe).trans hb

theorem gap (H : Data D P) (h : P m d) (a : ℕ)
    (hfree : ∀ i, m < i → i ≤ m + a → ¬ D i) : 2 ^ a ≤ d := by
  obtain ⟨e, he, hb⟩ := transport H h a hfree
  have hpos : 1 ≤ e := H.pos _ _ he
  simpa using (Nat.mul_le_mul_left (2 ^ a) hpos).trans hb

theorem later (H : Data D P) (hm : D m) : ∃ t, m < t ∧ D t := by
  obtain ⟨d, hd⟩ := H.start m hm
  by_contra! hn
  have hh := gap H hd d (fun i hi _ => hn i hi)
  have hlt : ∀ n : ℕ, n < 2 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  exact (hlt d).not_ge hh

theorem block [DecidablePred D] (H : Data D P) (s : ℕ) :
    ∃ t, D t ∧ s + 1 ≤ ((Finset.range (t + 1)).filter D).card := by
  induction s with
  | zero => exact ⟨0, H.base, Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨by simp, H.base⟩⟩⟩
  | succ s ih =>
    obtain ⟨m, hm, hcount⟩ := ih
    obtain ⟨t, hmt, ht⟩ := later H hm
    have hincl : (Finset.range (m + 1)).filter D ⊆ (Finset.range t).filter D :=
      Finset.filter_subset_filter D (Finset.range_mono hmt)
    have hh := Finset.card_le_card hincl
    refine ⟨t, ht, ?_⟩
    rw [Finset.range_add_one, Finset.filter_insert, if_pos ht,
      Finset.card_insert_of_notMem (by simp)]
    omega

theorem infinitely_many (H : Data D P) : Set.Infinite {i | D i} := by
  classical
  intro hf
  obtain ⟨m, _, hm⟩ := block H hf.toFinset.card
  have hs : (Finset.range (m + 1)).filter D ⊆ hf.toFinset := by
    intro i hi
    exact hf.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
  have := Finset.card_le_card hs
  omega

theorem rank_budget [DecidablePred D] (r : ℕ → ℕ)
    (hg : ∀ j, r (j + 1) ≤ r j + 1) (hD : ∀ j, D j → r (j + 1) ≤ r j) (l : ℕ) :
    r l + ((Finset.range l).filter D).card ≤ r 0 + l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
      have := hD l h
      omega
    · have := hg l
      omega

theorem rank_deficit (H : Data D P) (r : ℕ → ℕ)
    (hg : ∀ j, r (j + 1) ≤ r j + 1) (hD : ∀ j, D j → r (j + 1) ≤ r j) (s : ℕ) :
    ∃ t, D t ∧ r (t + 1) + (s + 1) ≤ r 0 + (t + 1) := by
  classical
  obtain ⟨m, hm, hcount⟩ := block H s
  have := rank_budget r hg hD (m + 1)
  exact ⟨m, hm, by omega⟩

end OMA.OffsetDescent
