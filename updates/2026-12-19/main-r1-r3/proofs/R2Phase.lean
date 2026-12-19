import FormalConjectures.ErdosProblems.«282»

/-!
# A discrete barrier for the count of greedy prefixes

The cutoff A in the recurrence is exclusive. A prefix ending at m has
either an initial skip there, or a previous ordinary root smaller than A.
The arithmetic estimates for A and the count of initial skips are in the note.
-/

namespace OMA.RootPhase

noncomputable def f (t : ℝ) := t^2 / (Real.log t + 4)
noncomputable def B (t : ℝ) := t^3 / (3*(Real.log t + 3))

theorem barrier_step {t : ℝ} (ht : 1 ≤ t) : f t ≤ B (t+1) - B t := by
  have hp : 0 < t := by linarith
  have hl := Real.log_nonneg ht
  have hl' : Real.log (t+1) ≤ Real.log t + 1/t := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (t+1)/t)
    rw [Real.log_div (by positivity) hp.ne', add_div, div_self hp.ne'] at h
    linarith
  unfold B f
  have hpos := Real.log_nonneg (show 1 ≤ t+1 by linarith)
  calc
    _ ≤ (t+1)^3/(3*(Real.log t + 1/t + 3)) - t^3/(3*(Real.log t + 3)) := by
      field_simp
      rw [← sub_nonneg]
      ring_nf
      positivity
    _ ≤ _ := by
      gcongr

theorem barrier_sum (M : ℕ) : ∑ k ∈ Finset.range M, f k ≤ B M := by
  induction M with
  | zero => simp [B]
  | succ M ih =>
    rw [Finset.sum_range_succ]
    by_cases h : M = 0
    · subst M; norm_num [f,B]
    have hM : 1 ≤ (M:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    rw [Nat.cast_succ]
    linarith [barrier_step hM]

/-- The small slack covers the possible initial skips. -/
theorem barrier_gap {m A : ℝ} (hm : 1 ≤ m) (ha : 1 ≤ A)
    (hl : 2*Real.log m ≤ 3*Real.log A)
    (hc : A^3 ≤ 2*m^2 + m^2/(2*(Real.log m+4)))
    (hg : 6*(Real.log m+4)^2 ≤ m) :
    m + B A ≤ f m := by
  have mp : 0 < m := by linarith
  have hml := Real.log_nonneg hm
  have hal := Real.log_nonneg ha
  unfold B f
  let l := Real.log m + 4
  have hl4 : 4 ≤ l := by unfold l; linarith
  have hl0 : 0 < l := by linarith
  calc
    m + A^3/(3*(Real.log A+3)) ≤ m + A^3/(2*l+1) := by
      gcongr
      · unfold l; linarith
    _ ≤ m + (2*m^2+m^2/(2*l))/(2*l+1) := by gcongr
    _ ≤ m^2/l := by
      have h1 : 2*l*(2*l+1) ≤ m := by
        change 6*l^2 ≤ m at hg
        nlinarith
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left h1 mp.le]

/-- Finite induction for any greedy prefix count satisfying the stated
transition and the three eventual bounds on the predecessor cutoff. -/
theorem prefix_majorant (W : ℕ → ℝ) (A : ℕ → ℕ) (M : ℕ) (C : ℝ)
    (hc : 0 ≤ C)
    (hbase : ∀ m < M, W m ≤ C * f m)
    (hstep : ∀ m ≥ M, W m ≤ C*m + ∑ k ∈ Finset.range (A m), W k)
    (hsize : ∀ m ≥ M, 1 ≤ A m ∧ A m ≤ m)
    (hlog : ∀ m ≥ M, 2*Real.log m ≤ 3*Real.log (A m))
    (hcut : ∀ m ≥ M, (A m:ℝ)^3 ≤ 2*(m:ℝ)^2 + (m:ℝ)^2/(2*(Real.log m+4)))
    (hlarge : ∀ m ≥ M, 6*(Real.log m+4)^2 ≤ m) :
    ∀ m, W m ≤ C * f m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases ht : m < M
    · exact hbase m ht
    have h := le_of_not_gt ht
    obtain ⟨ha,ham⟩ := hsize m h
    have gap := barrier_gap (m := (m:ℝ)) (A := (A m:ℝ))
      (by exact_mod_cast ha.trans ham) (by exact_mod_cast ha)
      (hlog m h) (hcut m h) (hlarge m h)
    calc
      _ ≤ C*m + ∑ k ∈ Finset.range (A m), W k := hstep m h
      _ ≤ C*m + ∑ k ∈ Finset.range (A m), C * f k := by
        gcongr with k hk
        exact ih k (lt_of_lt_of_le (Finset.mem_range.mp hk) ham)
      _ ≤ C * f m := by
        rw [← Finset.mul_sum, ← mul_add]
        exact mul_le_mul_of_nonneg_left ((add_le_add_right (barrier_sum (A m)) _).trans gap) hc

end OMA.RootPhase

#print axioms OMA.RootPhase.barrier_step
#print axioms OMA.RootPhase.barrier_sum
#print axioms OMA.RootPhase.barrier_gap
#print axioms OMA.RootPhase.prefix_majorant
