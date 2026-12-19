import Uniform

/-!
# Passing a three-choice bound to every later stopping time

The greedy peeling step is unconditional. The last theorem assumes a bound
for the first three choices as an explicit argument. The determinant
estimate in COUNTING.md is on paper.
-/

open Finset

namespace OMA.Checkpoint

/-- A positive input and a stop by choice k+3. -/
def EarlyZero (k L : ℕ) (x : ℚ) : Prop :=
  0 < x ∧ ∃ F : Finset ℕ, F.card ≤ L ∧ ∃ t ≤ k+2, rem F x t = 0

theorem stop_peels : Peels EarlyZero := by
  intro k L b B T a P hB hT h
  obtain ⟨hrep,hx,F,hF,t,ht,hs⟩ := h
  by_cases hsmall : (a:ℚ)/b-P < 1/(T:ℚ)^2
  · exact Or.inr (Or.inl ⟨hx,hsmall⟩)
  have hbig : 1/((a:ℚ)/b-P) ≤ (T:ℚ)^2 := by
    rw [div_le_iff₀ hx,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (le_of_not_gt hsmall)
  obtain ⟨n,hn,hle,hbound,hzero,hstep⟩ := next_root F hx
  rcases hle.eq_or_lt with he | he
  · exact Or.inl ⟨hrep,n^2,by positivity,by rw [Nat.cast_pow,he]⟩
  have hp := sub_pos.mpr he
  right
  right
  refine ⟨n,mem_Icc.mpr ⟨hn,(hbound T hbig).trans (Nat.add_le_add_left hF T)⟩,
    represents_next hB hn hrep hp,?_⟩
  rw [← sub_sub]
  refine ⟨hp,insert (n^2) F,(card_insert_le _ _).trans (Nat.succ_le_succ hF),?_⟩
  cases t with
  | zero =>
    rw [hzero] at hs
    exact (hp.ne' hs).elim
  | succ i =>
    rw [hstep] at hs
    exact ⟨i,by omega,hs⟩

/-- Given the real-variable estimate for three choices and units on any
polynomially bounded common denominator, obtain a bound uniform in the
number of choices and the initial forbidden set. -/
theorem terminal_from_three (s : ℕ) {θ c : ℝ} (ht : 0 < θ) (ht' : θ ≤ 1)
    (hc : 0 < c) (hthree : BaseCount EarlyZero (s+1+2) θ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, 2 ≤ b → ∀ k L : ℕ,
      ∀ P : ℚ, P.den ≤ b^s → ∀ S : Finset ℕ,
      (∀ a ∈ S, a ≤ b ∧ 0 < (a:ℚ)/b - P ∧
        ∃ F : Finset ℕ, F.card ≤ L ∧ ∃ t ≤ k+2, rem F ((a:ℚ)/b - P) t = 0) →
      (S.card:ℝ) ≤ C*((L:ℝ)+1)^2 * (b:ℝ)^(1-θ*(2/3:ℝ)^k) := by
  obtain ⟨C,hC,h⟩ := propagate EarlyZero stop_peels s ht ht' hc hthree
  refine ⟨C,hC,?_⟩
  intro b hb k L P hp S hS
  exact h b hb k L P hp S (fun a ha => ⟨(hS a ha).1,(hS a ha).2.1,(hS a ha).2⟩)

end OMA.Checkpoint

#print axioms OMA.Checkpoint.stop_peels
#print axioms OMA.Checkpoint.terminal_from_three
