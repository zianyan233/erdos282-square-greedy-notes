import FormalConjectures.ErdosProblems.«282»

/-!
# Finite square-greedy words and a cut on the input grid

We work directly from the remainder recursion. The ordinary upper gap is kept
at every step, as in the spaced trace of InertUpstream. At the first cut
below 1/q we retain a bound on the width of the preceding prefix interval.
-/

open Erdos282 Finset
namespace SquareProbe

def value (s : Finset ℕ) : ℚ := ∑ n ∈ s, 1 / (n : ℚ) ^ 2

/-- The three numerical conditions record a least square and its remaining gap. -/
inductive Trace : ℚ → Finset ℕ → Prop
  | done : Trace 0 ∅
  | step {x : ℚ} {n : ℕ} {s : Finset ℕ} (hn : 4 ≤ n)
      (hlo : 1 ≤ x * (n : ℚ) ^ 2) (hhi : x * ((n : ℚ) - 1) ^ 2 < 1)
      (hgap : (x - 1 / (n : ℚ) ^ 2) * (n : ℚ) ^ 3 < 4)
      (hgt : ∀ k ∈ s, n < k) (next : Trace (x - 1 / (n : ℚ) ^ 2) s) :
      Trace x (insert n s)

variable {x : ℚ} {s b : Finset ℕ} {n a q : ℕ}

theorem Trace.total (h : Trace x s) : value s = x := by
  induction h with
  | done => simp [value]
  | @step x n s _ _ _ _ hgt _ ih =>
    have hn : n ∉ s := fun h => lt_irrefl _ (hgt n h)
    unfold value at *
    rw [sum_insert hn, ih]
    ring

theorem Trace.roots (h : Trace x s) : ∀ k ∈ s, 4 ≤ k := by
  induction h with
  | done => simp
  | step hn _ _ _ _ _ ih => simpa using And.intro hn ih

theorem Trace.start (h : Trace x s) : ∀ k ∈ s, 1 ≤ x * (k : ℚ) ^ 2 := by
  cases h with
  | done => simp
  | @step x n s hn hlo _ _ hgt _ =>
    have hx : 0 ≤ x := by
      by_contra! hh
      linarith [mul_nonpos_of_nonpos_of_nonneg hh.le (sq_nonneg (n : ℚ))]
    intro k hk
    rcases mem_insert.mp hk with rfl | ht
    · exact hlo
    · exact hlo.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (hgt k ht).le) 2) hx)

/-- The height saving used for a probe on any subword starting at n. -/
theorem Trace.tail (h : Trace x s) (hn : n ∈ s) :
    value (s.filter fun k => n < k) * (n : ℚ) ^ 3 < 4 := by
  induction h with
  | done => simp at hn
  | @step x m s _ _ _ hgap hgt next ih =>
    rcases mem_insert.mp hn with rfl | ht
    · rw [show (insert n s).filter (fun k => n < k) = s by
            rw [filter_insert, if_neg (lt_irrefl _), filter_true_of_mem hgt], next.total]
      exact hgap
    · rw [filter_insert, if_neg (not_lt.mpr (hgt n ht).le)]
      exact ih ht

/-- All admissible squares are still available. -/
def Ready (A : Set ℕ) (x : ℚ) :=
  A ⊆ {d | IsSquare d} ∧ (∀ k : ℕ, 1 / x ≤ (k : ℚ) ^ 2 → k ^ 2 ∈ A)

theorem pick {A : Set ℕ} (hr : Ready A x) (hx : 0 < x) (hsm : x ≤ 1 / 12) :
    ∃ n : ℕ, 4 ≤ n ∧ sInf {d | d ∈ A ∧ 1 / x ≤ (d : ℚ)} = n ^ 2 ∧
      1 ≤ x * (n : ℚ) ^ 2 ∧ x * ((n : ℚ) - 1) ^ 2 < 1 := by
  let D := {d : ℕ | d ∈ A ∧ 1 / x ≤ (d : ℚ)}
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / x)
  have hj' : 1 / x ≤ (j : ℚ) ^ 2 := hj.le.trans (by
    exact_mod_cast (show j ≤ j ^ 2 by nlinarith))
  have hn : D.Nonempty := ⟨j ^ 2, hr.2 j hj', by simpa using hj'⟩
  obtain ⟨hd, hmin⟩ := (show sInf D ∈ D from Nat.sInf_mem hn)
  obtain ⟨n, he⟩ := hr.1 hd
  rw [← sq] at he
  rw [he, Nat.cast_pow, div_le_iff₀ hx, mul_comm] at hmin
  have hn4 : 4 ≤ n := by
    by_contra! h
    have hb : (n : ℚ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
    nlinarith [mul_le_mul hsm (show (n : ℚ) ^ 2 ≤ 9 by nlinarith) (sq_nonneg _) (by norm_num)]
  refine ⟨n, hn4, he, hmin, ?_⟩
  by_contra! hh
  have hm : 1 / x ≤ ((n - 1 : ℕ) : ℚ) ^ 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, div_le_iff₀ hx, mul_comm]
    exact hh
  have hle : sInf D ≤ (n - 1) ^ 2 :=
    Nat.sInf_le (show (n - 1) ^ 2 ∈ D from ⟨hr.2 _ hm, by simpa using hm⟩)
  rw [he] at hle
  exact (Nat.pow_lt_pow_left (show n - 1 < n by omega) (by decide : 2 ≠ 0)).not_ge hle

theorem gap {z : ℚ} (hn : 4 ≤ z) (hh : x * (z - 1) ^ 2 < 1) :
    (x - 1 / z ^ 2) * z ^ 3 < 4 := by
  have hz : 0 < z := by linarith
  have hm : 0 < z - 1 := by linarith
  rw [show (x - 1 / z ^ 2) * z ^ 3 = x * z ^ 3 - z by field_simp]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (z - 1))
  nlinarith [mul_lt_mul_of_pos_right hh (pow_pos hz 3)]

theorem extract_aux {A : Set ℕ} (hr : Ready A x) (hx : 0 ≤ x) (hsm : x ≤ 1 / 12)
    {t : ℕ} (hhit : greedyUnitFractionRem A x t = 0) : ∃ s, Trace x s := by
  induction t generalizing x A with
  | zero | succ t ih =>
    rcases hx.eq_or_lt with he | h
    · exact ⟨∅, he ▸ Trace.done⟩
    obtain ⟨n, hn, hp, hlo, hhi⟩ := pick hr h hsm
    have hn' : (4 : ℚ) ≤ n := by exact_mod_cast hn
    have hg := gap hn' hhi
    rw [greedyUnitFractionRem, if_neg h.not_ge] at hhit
    dsimp only at hhit
    rw [hp, Nat.cast_pow] at hhit
    first
    | exact ⟨{n}, Trace.step (s := ∅) hn hlo hhi hg (by simp) (by rw [hhit]; exact Trace.done)⟩
    | let y := x - 1 / (n : ℚ) ^ 2
      have hnp : (0 : ℚ) < n := by linarith
      have hy : 0 ≤ y := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr hlo)
      have hyx : y ≤ x := sub_le_self _ (by positivity)
      have hgt (k : ℕ) (hk : 1 ≤ y * (k : ℚ) ^ 2) : n < k := by
        by_contra! he
        have hkn : (k : ℚ) ≤ n := by exact_mod_cast he
        have h₀ := hk.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hkn 2) hy)
        change y * (n : ℚ) ^ 3 < 4 at hg
        nlinarith [mul_le_mul_of_nonneg_right h₀ hnp.le]
      rcases hy.eq_or_lt with hzero | hyp
      · exact ⟨{n}, Trace.step (s := ∅) hn hlo hhi hg (by simp) (by
          change Trace y ∅
          rw [← hzero]
          exact Trace.done)⟩
      have hnxt : Ready (A \ {n ^ 2}) y := by
        refine ⟨fun _ hd => hr.1 hd.1, fun k hk => ?_⟩
        have hh := (div_le_iff₀ hyp).mp hk
        rw [mul_comm] at hh
        exact ⟨hr.2 k ((one_div_le_one_div_of_le hyp hyx).trans hk),
          (Nat.pow_lt_pow_left (hgt k hh) (by decide : 2 ≠ 0)).ne'⟩
      obtain ⟨s, hs⟩ := ih hnxt hy (hyx.trans hsm) hhit
      exact ⟨insert n s, Trace.step hn hlo hhi hg (fun k hk => hgt k (hs.start k hk)) hs⟩

theorem extract (hx : 0 ≤ x) (hsm : x ≤ 1 / 12)
    {t : ℕ} (hhit : greedyUnitFractionRem {d | IsSquare d} x t = 0) : ∃ s, Trace x s :=
  extract_aux ⟨Set.Subset.rfl, fun k _ => ⟨k, sq k⟩⟩ hx hsm hhit

/-- P is the set strictly before the first remainder below 1/q, X the crossing root. -/
structure Cut (x : ℚ) (q : ℕ) (P : Finset ℕ) (X : ℕ) : Prop where
  lb : 1 / (q : ℚ) ≤ x - value P
  ub : (x - value P) * (∏ i ∈ P, (i : ℚ)) ≤ 4 ^ P.card * x
  lo : 0 ≤ x - value P - 1 / (X : ℚ) ^ 2
  hi : x - value P - 1 / (X : ℚ) ^ 2 < 1 / q
  size : ((X : ℚ) - 1) ^ 2 < q

theorem Trace.cut (h : Trace x s) (hq : 0 < q) (hx : 1 / (q : ℚ) ≤ x) :
    ∃ (P : Finset ℕ) (X : ℕ), P ⊆ s ∧ X ∈ s ∧ X ∉ P ∧ Cut x q P X := by
  have hq' : (0 : ℚ) < q := by positivity
  induction h with
  | done => exact ((one_div_pos.mpr hq').not_ge hx).elim
  | @step x n s hn hlo hhi hg hgt _ ih =>
    have hn' : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    have hns : n ∉ s := fun h => lt_irrefl _ (hgt n h)
    by_cases h : x - 1 / (n : ℚ) ^ 2 < 1 / q
    · refine ⟨∅, n, empty_subset _, mem_insert_self _ _, notMem_empty _, ?_⟩
      have hsz := (mul_le_mul_of_nonneg_right hx (sq_nonneg ((n : ℚ) - 1))).trans_lt hhi
      rw [one_div, inv_mul_lt_iff₀ hq', mul_one] at hsz
      have h0 : 0 ≤ x - 1 / (n : ℚ) ^ 2 :=
        sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr hlo)
      refine ⟨by simpa [value] using hx, by simp [value], by simpa [value] using h0,
        by simpa [value] using h, hsz⟩
    obtain ⟨P, X, hP, hX, hXP, c⟩ := ih (not_lt.mp h)
    have hnP : n ∉ P := fun h => hns (hP h)
    have e : x - value (insert n P) = x - 1 / (n : ℚ) ^ 2 - value P := by
      rw [value, sum_insert hnP, value]
      ring
    refine ⟨insert n P, X, insert_subset_insert n hP, mem_insert_of_mem hX,
      (by simp [hXP, (hgt X hX).ne']), ?_⟩
    constructor
    · rw [e]; exact c.lb
    · have ht : (x - 1 / (n : ℚ) ^ 2) * n ≤ 4 * x := by
        apply le_of_mul_le_mul_right _ (pow_pos hn' 2)
        nlinarith
      rw [e, prod_insert hnP, card_insert_of_notMem hnP, pow_succ]
      calc
        _ = ((x - 1 / (n : ℚ) ^ 2 - value P) * (∏ i ∈ P, (i : ℚ))) * n := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right c.ub hn'.le).trans (by
          convert mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℚ) ≤ 4 ^ P.card) using 1
            <;> ring)
    · rw [e]; exact c.lo
    · rw [e]; exact c.hi
    · exact c.size

end SquareProbe
