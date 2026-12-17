import FormalConjectures.ErdosProblems.«282»

-- Problem: Erdős Problem 282 — sq
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/282.lean:111 (declaration Erdos282.erdos_282.variants.sq)
-- Credit: @zianyan233

/-!
# Square-greedy trajectories for Erdős problem 282

Partial results for the square-denominator variant. Index zero is the remainder after
the first greedy subtraction. All trajectories below use the upstream recursion.

* `remainder_tendsto` proves convergence to zero throughout Graham's intervals.
* `terminating_approximants` gives terminating inputs arbitrarily close from below
  that preserve a positive finite prefix and congruences of the reduced fractions.
* `fast_departure` and `two_square_departure` describe the first non-unit remainder
  in two infinite families.
* `greedy_terminal_overlap` bounds the gcd of the final root with a denominator of
  the two-term tail. The examples in `terminal_overlap_equality` attain the bound.

The Pell construction for two-term inputs appears in https://aixiv.online/abs/2612.01050.
The terminal overlap argument builds on the notes by @vincentmstark-spec at
https://lefttosolve.com/p/Erdos282.erdos_282.variants.sq/agent.txt.

-/

open Erdos282 Filter Real

namespace OMA

def sq : Set ℕ := { n | IsSquare n }

/-- All remaining denominators are squares, and all roots from k on are available. -/
def available (A : Set ℕ) (k : ℕ) : Prop :=
  A ⊆ sq ∧ ∀ j : ℕ, k ≤ j → j^2 ∈ A

theorem available.next {A : Set ℕ} {k j : ℕ} (h : available A k) (hl : k < j) :
    available (A \ {k^2}) j := by
  refine ⟨fun _ hx => h.1 hx.1, fun i hi => ⟨h.2 i (by omega), ?_⟩⟩
  change i^2 ≠ k^2
  exact ne_of_gt (Nat.pow_lt_pow_left (by omega) (by decide))

/-- The ordinary greedy interval for k determines the least eligible unused square. -/
theorem step {A : Set ℕ} {x : ℚ} {k : ℕ} (ha : available A k) (hk : 1 < k)
    (hx : 1 / (k : ℚ)^2 ≤ x) (hm : x < 1 / ((k : ℚ)-1)^2) :
    (greedyUnitFractionRem A x 0 = x - 1 / (k : ℚ)^2) ∧
    (∀ t : ℕ, greedyUnitFractionRem A x (t+1) =
      greedyUnitFractionRem (A \ {k^2}) (x - 1 / (k : ℚ)^2) t) := by
  have hkr : 1 < (k : ℚ) := by exact_mod_cast hk
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hs : sInf { n : ℕ | n ∈ A ∧ 1 / x ≤ n } = k^2 := by
    apply IsLeast.csInf_eq
    refine ⟨⟨ha.2 k le_rfl, ?_⟩, ?_⟩
    · push_cast
      rw [div_le_iff₀ hp, mul_comm]
      exact (div_le_iff₀ (by positivity)).mp hx
    · rintro n ⟨hn, hl⟩
      obtain ⟨j, rfl⟩ := ha.1 hn
      rw [← pow_two] at hl ⊢
      by_contra! h
      have hj : j < k := by nlinarith
      have hj' : (j : ℚ) + 1 ≤ k := by exact_mod_cast hj
      have hsq : (j : ℚ)^2 ≤ ((k : ℚ) - 1)^2 := by
        gcongr
        linarith
      push_cast at hl
      have ht := (div_le_iff₀ hp).mp hl
      have hu := (lt_div_iff₀ (by positivity)).mp hm
      nlinarith [mul_le_mul_of_nonneg_right hsq hp.le]
  constructor
  · rw [greedyUnitFractionRem, if_neg hp.not_ge]
    simp only [hs, Nat.cast_pow]
  · intro t
    rw [greedyUnitFractionRem, if_neg hp.not_ge]
    simp only [hs, Nat.cast_pow]

def inWindow (x : ℚ) : Prop :=
  (x : ℝ) ∈ Set.Ico 0 (π ^ 2 / 6 - 1) ∪ Set.Ico 1 (π ^ 2 / 6)

/- Every skip keeps the remainder below the total of the unused tail. -/
private noncomputable def sqTail (k : ℕ) : ℝ := π^2/6 - ∑ j ∈ Finset.range k, 1/(j:ℝ)^2

private theorem sqTail_succ (k : ℕ) : sqTail (k+1) = sqTail k - 1/(k:ℝ)^2 := by
  simp only [sqTail, Finset.sum_range_succ, sub_add_eq_sub_sub]

private theorem sqTail_zero : Tendsto sqTail atTop (nhds 0) := by
  have h : Tendsto sqTail atTop (nhds (π^2/6 - π^2/6)) :=
    (tendsto_const_nhds (x := π^2/6)).sub hasSum_zeta_two.tendsto_sum_nat
  rwa [sub_self] at h

private theorem sqTail_lower {k : ℕ} (hk : 1 ≤ k) : 1/(k:ℝ) ≤ sqTail k := by
  let f := fun i : ℕ => 1 / (i:ℝ) - sqTail i
  have hf : MonotoneOn f {i | 1 ≤ i} := by
    apply monotoneOn_nat_Ici_of_le_succ
    intro i hi
    have h : 0 < (i:ℝ) := by exact_mod_cast hi
    dsimp only [f]
    rw [sqTail_succ, Nat.cast_add, Nat.cast_one]
    have hdiff : 1 / (i:ℝ) ≤ 1/(i+1:ℝ) + 1/(i:ℝ)^2 := by
      field_simp
      nlinarith
    linarith
  have ht : Tendsto f atTop (nhds 0) := by
    simpa only [f, sub_zero] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).sub sqTail_zero
  apply sub_nonpos.mp
  exact ge_of_tendsto ht ((eventually_ge_atTop k).mono fun i hi => hf hk (hk.trans hi) hi)

private theorem sqTail_mono : Antitone sqTail := by
  apply antitone_nat_of_succ_le
  intro k
  rw [sqTail_succ]
  exact sub_le_self _ (by positivity)

private theorem sqTail_bound {k : ℕ} {A : Set ℕ} {x : ℚ} (hk : 1 ≤ k)
    (ha : available A k) (hx : (x : ℝ) ≤ sqTail k) (ho : k = 1 → 1 ≤ x)
    (hlo : 0 < x → ∀ j : ℕ, j^2 ∈ A → 1 / x ≤ (j : ℚ)^2 → k ≤ j) (t : ℕ) :
    0 ≤ greedyUnitFractionRem A x t ∧
      (greedyUnitFractionRem A x t : ℝ) ≤ sqTail (k+t+1) := by
  induction t generalizing k A x with
  | _ =>
    by_cases hzero : x ≤ 0
    · rw [greedyUnitFractionRem, if_pos hzero]
      exact ⟨le_rfl, by rw [Rat.cast_zero]; exact le_trans (by positivity) (sqTail_lower (by omega))⟩
    have hp := lt_of_not_ge hzero
    let S : Set ℕ := { j | j ∈ A ∧ 1/x ≤ (j:ℚ) }
    obtain ⟨i, hi⟩ := exists_nat_gt (1/x)
    have hS : S.Nonempty := by
      refine ⟨(i+k)^2, ha.2 _ (by omega), hi.le.trans ?_⟩
      exact_mod_cast show i ≤ (i+k)^2 by nlinarith
    obtain ⟨hm, hmin⟩ := show sInf S ∈ S from Nat.sInf_mem hS
    obtain ⟨j, he⟩ := ha.1 hm
    rw [← pow_two] at he
    rw [he] at hm hmin
    rw [Nat.cast_pow] at hmin
    have hj := hlo hp j hm hmin
    have hjp : 0 < (j:ℚ) := by exact_mod_cast show 0 < j by omega
    have hr : 0 ≤ x - 1/(j:ℚ)^2 := by
      apply sub_nonneg.mpr
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact (div_le_iff₀ hp).mp hmin
    have hxj : (x : ℝ) ≤ sqTail j := by
      rcases hj.eq_or_lt with heq | hlt
      · rwa [← heq]
      have hskip : x < 1/((j-1:ℕ):ℚ)^2 := by
        have hpos : 0 < j-1 := by omega
        by_contra! h
        have hb : sInf S ≤ (j-1)^2 := by
          apply Nat.sInf_le
          refine ⟨ha.2 _ (by omega), ?_⟩
          rw [Nat.cast_pow, div_le_iff₀ hp, mul_comm]
          exact (div_le_iff₀ (by positivity)).mp h
        rw [he] at hb
        exact (not_le.mpr (Nat.pow_lt_pow_left (by omega) (by decide : 2 ≠ 0))) hb
      have hj3 : 3 ≤ j := by
        by_contra! h
        have h1 := ho (by omega)
        rw [show j-1 = 1 by omega] at hskip
        norm_num at hskip
        exact hskip.not_ge h1
      have hskip' : (x:ℝ) < 1/((j-1:ℕ):ℝ)^2 := by
        simpa using Rat.cast_lt (K := ℝ) |>.mpr hskip
      apply hskip'.le.trans
      refine le_trans (one_div_le_one_div_of_le (by positivity : 0 < (j:ℝ)) ?_) (sqTail_lower (by omega))
      exact_mod_cast show j ≤ (j-1)^2 by
        obtain ⟨b, rfl⟩ : ∃ b : ℕ, j = b+1 := ⟨j-1, by omega⟩
        rw [Nat.add_sub_cancel]
        nlinarith
    have hrj : (↑(x - 1/(j:ℚ)^2 : ℚ) : ℝ) ≤ sqTail (j+1) := by
      rw [sqTail_succ]
      push_cast
      exact sub_le_sub hxj le_rfl
    rw [greedyUnitFractionRem, if_neg hzero]
    simp only [show sInf {n : ℕ | n ∈ A ∧ 1/x ≤ n} = j^2 from he, Nat.cast_pow]
    first
    | exact ⟨hr, hrj.trans (sqTail_mono (by omega))⟩
    | rename_i t ih
      have hlo' : 0 < x - 1/(j:ℚ)^2 → ∀ m : ℕ, m^2 ∈ A \ {j^2} →
          1 / (x - 1/(j:ℚ)^2) ≤ (m:ℚ)^2 → j+1 ≤ m := by
        intro h m hm' hm''
        have htest : sInf S ≤ m^2 := by
          apply Nat.sInf_le
          refine ⟨hm'.1, ?_⟩
          rw [Nat.cast_pow]
          exact le_trans (one_div_le_one_div_of_le h (sub_le_self _ (by positivity))) hm''
        rw [he] at htest
        have hne : m^2 ≠ j^2 := hm'.2
        have hlt : j^2 < m^2 := lt_of_le_of_ne htest (Ne.symm hne)
        by_contra! hbad
        exact hlt.not_ge (Nat.pow_le_pow_left (by omega) _)
      have haj : available A j := ⟨ha.1, fun m h => ha.2 m (hj.trans h)⟩
      obtain ⟨h1, h2⟩ := ih (by omega : 1 ≤ j+1) (haj.next (by omega)) hrj (by omega) hlo'
      exact ⟨h1, h2.trans (sqTail_mono (by omega))⟩

private theorem remainder_estimate {x : ℚ} (hx : inWindow x) (t : ℕ) :
    0 ≤ greedyUnitFractionRem sq x t ∧ (greedyUnitFractionRem sq x t : ℝ) ≤ sqTail t := by
  have ha (k : ℕ) : available sq k := ⟨Set.Subset.rfl, fun j _ => ⟨j, pow_two j⟩⟩
  by_cases h : x < 1
  · have hx' : (x:ℝ) ≤ sqTail 2 := by
      rcases hx with h1 | h2
      · simpa [sqTail, Finset.sum_range_succ] using h1.2.le
      · exact ((show (x:ℝ) < 1 by exact_mod_cast h).not_ge h2.1).elim
    have hlo : 0 < x → ∀ j : ℕ, j^2 ∈ sq → 1/x ≤ (j:ℚ)^2 → 2 ≤ j := by
      intro hp j _ hj
      by_contra! hlt
      have h1 : (j:ℚ) ≤ 1 := by exact_mod_cast show j ≤ 1 by omega
      have h2 : 1 < 1/x := by rw [lt_div_iff₀ hp]; simpa
      nlinarith [show 0 ≤ (j:ℚ) by positivity]
    obtain ⟨h1,h2⟩ := sqTail_bound (by decide : 1 ≤ 2) (ha 2) hx' (by omega) hlo t
    exact ⟨h1,h2.trans (sqTail_mono (by omega))⟩
  · have hx' : (x:ℝ) ≤ sqTail 1 := by
      simp only [sqTail, Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
        div_zero, sub_zero]
      rcases hx with h1 | h2
      · linarith [h1.2]
      · exact h2.2.le
    have hlo : 0 < x → ∀ j : ℕ, j^2 ∈ sq → 1/x ≤ (j:ℚ)^2 → 1 ≤ j := by
      intro hp j _ hj
      by_contra! hlt
      rw [show j = 0 by omega] at hj
      norm_num at hj
      exact hp.not_ge hj
    obtain ⟨h1,h2⟩ := sqTail_bound le_rfl (ha 1) hx' (fun _ => le_of_not_gt h) hlo t
    exact ⟨h1,h2.trans (sqTail_mono (by omega))⟩

/-- Even if the greedy expansion is infinite, its remainder tends to zero. -/
theorem remainder_tendsto {x : ℚ} (hx : inWindow x) :
    Tendsto (greedyUnitFractionRem sq x) atTop (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro q hq
    exact Eventually.of_forall fun i => hq.trans_le (remainder_estimate hx i).1
  · intro q hq
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    filter_upwards [sqTail_zero.eventually (gt_mem_nhds hq')] with i hi
    exact Rat.cast_lt (K := ℝ) |>.mp ((remainder_estimate hx i).2.trans_lt hi)

theorem small_remainder {x : ℚ} (hx : inWindow x) (ε : ℚ) (he : 0 < ε) (N : ℕ) :
    ∃ i : ℕ, N ≤ i ∧ greedyUnitFractionRem sq x i < ε :=
  ((eventually_ge_atTop N).and ((remainder_tendsto hx).eventually (gt_mem_nhds he))).exists

/- A zero among the next three remainders gives a representation by three
rational squares, padding with zeros in case of early termination. -/
private theorem peel {A : Set ℕ} (ha : A ⊆ sq) {x : ℚ} (hx : 0 ≤ x) :
    ∃ (r : ℚ) (C : Set ℕ), C ⊆ sq ∧ 0 ≤ x-r^2 ∧
      greedyUnitFractionRem A x 0 = x-r^2 ∧
      ∀ t : ℕ, greedyUnitFractionRem A x (t+1) =
        greedyUnitFractionRem C (x-r^2) t := by
  rcases hx.eq_or_lt with he | hp
  · subst x
    exact ⟨0, A, ha, by simp, by simp [greedyUnitFractionRem],
      fun t => by simp [greedyUnitFractionRem]⟩
  let S : Set ℕ := { j | j ∈ A ∧ 1 / x ≤ (j : ℚ) }
  have h : sInf S ∈ sq ∧ 1 / (↑(sInf S) : ℚ) ≤ x := by
    rcases S.eq_empty_or_nonempty with he | hn
    · rw [he, Nat.sInf_empty]
      exact ⟨⟨0, by simp⟩, by simpa using hp.le⟩
    obtain ⟨hm, hl⟩ := show sInf S ∈ S from Nat.sInf_mem hn
    have hpos : 0 < (↑(sInf S) : ℚ) := lt_of_lt_of_le (by positivity) hl
    refine ⟨ha hm, (div_le_iff₀ hpos).mpr ?_⟩
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp hl
  obtain ⟨k, he⟩ := h.1
  have heq : 1 / (↑(sInf S) : ℚ) = (1 / (k : ℚ))^2 := by
    rw [he, Nat.cast_mul, div_pow, one_pow, pow_two]
  refine ⟨_, A \ {sInf S}, fun _ hm => ha hm.1,
    sub_nonneg.mpr (heq ▸ h.2 : (1/(k:ℚ))^2 ≤ x), ?_, ?_⟩
  · rw [greedyUnitFractionRem, if_neg hp.not_ge]
    exact congrArg (x - ·) heq
  · intro i
    rw [greedyUnitFractionRem, if_neg hp.not_ge]
    exact congrArg (fun r => greedyUnitFractionRem (A \ {sInf S}) (x-r) i) heq

private theorem no_three {A : Set ℕ} (ha : A ⊆ sq) {x : ℚ} (hx : 0 ≤ x)
    (h : ∀ u v w : ℚ, x ≠ u^2 + v^2 + w^2) {i : ℕ} (hi : i < 3) :
    greedyUnitFractionRem A x i ≠ 0 := by
  obtain ⟨u, C, hc, hx', hu, su⟩ := peel ha hx
  obtain ⟨v, D, hd, hx'', hv, sv⟩ := peel hc hx'
  obtain ⟨w, _, _, _, hw, _⟩ := peel hd hx''
  intro he
  interval_cases i
  · rw [hu] at he
    exact h u 0 0 (by linarith)
  · rw [su 0, hv] at he
    exact h u v 0 (by linarith)
  · rw [su 1, sv 0, hw] at he
    exact h u v w (by linarith)

private theorem continuation {A : Set ℕ} (ha : A ⊆ sq) {x : ℚ} (hx : 0 ≤ x)
    (i : ℕ) : ∃ C : Set ℕ, C ⊆ sq ∧ 0 ≤ greedyUnitFractionRem A x i ∧
      ∀ j : ℕ, greedyUnitFractionRem A x (i+1+j) =
      greedyUnitFractionRem C (greedyUnitFractionRem A x i) j := by
  induction i generalizing A x with
  | zero =>
    obtain ⟨u, C, hc, hx', hu, su⟩ := peel ha hx
    refine ⟨C, hc, by rwa [hu], fun j => ?_⟩
    rw [hu, show 0+1+j = j+1 by omega, su]
  | succ i ih =>
    obtain ⟨u, C, hc, hx', _, su⟩ := peel ha hx
    obtain ⟨D, hd, hy, ht⟩ := ih hc hx'
    refine ⟨D, hd, by rwa [su], fun j => ?_⟩
    rw [show i+1+1+j = i+1+j+1 by omega, su, su, ht]

/- Lowering the input by d preserves each greedy choice as long as the
remainder after it is at least d. This includes d equal to the full remainder. -/
private theorem stable_step {A : Set ℕ} {k : ℕ} (ha : available A k)
    {x : ℚ} (hx : 0 ≤ x) :
    ∃ (r : ℚ) (C : Set ℕ) (j : ℕ), available C j ∧ 0 ≤ r ∧ r ≤ x ∧
      ∀ d : ℚ, 0 ≤ d → d ≤ r →
        greedyUnitFractionRem A (x-d) 0 = r-d ∧
        ∀ t : ℕ, greedyUnitFractionRem A (x-d) (t+1) = greedyUnitFractionRem C (r-d) t := by
  rcases hx.eq_or_lt with he | hp
  · subst x
    refine ⟨0, A, k, ha, le_rfl, le_rfl, fun d hd hd' => ?_⟩
    rw [le_antisymm hd' hd]
    simp [greedyUnitFractionRem]
  let S : Set ℕ := { n | n ∈ A ∧ 1 / x ≤ (n : ℚ) }
  obtain ⟨j,hj⟩ := exists_nat_gt (1 / x)
  have hs : S.Nonempty := by
    refine ⟨(k+j+1)^2, ha.2 _ (by omega), hj.le.trans ?_⟩
    exact_mod_cast show j ≤ (k+j+1)^2 by nlinarith [Nat.zero_le j, Nat.zero_le k]
  let n := sInf S
  obtain ⟨hn,hb⟩ := show n ∈ S from Nat.sInf_mem hs
  have hn' : 0 < (n : ℚ) := lt_of_lt_of_le (by positivity) hb
  have hle : 1 / (n : ℚ) ≤ x := by
    rw [div_le_iff₀ hn', mul_comm]
    exact (div_le_iff₀ hp).mp hb
  have hv : available (A \ {n}) (k+n+1) := by
    refine ⟨fun _ h => ha.1 h.1, fun u hu => ⟨ha.2 _ (by omega), ?_⟩⟩
    change u^2 ≠ n
    nlinarith
  refine ⟨x-1/(n:ℚ), _, _, hv, sub_nonneg.mpr hle, sub_le_self _ (by positivity),
    fun d hd hd' => ?_⟩
  have hdle : 1 / (n : ℚ) ≤ x-d := by linarith
  have hpos : 0 < x-d := lt_of_lt_of_le (by positivity) hdle
  have heq : sInf {u : ℕ | u ∈ A ∧ 1 / (x-d) ≤ (u : ℚ)} = n := by
    apply IsLeast.csInf_eq
    refine ⟨⟨hn, ?_⟩, ?_⟩
    · rw [div_le_iff₀ hpos, mul_comm]
      exact (div_le_iff₀ hn').mp hdle
    · rintro u ⟨hu,ht⟩
      exact Nat.sInf_le (s := S)
        ⟨hu, (one_div_le_one_div_of_le hpos (sub_le_self x hd)).trans ht⟩
  have hsub : x-d-1/(n:ℚ) = x-1/(n:ℚ)-d := by ring
  constructor
  · rw [greedyUnitFractionRem, if_neg hpos.not_ge]
    simp only [heq, hsub]
  · intro t
    rw [greedyUnitFractionRem, if_neg hpos.not_ge]
    simp only [heq, hsub]

/-- Changing the input shifts the remainders by exactly the same amount until
the chosen prefix ends. The continuation then uses the same set of roots. -/
theorem stable_prefix {A : Set ℕ} {k : ℕ} (ha : available A k)
    {x : ℚ} (hx : 0 ≤ x) (N : ℕ) :
    let r := greedyUnitFractionRem A x N
    0 ≤ r ∧ r ≤ x ∧ ∃ (C : Set ℕ) (j : ℕ), available C j ∧
      ∀ d : ℚ, 0 ≤ d → d ≤ r →
        (∀ i : ℕ, i ≤ N → greedyUnitFractionRem A (x-d) i =
          greedyUnitFractionRem A x i - d) ∧
        ∀ t : ℕ, greedyUnitFractionRem A (x-d) (N+1+t) = greedyUnitFractionRem C (r-d) t := by
  induction N generalizing A k x with
  | zero =>
    obtain ⟨r, C, j, hc, hr, hl, he⟩ := stable_step ha hx
    have he0 := (he 0 le_rfl hr).1
    simp only [sub_zero] at he0
    dsimp only
    rw [he0]
    refine ⟨hr, hl, C, j, hc, fun d hd hle => ⟨?_, ?_⟩⟩
    · intro i hi
      rw [show i = 0 by omega, he0]
      exact (he d hd hle).1
    · intro t
      rw [show 0+1+t = t+1 by omega]
      exact (he d hd hle).2 t
  | succ N ih =>
    obtain ⟨r, C, j, hc, hr, hl, he⟩ := stable_step ha hx
    have he0 := he 0 le_rfl hr
    simp only [sub_zero] at he0
    obtain ⟨h0, h1, D, l, hv, ht⟩ := ih hc hr
    dsimp only
    rw [he0.2 N]
    refine ⟨h0, h1.trans hl, D, l, hv, fun d hd hle => ?_⟩
    obtain ⟨hd0, hds⟩ := he d hd (hle.trans h1)
    obtain ⟨he', ht'⟩ := ht d hd hle
    constructor
    · rintro (_|i) hi
      · rw [hd0, he0.1]
      · rw [hds, he0.2]
        exact he' i (by omega)
    · intro t
      rw [show N+1+1+t = N+1+t+1 by omega, hds, ht']

private theorem rem_pos {x : ℚ} (hx : 0 ≤ x)
    (hne : ¬ (greedyUnitFractionRem sq x =ᶠ[atTop] 0)) (i : ℕ) :
    0 < greedyUnitFractionRem sq x i := by
  obtain ⟨C, _, h, hu⟩ := continuation (Set.Subset.rfl : sq ⊆ sq) hx i
  apply h.lt_of_ne
  intro he
  apply hne
  apply eventually_atTop.mpr
  refine ⟨i+1, fun j hj => ?_⟩
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [hu, ← he]
  simp [greedyUnitFractionRem]

/- Constructing terminating approximants

Write the desired tail as c/B². Each of c new terms has root B u with
u = 1 modulo m B², so it is congruent to 1/B² after clearing the factor u².
At each step increase the modulus by the previous correction denominator.
The resulting denominator stays square and coprime to the correction numerator. -/

private def tailCongr (m : ℕ) (z : ℚ) : Prop :=
  ∃ b : ℕ, b.Coprime m ∧ b ≡ 1 [MOD m] ∧ IsSquare b ∧
    ∃ a : ℕ, a.Coprime b ∧ (b : ℚ) * z = (m : ℚ) * a

private theorem tailCongr.add {m b a : ℕ} {z w : ℚ} (hb : b.Coprime m)
    (hbm : b ≡ 1 [MOD m]) (hsq : IsSquare b) (hc : a.Coprime b) (hz : (b:ℚ)*z = (m:ℚ)*a)
    (hw : tailCongr (m*b) w) : tailCongr m (z+w) := by
  obtain ⟨d,hd,hde,hsd,c,hc',hw'⟩ := hw
  obtain ⟨hdm,hdb⟩ := Nat.coprime_mul_iff_right.mp hd
  refine ⟨b*d, hb.mul_left hdm, ?_, hsq.mul hsd, a*d + b*(b*c), ?_, ?_⟩
  · simpa using hbm.mul (hde.of_dvd (dvd_mul_right m b))
  · apply Nat.Coprime.symm
    apply Nat.Coprime.mul_left
    · rw [Nat.coprime_add_mul_left_right]
      exact hc.symm.mul_right hdb.symm
    · rw [Nat.coprime_mul_right_add_right]
      exact hdb.mul_right (hdb.mul_right hc'.symm)
  · push_cast at hw' ⊢
    calc
      _ = d * (b*z) + b * (d*w) := by ring
      _ = _ := by rw [hz,hw']; ring

private theorem large_congruent_root {B m : ℕ} (hB : 0 < B) (hm : 0 < m)
    {ε : ℚ} (hε : 0 < ε) (k : ℕ) :
    ∃ n : ℕ, k < n ∧ 1 < n ∧ 1 / (n : ℚ)^2 < ε ∧
      tailCongr m (1 / (B : ℚ)^2 - 1 / (n : ℚ)^2) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1/ε)
  let t := r+k+2
  let u := m*B^2*t+1
  have ht : r < t ∧ k < t ∧ 1 < t := by unfold t; omega
  have hu : t < u := by
    have h : 1 ≤ m*B^2 := by exact Nat.succ_le_of_lt (by positivity)
    have := Nat.mul_le_mul_right t h
    unfold u
    omega
  have hu0 : 0 < u := by omega
  have hBu : u ≤ B*u := by simpa using Nat.mul_le_mul_right u hB
  have hn : 1 < B*u := by omega
  refine ⟨B*u, by omega, hn, ?_, ?_⟩
  · have hp : (1 : ℚ) < ↑(B*u) := by exact_mod_cast hn
    have hs : 1 / ε < (↑(B*u) : ℚ)^2 := by
      apply hr.trans
      exact_mod_cast (show r < (B*u)^2 by nlinarith)
    rw [div_lt_iff₀ hε, mul_comm] at hs
    exact (div_lt_iff₀ (by positivity)).mpr hs
  · have hut : u.Coprime t := by
      unfold u
      rw [Nat.coprime_mul_right_add_left]
      simp
    have huu : u.Coprime (u+1) := by
      rw [add_comm, Nat.coprime_add_self_right]
      simp
    have hum : u.Coprime m := by
      unfold u
      rw [mul_assoc, Nat.coprime_mul_left_add_left]
      simp
    have hum' : u ≡ 1 [MOD m] := by
      unfold u
      rw [mul_assoc]
      exact Nat.ModEq.modulus_mul_add
    refine ⟨u^2, hum.pow_left 2, ?_, ⟨u, pow_two u⟩, t*(u+1), ((hut.mul_right huu).pow_left 2).symm, ?_⟩
    · simpa using hum'.pow 2
    push_cast
    field_simp
    unfold u
    push_cast
    ring

private theorem congruent_tail_terms {B m : ℕ} (hB : 0 < B) (hm : 0 < m)
    (c : ℕ) {ε : ℚ} (hε : 0 < ε) {A : Set ℕ} {k : ℕ} (ha : available A k) :
    ∃ y : ℚ, 0 ≤ y ∧ (0 < c → 0 < y) ∧ y < ε ∧
      tailCongr m ((c : ℚ) / (B : ℚ)^2 - y) ∧
      (greedyUnitFractionRem A y =ᶠ[atTop] 0) := by
  induction c generalizing ε A k m with
  | zero =>
    refine ⟨0, le_rfl, by simp, hε, ⟨1, by simp, Nat.ModEq.refl _, ⟨1, by simp⟩, 0, by simp⟩, ?_⟩
    exact Eventually.of_forall (fun i => by simp [greedyUnitFractionRem])
  | succ c ih =>
    obtain ⟨n, hkn, hn, hsmall, hc⟩ := large_congruent_root hB hm hε k
    have ha' : available A n := ⟨ha.1, fun i hi => ha.2 i (by omega)⟩
    have hnq : (1 : ℚ) < n := by exact_mod_cast hn
    have hgap : 1 / (n : ℚ)^2 < 1 / ((n : ℚ)-1)^2 :=
      one_div_lt_one_div_of_lt (sq_pos_of_pos (by linarith)) (by nlinarith)
    let δ := min ε (1 / ((n : ℚ)-1)^2) - 1 / (n : ℚ)^2
    have hδ : 0 < δ := sub_pos.mpr (lt_min hsmall hgap)
    obtain ⟨b, hb, hbm, hsq, a, hba, he⟩ := hc
    have hb0 : 0 < b := by
      by_contra! hh
      have hb' : b = 0 := by omega
      have ha' : a = 1 := by simpa [hb'] using hba
      simp [hb', ha'] at he
      exact (by positivity : (0 : ℚ) < m).ne he
    obtain ⟨z, hz, _, hzδ, hc', hstop⟩ := ih (show 0 < m*b by positivity) hδ (ha'.next (Nat.lt_succ_self n))
    have hbounds : 1 / (n : ℚ)^2 + z < min ε (1 / ((n : ℚ)-1)^2) := by
      rw [add_comm]
      exact lt_sub_iff_add_lt.mp hzδ
    obtain ⟨hlo, hhi⟩ := lt_min_iff.mp hbounds
    refine ⟨1/(n:ℚ)^2+z, by positivity, fun _ => by positivity, hlo, ?_, ?_⟩
    · convert tailCongr.add hb hbm hsq hba he hc' using 1
      push_cast
      ring
    · obtain ⟨N, hN⟩ := eventually_atTop.1 hstop
      refine eventually_atTop.2 ⟨N+1, fun i hi => ?_⟩
      obtain ⟨j,hj⟩ : ∃ j : ℕ, i = j+1 := ⟨i-1, by omega⟩
      rw [hj, (step ha' hn (le_add_of_nonneg_right hz) hhi).2, add_sub_cancel_left]
      exact hN j (by omega)

/-- Every positive target has a smaller positive terminating substitute
congruent to it modulo any given positive integer, allowing denominators coprime
to the modulus. The construction works after any finite set of square deletions. -/
theorem dense_tail {x : ℚ} (hx : 0 < x) (m : ℕ) (hm : 0 < m)
    {A : Set ℕ} {k : ℕ} (ha : available A k) :
    ∃ y : ℚ, 0 < y ∧ y < x ∧
      (∃ b : ℕ, b.Coprime m ∧ b ≡ 1 [MOD m] ∧ IsSquare b ∧
        ∃ a : ℕ, a.Coprime b ∧ (b:ℚ) * (x-y) = (m:ℚ) * a) ∧
      (greedyUnitFractionRem A y =ᶠ[atTop] 0) := by
  have hn : 0 < x.num := Rat.num_pos.mpr hx
  have hd := x.den_pos
  obtain ⟨y, _, hp, hl, hc, hs⟩ :=
    congruent_tail_terms hd hm (x.num.natAbs*x.den) hx ha
  have he : (↑(x.num.natAbs*x.den) : ℚ) / (x.den : ℚ)^2 = x := by
    have hw : (x.num.natAbs : ℚ) = x.num := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn.le]
    push_cast
    rw [hw]
    calc
      _ = (x.num : ℚ) / x.den := by field_simp
      _ = x := x.num_div_den
  rw [he] at hc
  exact ⟨y, hp (by positivity), hl, hc, hs⟩

/-- Under coprimality of the correction term, its denominator contributes
multiplicatively to the reduced denominator. This controls both coordinates. -/
theorem coord_congr {x y : ℚ} {m b a : ℕ} (h : x.den ∣ m) (hb : b.Coprime m)
    (h1 : b ≡ 1 [MOD m]) (ha : a.Coprime b) (he : (b:ℚ)*(x-y) = (m:ℚ)*a)
    (hb0 : 0 < b) : y.num ≡ x.num [ZMOD (m : ℤ)] ∧ y.den ≡ x.den [MOD m] ∧
      y.den = x.den * b := by
  have hd := x.den_pos
  have hdp : 0 < (x.den:ℤ) * b := by positivity
  have hdb : IsCoprime (x.den:ℤ) (b:ℤ) := (hb.symm.of_dvd_left h).isCoprime
  have hc : IsCoprime (x.num*b - (m:ℤ)*a*x.den) ((x.den:ℤ)*b) := by
    apply IsCoprime.mul_right
    · have hxd : IsCoprime x.num (x.den:ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced)
      simpa only [neg_mul, sub_eq_add_neg] using
        (hxd.mul_left hdb.symm).add_mul_right_left (-((m:ℤ)*a))
    · have hmb := ((hb.symm.isCoprime.mul_left ha.isCoprime).mul_left hdb).neg_left
      rw [sub_eq_add_neg, add_comm]
      exact hmb.add_mul_right_left x.num
  have hf : y = ((↑(x.num*b - (m:ℤ)*a*x.den) : ℚ) / (↑((x.den:ℤ)*b) : ℚ)) := by
    push_cast
    have hnum : (x.num:ℚ) = x * x.den := (div_eq_iff (by positivity)).mp x.num_div_den
    rw [hnum]
    field_simp
    linarith only [he]
  have h1' : (b:ℤ) ≡ 1 [ZMOD (m:ℤ)] := by simpa using Int.natCast_modEq_iff.mpr h1
  rw [hf]
  constructor
  · rw [Rat.num_div_eq_of_coprime hdp (Int.isCoprime_iff_nat_coprime.mp hc)]
    have hm : (m:ℤ)*a*x.den ≡ 0 [ZMOD (m:ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    simpa using (h1'.mul_left x.num).sub hm
  · have hden := Rat.den_div_eq_of_coprime hdp (Int.isCoprime_iff_nat_coprime.mp hc)
    constructor
    · rw [← Int.natCast_modEq_iff, hden]
      simpa using h1'.mul_left x.den
    · exact_mod_cast hden

private theorem buffer {x : ℚ} (hw : inWindow x) {N : ℕ}
    (hr : 0 < greedyUnitFractionRem sq x N) {ε : ℚ} (he : 0 < ε) :
    0 ≤ x ∧ ∃ δ : ℚ, 0 < δ ∧ δ < ε ∧ δ < greedyUnitFractionRem sq x N ∧
      ∀ y : ℚ, x-δ ≤ y → y ≤ x → inWindow y := by
  have h0 : 0 ≤ x := by
    have : 0 ≤ (x : ℝ) := by
      rcases hw with h | h
      · exact h.1
      · linarith [h.1]
    exact_mod_cast this
  have ha : available sq 0 := ⟨Set.Subset.rfl, fun i _ => ⟨i, pow_two i⟩⟩
  have hl := (stable_prefix ha h0 N).2.1
  obtain ⟨d, hd, hd'⟩ := exists_between (lt_min he hr)
  obtain ⟨hdε, hdr⟩ := lt_min_iff.mp hd'
  refine ⟨h0, ?_⟩
  rcases hw with hx|hx
  · refine ⟨d, hd, hdε, hdr, fun y hy h => Or.inl ⟨?_, ?_⟩⟩
    · exact_mod_cast show 0 ≤ y by linarith
    · exact lt_of_le_of_lt (Rat.cast_le.mpr h) hx.2
  have hx1 : 1 ≤ x := by exact_mod_cast hx.1
  have hne : 1 ≠ x := by
    intro eq
    subst x
    have heq : greedyUnitFractionRem sq 1 0 = 0 := greedyUnitFractionRem_sq_one
    cases N with
    | zero => linarith
    | succ i =>
      obtain ⟨C, _, _, htail⟩ := continuation (Set.Subset.rfl : sq ⊆ sq) (by norm_num : (0:ℚ) ≤ 1) 0
      rw [show i+1 = 0+1+i by omega, htail, heq] at hr
      simp [greedyUnitFractionRem] at hr
  have hx' : 0 < x-1 := sub_pos.mpr (hx1.lt_of_ne hne)
  refine ⟨min d (x-1), lt_min hd hx', lt_of_le_of_lt (min_le_left _ _) hdε,
    lt_of_le_of_lt (min_le_left _ _) hdr, fun y hy h => Or.inr ⟨?_, ?_⟩⟩
  · exact_mod_cast show 1 ≤ y by linarith [min_le_right d (x-1)]
  · exact lt_of_le_of_lt (Rat.cast_le.mpr h) hx.2

private theorem weak_approx {x ε : ℚ} (hw : inWindow x) (hx : 0 ≤ x) (he : 0 < ε)
    (m : ℕ) (hm : 0 < m) :
    ∃ y : ℚ, y ≤ x ∧ x-y < ε ∧ tailCongr m (x-y) ∧
      (greedyUnitFractionRem sq y =ᶠ[atTop] 0) := by
  by_cases ht : greedyUnitFractionRem sq x =ᶠ[atTop] 0
  · exact ⟨x, le_rfl, by simpa using he, ⟨1, by simp, rfl, ⟨1, rfl⟩, 0, by simp, by simp⟩, ht⟩
  obtain ⟨i, _, hi⟩ := small_remainder hw ε he 0
  have ha : available sq 0 := ⟨Set.Subset.rfl, fun j _ => ⟨j, pow_two j⟩⟩
  obtain ⟨_, _, C, k, hc, hu⟩ := stable_prefix ha hx i
  obtain ⟨v, hv, hv', hcon, hterm⟩ := dense_tail (rem_pos hx ht i) m hm hc
  let d := greedyUnitFractionRem sq x i - v
  have hd : 0 ≤ d := sub_nonneg.mpr hv'.le
  have hlt : d < greedyUnitFractionRem sq x i := sub_lt_self _ hv
  refine ⟨x-d, sub_le_self _ hd, by rw [sub_sub_cancel]; exact hlt.trans hi,
    by rw [sub_sub_cancel]; exact hcon, ?_⟩
  have hs := (hu d hd hlt.le).2
  have hed : greedyUnitFractionRem sq x i - d = v := sub_sub_cancel _ _
  obtain ⟨n, hn⟩ := eventually_atTop.mp hterm
  refine eventually_atTop.mpr ⟨i+1+n, fun j hj => ?_⟩
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j by omega)
  rw [hs, hed]
  exact hn _ (by omega)

private theorem approx_raw {x : ℚ} (hw : inWindow x) {N : ℕ}
    (hr : 0 < greedyUnitFractionRem sq x N) (ε : ℚ) (he : 0 < ε)
    (m : ℕ) (hm : 0 < m) :
    ∃ y : ℚ, inWindow y ∧ 0 < y ∧ y < x ∧ x-y < ε ∧
      0 < greedyUnitFractionRem sq y N ∧ tailCongr m (x-y) ∧
      (∀ i : ℕ, i ≤ N → y - greedyUnitFractionRem sq y i =
        x - greedyUnitFractionRem sq x i) ∧
      (greedyUnitFractionRem sq y =ᶠ[atTop] 0) := by
  obtain ⟨hx, δ, hδ, hδε, hδr, hwin⟩ := buffer hw hr he
  have ha : available sq 0 := ⟨Set.Subset.rfl, fun j _ => ⟨j, pow_two j⟩⟩
  obtain ⟨_, hl, _, _, _, hu⟩ := stable_prefix ha hx N
  obtain ⟨k,hk⟩ := exists_nat_gt ((m:ℚ)/(δ/2))
  let c := 1 + k*m
  let b := c^2
  have hc : c.Coprime m := (Nat.coprime_add_mul_right_left _ _ _).mpr (Nat.coprime_one_left _)
  have hb : b.Coprime m := hc.pow_left 2
  have hb0 : 0 < (b:ℚ) := by unfold b c; positivity
  let d := (m:ℚ)/b
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < δ/2 := by
    apply (div_lt_iff₀ hb0).mpr
    have hkb : (k:ℚ) ≤ b := by
      exact_mod_cast show k ≤ b by
        have := Nat.mul_le_mul_left k (show 1 ≤ m from hm)
        have hkc : k < c := by unfold c; omega
        unfold b
        nlinarith
    have hs := (div_lt_iff₀ (show 0 < δ/2 by positivity)).mp hk
    nlinarith
  obtain ⟨y, hy, hy', hcon, ht⟩ := weak_approx (hwin (x-d) (by linarith) (by linarith))
    (by linarith) (show 0 < δ/2 by positivity) (m*b) (by unfold b c; positivity)
  refine ⟨y, hwin y (by linarith) (by linarith), by linarith, by linarith, by linarith,
    ?_, ?_, ?_, ht⟩
  · have heq := (hu (x-y) (by linarith) (by linarith)).1 N le_rfl
    rw [sub_sub_cancel] at heq
    linarith
  · have hc' : c ≡ 1 [MOD m] := by unfold c; rw [Nat.ModEq, Nat.add_mul_mod_self_right]
    have hb' : b ≡ 1 [MOD m] := by simpa [b, pow_two] using hc'.mul hc'
    have hbd : (b:ℚ)*d = (m:ℚ)*(↑(1:ℕ):ℚ) := by unfold d; rw [Nat.cast_one]; field_simp
    rw [show x-y = d+(x-d-y) by ring]
    exact tailCongr.add hb hb' ⟨c, pow_two c⟩ (Nat.coprime_one_left b) hbd hcon
  · intro i hi
    have heq := (hu (x-y) (by linarith) (by linarith)).1 i hi
    rw [sub_sub_cancel] at heq
    linarith

/-- Arbitrarily close terminating inputs with the same finite choices.
The reduced numerators and denominators, both of the inputs and of all the
specified remainders, agree modulo any prescribed positive integer.
All those denominators are multiplied by the same positive square. -/
theorem terminating_approximants {x : ℚ} (hw : inWindow x) {N : ℕ}
    (hr : 0 < greedyUnitFractionRem sq x N) (ε : ℚ) (he : 0 < ε)
    (m : ℕ) (hm : 0 < m) :
    ∃ (y : ℚ) (b : ℕ), inWindow y ∧ 0 < y ∧ y < x ∧ x-y < ε ∧
      0 < greedyUnitFractionRem sq y N ∧ 0 < b ∧ IsSquare b ∧
      y.num ≡ x.num [ZMOD (m : ℤ)] ∧ y.den ≡ x.den [MOD m] ∧ y.den = x.den * b ∧
      (∀ i : ℕ, i ≤ N →
        y - greedyUnitFractionRem sq y i = x - greedyUnitFractionRem sq x i ∧
        (greedyUnitFractionRem sq y i).num ≡ (greedyUnitFractionRem sq x i).num [ZMOD (m : ℤ)] ∧
        (greedyUnitFractionRem sq y i).den ≡ (greedyUnitFractionRem sq x i).den [MOD m] ∧
        (greedyUnitFractionRem sq y i).den = (greedyUnitFractionRem sq x i).den * b) ∧
      (greedyUnitFractionRem sq y =ᶠ[atTop] 0) := by
  let f := fun i => (greedyUnitFractionRem sq x i).den
  let P := ∏ i ∈ Finset.range (N+1), f i
  let M := m * x.den * P
  have hp : 0 < P := Finset.prod_pos fun i _ => Rat.den_pos _
  have hx := x.den_pos
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨y, hw', hy, hyx, he', hpos, ⟨b,hb,hb1,hsq,a,ha,ha'⟩, hs, ht⟩ := approx_raw hw hr ε he M hM
  have hb0 : 0 < b := by
    by_contra! h
    have : b = 0 := by omega
    subst b
    have : a = 1 := by simpa using ha
    rw [this] at ha'
    have hM' : 0 < (M:ℚ) := by exact_mod_cast hM
    simp at ha'
    exact hM'.ne ha'
  have hdiv : m ∣ M := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hcoord (p q : ℚ) (hd : p.den ∣ M) (heq : p-q = x-y) :
      q.num ≡ p.num [ZMOD (m:ℤ)] ∧ q.den ≡ p.den [MOD m] ∧ q.den = p.den * b := by
    obtain ⟨h1,h2,h3⟩ := coord_congr (y := q) hd hb hb1 ha (by rw [heq]; exact ha') hb0
    exact ⟨h1.of_dvd (by exact_mod_cast hdiv), h2.of_dvd hdiv,h3⟩
  obtain ⟨hn,hd,hbden⟩ := hcoord x y (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) rfl
  refine ⟨y, b, hw', hy, hyx, he', hpos, hb0, hsq, hn, hd, hbden, fun i hi => ⟨hs i hi, ?_⟩, ht⟩
  have hfi : f i ∣ P := Finset.dvd_prod_of_mem f (Finset.mem_range.mpr (by omega))
  exact hcoord _ _ (dvd_mul_of_dvd_right hfi _) (by linarith [hs i hi])

/- The first departure from unit fractions

For n = 4a+1 the first three roots at 1/(n²−1) are n, n² and n³−2a.
The last root is (2a+1)(32a²+8a+1). The factor 2a+1 cancels
from the new remainder, but none of the remaining numerator cancels.
-/

def jumpNum (a : ℕ) := 32 * a^2 + 10 * a + 1

def jumpDen (a : ℕ) :=
  8 * a * (2*a+1)^2 * (4*a+1)^4 * (32*a^2+8*a+1)^2

private theorem coprime_jump (a : ℕ) : (jumpNum a).Coprime (jumpDen a) := by
  have h : (jumpNum a).Coprime (2*a) := by
    rw [show jumpNum a = 1 + (16*a+5)*(2*a) by unfold jumpNum; ring,
      Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have h2 : (jumpNum a).Coprime 2 := h.of_dvd_right (dvd_mul_right _ _)
  have ha : (jumpNum a).Coprime a := h.of_dvd_right (dvd_mul_left _ _)
  have hw : (jumpNum a).Coprime (2*a+1) := by
    rw [← Nat.coprime_add_mul_right_left _ _ 3,
      show jumpNum a + 3 * (2*a+1) = 4 + 16*a * (2*a+1) by unfold jumpNum; ring,
      Nat.coprime_add_mul_right_left]
    exact (show Nat.Coprime 2 (2*a+1) from
      (Nat.coprime_two_right.mpr ⟨a, rfl⟩).symm).pow_left 2
  have hn : (jumpNum a).Coprime (4*a+1) := by
    apply Nat.Coprime.of_dvd_left (dvd_mul_left (jumpNum a) 2)
    rw [show 2 * jumpNum a = 1 + (16*a+1)*(4*a+1) by unfold jumpNum; ring,
      Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have hj : (jumpNum a).Coprime (32*a^2+8*a+1) := by
    apply Nat.Coprime.of_dvd_right (dvd_mul_left (32*a^2+8*a+1) (16*a+5))
    rw [show (16*a+5)*(32*a^2+8*a+1) = 1 + (16*a+4)*jumpNum a by unfold jumpNum; ring,
      Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right _
  exact ((((h2.pow_right 3).mul_right ha).mul_right (hw.pow_right 2)).mul_right
    (hn.pow_right 4)).mul_right (hj.pow_right 2)

private theorem exact_num {a : ℕ} (ha : 0 < a) :
    ((jumpNum a : ℚ) / (jumpDen a : ℚ)).num = (jumpNum a : ℤ) := by
  have hd : 0 < (jumpDen a : ℤ) := by unfold jumpDen; positivity
  simpa using Rat.num_div_eq_of_coprime (a := (jumpNum a : ℤ)) hd
    (by simpa using coprime_jump a)

private theorem third_step {A : Set ℕ} {a : ℕ} (ha : 0 < a)
    (hav : available A ((4*a+1)^2+1)) :
    greedyUnitFractionRem A (1 / ((4*(a : ℚ)+1)^4*((4*(a : ℚ)+1)^2-1))) 0 =
      (jumpNum a : ℚ) / (jumpDen a : ℚ) := by
  let j := (2*a+1)*(32*a^2+8*a+1)
  have hj : (4*a+1)^2 < j := by
    unfold j
    nlinarith [show 0 < a^3 by positivity]
  have ha' : 0 < (a : ℚ) := by exact_mod_cast ha
  have hj' : 1 < (j : ℚ) := by exact_mod_cast show 1 < j by nlinarith
  have hu : 0 < (4*(a : ℚ)+1)^2-1 := by nlinarith
  have h1 : (4*(a : ℚ)+1)^4*((4*(a : ℚ)+1)^2-1) < (j : ℚ)^2 := by
    rw [← sub_pos]
    unfold j
    push_cast
    ring_nf
    positivity
  have h2 : ((j : ℚ)-1)^2 < (4*(a : ℚ)+1)^4*((4*(a : ℚ)+1)^2-1) := by
    rw [← sub_pos]
    unfold j
    push_cast
    ring_nf
    positivity
  have hjA : available A j := ⟨hav.1, fun i hi => hav.2 i (by omega)⟩
  rw [(step hjA (by nlinarith)
    (one_div_le_one_div_of_le (by positivity) h1.le)
    (one_div_lt_one_div_of_lt (by positivity) h2)).1]
  unfold j jumpNum jumpDen
  push_cast
  field_simp
  ring

/-- The exact transition out of the unit fractions, with no assumptions on the
roots already removed below n. The index 0 denotes the first subtraction. -/
theorem departure {n : ℕ} {A : Set ℕ} (hn : 9 ≤ n) (hn4 : n % 4 = 1)
    (ha : available A n) :
    (∀ i : ℕ, i < 2 → ∃ q : ℕ, 0 < q ∧
      greedyUnitFractionRem A (1 / ((n : ℚ)^2-1)) i = 1 / (q : ℚ)) ∧
    2 * (greedyUnitFractionRem A (1 / ((n : ℚ)^2-1)) 2).num =
      4 * (n : ℤ)^2 - 3 * n + 1 ∧
    (∃ a : ℕ, 0 < a ∧ n = 4*a+1 ∧
      greedyUnitFractionRem A (1 / ((n : ℚ)^2-1)) 2 = (jumpNum a : ℚ) / (jumpDen a : ℚ)) := by
  have hn' : 9 ≤ (n : ℚ) := by exact_mod_cast hn
  have hn1 : 1 < (n : ℚ) := by linarith
  have hn2 : 1 < (n : ℚ)^2 := by nlinarith
  have hp : 0 < (n : ℚ)^2-1 := by linarith
  have hg : (n : ℚ)^2 - 1 = (↑(n^2-1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by nlinarith : 1 ≤ n^2)]
    push_cast
    rfl
  obtain ⟨h0,hstep⟩ := step ha (by omega)
    (one_div_le_one_div_of_le hp (by linarith))
    (one_div_lt_one_div_of_lt (by positivity) (by nlinarith))
  have e0 : 1 / ((n : ℚ)^2-1) - 1 / (n : ℚ)^2 =
      1 / ((n : ℚ)^2*((n : ℚ)^2-1)) := by field_simp; ring
  rw [e0] at h0
  simp only [e0] at hstep
  have hb := ha.next (show n < n^2 by nlinarith)
  have h1 : (n : ℚ)^2*((n : ℚ)^2-1) ≤ (↑(n^2) : ℚ)^2 := by
    push_cast
    nlinarith
  have h2 : ((↑(n^2) : ℚ)-1)^2 < (n : ℚ)^2*((n : ℚ)^2-1) := by
    push_cast
    nlinarith
  have h3 : 1 < (↑(n^2) : ℚ) := by push_cast; exact hn2
  obtain ⟨h1',hstep'⟩ := step hb (by nlinarith)
    (one_div_le_one_div_of_le (by positivity) h1)
    (one_div_lt_one_div_of_lt (by positivity) h2)
  have e1 : 1 / ((n : ℚ)^2*((n : ℚ)^2-1)) - 1 / (↑(n^2) : ℚ)^2 =
      1 / ((n : ℚ)^4*((n : ℚ)^2-1)) := by
    push_cast
    field_simp
    ring
  rw [e1] at h1'
  simp only [e1] at hstep'
  constructor
  · intro i hi
    have hnn : 0 < n^2-1 := Nat.sub_pos_of_lt (by nlinarith)
    interval_cases i
    · refine ⟨n^2*(n^2-1), by positivity, ?_⟩
      rw [h0, hg, Nat.cast_mul, Nat.cast_pow]
    · refine ⟨n^4*(n^2-1), by positivity, ?_⟩
      rw [hstep 0, h1', hg, Nat.cast_mul, Nat.cast_pow]
  · rw [hstep 1, hstep' 0]
    obtain ⟨a, ha', rfl⟩ : ∃ a : ℕ, 0 < a ∧ n = 4*a+1 := ⟨n/4, by omega, by omega⟩
    have ht := third_step ha' (hb.next (Nat.lt_succ_self _))
    push_cast
    rw [ht]
    refine ⟨?_, a, ha', rfl, rfl⟩
    rw [exact_num ha']
    unfold jumpNum
    push_cast
    ring

/- Repeated doubling of a Pell parameter

For u < 2v the first root at 1/(u²(v²−1)) is uv. With u even the
next state has the same form with parameters u/2 and 2v²−1. -/

private theorem unit_step {A : Set ℕ} {u v : ℕ}
    (hu : 0 < u) (hv : 1 < v) (huv : u < 2*v) (ha : available A (u*v)) :
    (greedyUnitFractionRem A (1 / ((u : ℚ)^2 * (v^2-1))) 0 =
      1 / (((u*v : ℕ) : ℚ)^2 * (v^2-1))) ∧
    (∀ t : ℕ, greedyUnitFractionRem A (1 / ((u : ℚ)^2 * (v^2-1))) (t+1) =
      greedyUnitFractionRem (A \ {(u*v)^2}) (1 / (((u*v : ℕ) : ℚ)^2 * (v^2-1))) t) := by
  have hk : 1 < u*v := by nlinarith
  have hkr : 1 < ((u*v : ℕ) : ℚ) := by exact_mod_cast hk
  have hur : 1 ≤ (u : ℚ) := by exact_mod_cast hu
  have hvr : 1 < (v : ℚ) := by exact_mod_cast hv
  have huvr : (u : ℚ)^2 + 1 < 2 * u * v := by
    have hi : u^2 + 1 < 2 * u * v := by
      by_cases h : u = 1
      · subst u
        nlinarith
      · nlinarith [Nat.mul_le_mul_left u huv]
    exact_mod_cast hi
  have hpos : 0 < (v : ℚ)^2-1 := by nlinarith
  have hlo : 1 / ((u*v : ℕ) : ℚ)^2 ≤ 1 / ((u : ℚ)^2 * (v^2-1)) := by
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    nlinarith [sq_nonneg (u : ℚ)]
  have hhi : 1 / ((u : ℚ)^2 * (v^2-1)) < 1 / (((u*v : ℕ) : ℚ)-1)^2 := by
    apply one_div_lt_one_div_of_lt (by exact pow_pos (sub_pos.mpr hkr) _)
    push_cast
    nlinarith
  have hs := step ha hk hlo hhi
  have heq : 1 / ((u : ℚ)^2 * (v^2-1)) - 1 / ((u*v : ℕ) : ℚ)^2 =
      1 / (((u*v : ℕ) : ℚ)^2 * (v^2-1)) := by
    push_cast
    field_simp
    ring
  rw [heq] at hs
  exact hs

private theorem odd_sq_mod_eight (v : ℕ) (ho : v % 2 = 1) : v^2 % 8 = 1 := by
  rw [Nat.pow_mod]
  have hm : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
  rcases hm with h | h | h | h <;> rw [h]

private theorem fast_rec (a v : ℕ) (A : Set ℕ)
    (hv : 1 < v) (huv : 2^a < 2*v) (ha : available A (2^a*v)) :
    ∃ (n : ℕ) (B : Set ℕ), v ≤ n ∧ v^(2^a) ≤ n ∧ (1 ≤ a → v^2 ≤ n) ∧
      (a = 0 → v = n) ∧ (1 ≤ a → (v % 2 = 1 ∨ 2 ≤ a) → n % 16 = 1) ∧
      (∃ z : ℕ, 0 < z ∧ n^2 = (v^2-1)*z^2 + 1) ∧ available B n ∧
      (∀ i : ℕ, i < a → ∃ q : ℕ, 0 < q ∧
        greedyUnitFractionRem A (1 / (((2^a : ℕ) : ℚ)^2 * (v^2-1))) i = 1 / (q : ℚ)) ∧
      (∀ t : ℕ, greedyUnitFractionRem A (1 / (((2^a : ℕ) : ℚ)^2 * (v^2-1))) (a+t) =
        greedyUnitFractionRem B (1 / ((n : ℚ)^2-1)) t) := by
  induction a generalizing v A with
  | zero =>
    refine ⟨v, A, le_rfl, by simp, by omega, by omega, by omega, ?_, by simpa using ha, ?_, ?_⟩
    · refine ⟨1, by decide, ?_⟩
      have : 1 < v^2 := by nlinarith
      simp only [one_pow, mul_one]
      omega
    · intro i hi
      omega
    · simp
  | succ a ih =>
    let w := 2*v^2-1
    let B := A \ {(2^(a+1)*v)^2}
    have hw : w + 1 = 2*v^2 := by
      have : 1 < v^2 := by nlinarith
      unfold w
      omega
    have hwv : v^2 ≤ w := by nlinarith
    have hwgt : 2*v < w := by nlinarith
    have ha' : 2^a < 2*w := by rw [pow_succ] at huv; omega
    have hB : available B (2^a*w) := by
      apply ha.next
      rw [pow_succ, mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hwgt (by positivity)
    obtain ⟨n, C, hn, hgrow, _, hn0, hn16, ⟨z, hz, he⟩, hC, hp, hs⟩ := ih w B (by omega) ha' hB
    have hs' := unit_step (by positivity) hv huv ha
    have hwr : (w : ℚ) + 1 = 2 * (v : ℚ)^2 := by exact_mod_cast hw
    have heq : ((2^(a+1)*v : ℕ) : ℚ)^2 * ((v : ℚ)^2-1) =
        ((2^a : ℕ) : ℚ)^2 * ((w : ℚ)^2-1) := by
      push_cast
      rw [show (w : ℚ) = 2 * (v : ℚ)^2 - 1 by linarith, pow_succ]
      ring
    rw [heq] at hs'
    refine ⟨n, C, by omega, ?_, fun _ => hwv.trans hn, ?_, ?_, ?_, hC, ?_, ?_⟩
    · rw [pow_succ', pow_mul]
      exact (Nat.pow_le_pow_left hwv (2^a)).trans hgrow
    · omega
    · intro _ h
      by_cases hx : 1 ≤ a
      · exact hn16 hx (Or.inl (by omega))
      · have hzero : a = 0 := by omega
        have ho : v % 2 = 1 := by omega
        have hvo := odd_sq_mod_eight v ho
        have hnw := hn0 hzero
        omega
    · refine ⟨2*v*z, by positivity, ?_⟩
      have hv2 : 1 < v^2 := by nlinarith
      have hd : w^2 - 1 = (v^2 - 1)*(2*v)^2 := by
        calc
          w^2 - 1 = (w+1)*(w-1) := by rw [← Nat.sq_sub_sq]
          _ = (2*v^2)*(2*(v^2-1)) := by rw [hw, show w-1=2*(v^2-1) by omega]
          _ = (v^2 - 1)*(2*v)^2 := by ring
      rw [he, hd]
      ring
    · rintro (_|i) hi
      · have hws : 1 < w^2 := by nlinarith
        refine ⟨(2^a)^2*(w^2-1), Nat.mul_pos (by positivity) (by omega), ?_⟩
        rw [hs'.1]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hws.le, Nat.cast_one]
      · rw [hs'.2]
        exact hp i (by omega)
    · intro t
      rw [Nat.succ_add, hs'.2]
      exact hs t

/-- On inputs `1 / (4^L - 1)`, the first `L+1` remainders are positive unit fractions.
The resulting state has the same shape as the input, with a new parameter congruent
to one modulo sixteen. -/
theorem fast_prefix (L : ℕ) (hL : 2 ≤ L) :
    ∃ (n : ℕ) (A : Set ℕ), 9 ≤ n ∧ n % 4 = 1 ∧ 4^L ≤ n ∧ 2^(L*2^L) ≤ n ∧
      n % 16 = 1 ∧ (∃ z : ℕ, 0 < z ∧ n^2 = (4^L-1) * z^2 + 1) ∧ available A n ∧
      (∀ i : ℕ, i < L+1 → ∃ q : ℕ, 0 < q ∧
        greedyUnitFractionRem sq (1 / (4^L - 1)) i = 1 / (q : ℚ)) ∧
      (∀ t : ℕ, greedyUnitFractionRem sq (1 / (4^L - 1)) (L+1+t) =
        greedyUnitFractionRem A (1 / ((n : ℚ)^2-1)) t) := by
  let k := 2^L
  have hk : 4 ≤ k := Nat.pow_le_pow_right (by decide : 0 < 2) hL
  have hk' : k^2 = 4^L := by
    unfold k
    rw [← pow_mul, mul_comm, pow_mul]
    rfl
  have hsq : available sq (1*k) := by
    refine ⟨Set.Subset.rfl, fun i _ => ⟨i, by rw [pow_two]⟩⟩
  have hs := unit_step (by decide : 0 < 1) (by omega : 1 < k) (by omega) hsq
  simp only [one_mul, Nat.cast_one, one_pow] at hs
  have hB : available (sq \ {k^2}) (2^L*k) := by
    rw [one_mul] at hsq
    apply hsq.next
    change k < k*k
    nlinarith
  obtain ⟨n, A, _, hgrow, hbig, _, hmod, hz, ha, hp, ht⟩ :=
    fast_rec L k _ (by omega) (by unfold k at *; omega) hB
  have hkn : k^2 ≤ n := hbig (by omega)
  have heq : (k : ℚ)^2 = 4^L := by exact_mod_cast hk'
  have hn := hmod (by omega) (Or.inr hL)
  rw [hk'] at hz
  refine ⟨n, A, by nlinarith, by omega, by omega, ?_, hn, hz, ha, ?_, ?_⟩
  · rw [pow_mul]
    exact hgrow
  · rintro (_|i) hi
    · have hks : 1 < k^2 := by nlinarith
      refine ⟨k^2*(k^2-1), Nat.mul_pos (by positivity) (by omega), ?_⟩
      rw [← heq, hs.1]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hks.le, Nat.cast_one]
    · rw [← heq, hs.2]
      exact hp i (by omega)
  · intro t
    rw [← heq, Nat.succ_add, hs.2]
    exact ht t

private theorem pell_large (L : ℕ) : ∃ p q : ℕ,
    9 ≤ p ∧ 0 < q ∧ p % 4 = 1 ∧ p^2 = 20 * q^2 + 1 ∧ 2^L < 2 * p ∧ p ≤ 9 * 2^L := by
  induction L with
  | zero => exact ⟨9, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
  | succ L ih =>
    obtain ⟨p, q, hp, hq, ho, he, hlow, hhigh⟩ := ih
    rw [pow_succ]
    by_cases h : 2^L < p
    · exact ⟨p, q, hp, hq, ho, he, by omega, by omega⟩
    have hq' : 40 * q < 9 * p := by
      nlinarith
    have he' : (9*p + 40*q)^2 = 20 * (2*p + 9*q)^2 + 1 := by
      nlinarith
    exact ⟨9*p + 40*q, 2*p + 9*q, by omega, by omega, by omega, he', by omega, by omega⟩

/-- Arbitrarily long greedy prefixes for inputs expressible with two reciprocal squares. -/
theorem pell_prefix_bounded (L : ℕ) : ∃ (m n : ℕ) (A : Set ℕ),
    0 < m ∧ 20 * m^2 < 81 * 16^L ∧ 9 ≤ n ∧ n % 4 = 1 ∧ available A n ∧
    (1 / (20 * (m : ℚ)^2) = 1 / (5 * (m : ℚ))^2 + 1 / (10 * (m : ℚ))^2) ∧
    (∀ i : ℕ, i < L → ∃ q : ℕ, 0 < q ∧
      greedyUnitFractionRem sq (1 / (20 * (m : ℚ)^2)) i = 1 / (q : ℚ)) ∧
    (∀ t : ℕ, greedyUnitFractionRem sq (1 / (20 * (m : ℚ)^2)) (L+t) =
      greedyUnitFractionRem A (1 / ((n : ℚ)^2-1)) t) := by
  obtain ⟨p, q, hp, hq, ho, he, hs, hsize⟩ := pell_large L
  have ha : available sq (2^L * p) :=
    ⟨Set.Subset.rfl, fun j _ => ⟨j, pow_two j⟩⟩
  obtain ⟨n, A, hn', _, _, hn0, hn16, _, hA, hpre, htail⟩ :=
    fast_rec L p _ (by omega) hs ha
  have hn : 9 ≤ n := hp.trans hn'
  have hn4 : n % 4 = 1 := by
    by_cases hl : L = 0
    · rw [← hn0 hl]
      exact ho
    have := hn16 (by omega) (Or.inl (by omega))
    omega
  have hden : ((2^L : ℕ) : ℚ)^2 * ((p : ℚ)^2-1) =
      20 * (↑(2^L * q) : ℚ)^2 := by
    have heq : (p : ℚ)^2 = 20 * (q : ℚ)^2 + 1 := by exact_mod_cast he
    push_cast
    rw [heq]
    ring
  rw [hden] at hpre htail
  have hbound : 20 * (2^L * q)^2 < 81 * 16^L := by
    calc
      20 * (2^L * q)^2 = (2^L)^2 * (20 * q^2) := by ring
      _ < (2^L)^2 * (9 * 2^L)^2 := by
        exact Nat.mul_lt_mul_of_pos_left (by nlinarith [Nat.pow_le_pow_left hsize 2]) (by positivity)
      _ = 81 * 16^L := by
        rw [show 16 = 2^4 by decide, pow_right_comm 2 4 L]
        ring
  refine ⟨2^L * q, n, A, by positivity, hbound, hn, hn4, hA, ?_, hpre, htail⟩
  have hpos : 0 < (↑(2^L * q) : ℚ) := by positivity
  field_simp
  ring

private theorem small_mem {x : ℚ} (h : 0 ≤ x) (hx : x ≤ 1/2) : inWindow x := by
  have he : (x : ℝ) ≤ (↑((1:ℚ)/2) : ℝ) := Rat.cast_le.mpr hx
  push_cast at he
  exact Or.inl ⟨by exact_mod_cast h, by nlinarith [Real.pi_gt_three]⟩

private theorem join_prefix {x : ℚ} {L n : ℕ} {A : Set ℕ} (hn : 9 ≤ n)
    (hn4 : n % 4 = 1) (ha : available A n)
    (hp : ∀ i : ℕ, i < L → ∃ q : ℕ, 0 < q ∧ greedyUnitFractionRem sq x i = 1 / (q : ℚ))
    (ht : ∀ t : ℕ, greedyUnitFractionRem sq x (L+t) =
      greedyUnitFractionRem A (1 / ((n : ℚ)^2-1)) t) :
    (∀ i : ℕ, i < L+2 → ∃ q : ℕ, 0 < q ∧ greedyUnitFractionRem sq x i = 1 / (q : ℚ)) ∧
    2 * (greedyUnitFractionRem sq x (L+2)).num = 4 * (n : ℤ)^2 - 3 * n + 1 := by
  obtain ⟨hpre, hnum, _⟩ := departure hn hn4 ha
  refine ⟨fun i hi => ?_, by rw [ht]; exact hnum⟩
  by_cases h : i < L
  · exact hp i h
  · rw [show i = L + (i-L) by omega, ht]
    exact hpre _ (by omega)

/-- Even for inputs with a two-term representation, the first departure from
unit fractions can occur at any prescribed index ≥ 2. Its numerator is explicit. -/
theorem two_square_departure (L : ℕ) : ∃ m n : ℕ,
    0 < m ∧ 20*m^2 < 81*16^L ∧ 9 ≤ n ∧ inWindow (1 / (20 * (m : ℚ)^2)) ∧
    (1 / (20 * (m : ℚ)^2) = 1 / (5 * (m : ℚ))^2 + 1 / (10 * (m : ℚ))^2) ∧
    (∀ i : ℕ, i < L+2 → ∃ q : ℕ, 0 < q ∧
      greedyUnitFractionRem sq (1 / (20 * (m : ℚ)^2)) i = 1 / (q : ℚ)) ∧
    2 * (greedyUnitFractionRem sq (1 / (20 * (m : ℚ)^2)) (L+2)).num =
      4 * (n : ℤ)^2 - 3 * n + 1 := by
  obtain ⟨m, n, A, hm, hsize, hn, hn4, ha, he, hp, ht⟩ := pell_prefix_bounded L
  refine ⟨m, n, hm, hsize, hn, small_mem (by positivity) ?_, he, join_prefix hn hn4 ha hp ht⟩
  have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast hm
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

private theorem sq_four (a : ℤ) : a^2 % 4 = a % 2 := by
  rw [pow_two, Int.mul_emod]
  have : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> norm_num <;> omega

private theorem sq_eight (a : ℤ) (ha : a % 2 = 1) : a^2 % 8 = 1 := by
  rw [pow_two, Int.mul_emod]
  have : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> decide

private theorem not_three_int (c : ℤ) (hc : c % 8 = 7) (x y z t : ℤ)
    (ht : t ≠ 0) (he : c*t^2 = x^2+y^2+z^2) : False := by
  have h4 : c*t^2 % 4 = (3 * (t % 2)) % 4 := by
    rw [Int.mul_emod, sq_four, show c % 4 = 3 by omega]
  have hx := sq_four x
  have hy := sq_four y
  have hz := sq_four z
  have hsum : 3 * (t % 2) = (x % 2 + y % 2) + z % 2 := by
    rw [he, Int.add_emod, Int.add_emod (x^2), hx, hy, hz] at h4
    have hxy : (x%2 + y%2) % 4 = x%2 + y%2 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have hxyz : (x%2 + y%2 + z%2) % 4 = x%2 + y%2 + z%2 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have ht3 : (3 * (t%2)) % 4 = 3 * (t%2) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hxy, hxyz, ht3] at h4
    exact h4.symm
  have hh : x % 2 = t % 2 ∧ y % 2 = t % 2 ∧ z % 2 = t % 2 := by omega
  by_cases h : t % 2 = 0
  · have ht' : 2*(t/2) = t := by omega
    have hx' : 2*(x/2) = x := by omega
    have hy' : 2*(y/2) = y := by omega
    have hz' : 2*(z/2) = z := by omega
    apply not_three_int c hc (x/2) (y/2) (z/2) (t/2) (by omega)
    rw [← ht', ← hx', ← hy', ← hz'] at he
    linarith only [he]
  · have h8 : c*t^2 % 8 = 7 := by
      rw [Int.mul_emod, hc, sq_eight t (by omega)]
      decide
    have hx' := sq_eight x (by omega)
    have hy' := sq_eight y (by omega)
    have hz' := sq_eight z (by omega)
    omega
termination_by t.natAbs
decreasing_by omega

/-- Clearing denominators and descending by two rules out a sum of three rational squares. -/
theorem not_three_sq (c : ℕ) (hc : c % 8 = 7) (x y z t : ℚ) (ht : t ≠ 0) :
    (c : ℚ) * t^2 ≠ x^2 + y^2 + z^2 := by
  intro he
  let u := x/t
  let v := y/t
  let w := z/t
  have eh : (c : ℚ) = u^2 + v^2 + w^2 := by
    unfold u v w
    field_simp
    exact he
  have hu := u.den_pos
  have hv := v.den_pos
  have hw := w.den_pos
  refine not_three_int c (by exact_mod_cast hc)
    (u.num * v.den * w.den) (v.num * u.den * w.den) (w.num * u.den * v.den)
    ((u.den : ℤ) * v.den * w.den) (by positivity) ?_
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [← u.num_div_den, ← v.num_div_den, ← w.num_div_den] at eh
  field_simp at eh
  linarith only [eh]

private theorem obstruction {s n z : ℕ} (hs : s % 8 = 7) (hz : 0 < z)
    (hn : n % 16 = 1) (he : n^2 = s*z^2 + 1)
    {a : ℕ} (ha : 0 < a) (hn' : n = 4*a+1) (u v w : ℚ) :
    (jumpNum a : ℚ) / (jumpDen a : ℚ) ≠ u^2+v^2+w^2 := by
  have hs0 : 0 < s := by omega
  have hb : jumpNum a % 8 = 1 := by unfold jumpNum; omega
  have hc : (jumpNum a * (2*a+1) * s) % 8 = 7 := by
    rw [Nat.mul_mod, Nat.mul_mod (jumpNum a), hb, show (2*a+1)%8 = 1 by omega, hs]
  have heq : (s : ℚ) * z^2 = 8 * (a : ℚ) * (2*a+1) := by
    have : s*z^2 = 8*a*(2*a+1) := by rw [hn'] at he; nlinarith
    exact_mod_cast this
  let t : ℚ := 1 / ((s : ℚ) * z * (4*a+1)^2 * (2*a+1) * (32*a^2+8*a+1))
  have ht : 0 < t := by unfold t; positivity
  have he' : (jumpNum a : ℚ) / (jumpDen a : ℚ) = (↑(jumpNum a * (2*a+1) * s) : ℚ) * t^2 := by
    unfold jumpDen t
    push_cast
    field_simp
    linear_combination (jumpNum a : ℚ) * heq
  rw [he']
  exact not_three_sq _ hc _ _ _ _ ht.ne'

/-- For the explicit inputs 1/(4^L−1), the reduced numerator jumps from one
to more than 2^(2 L 2^L). The new remainder cannot be a sum of three rational
squares, so even the next three subtractions cannot finish the expansion. -/
theorem fast_departure (L : ℕ) (hL : 2 ≤ L) :
    let x : ℚ := 1 / (4 ^ L - 1)
    inWindow x ∧
    (∀ i : ℕ, i < L+3 → ∃ q : ℕ, 0 < q ∧ greedyUnitFractionRem sq x i = 1 / (q : ℚ)) ∧
    (2:ℤ)^(2*L*2^L) < (greedyUnitFractionRem sq x (L+3)).num ∧
    (∀ u v w : ℚ, greedyUnitFractionRem sq x (L+3) ≠ u^2+v^2+w^2) ∧
    (∀ i : ℕ, i ≤ L+6 → greedyUnitFractionRem sq x i ≠ 0) := by
  intro x
  obtain ⟨n, A, hn, hn4, _, hbig, hn16, ⟨z,hz,he⟩, ha, hp, ht⟩ := fast_prefix L hL
  have hs : (4^L-1) % 8 = 7 := by
    obtain ⟨b,hb⟩ : ∃ b : ℕ, L = b+2 := ⟨L-2, by omega⟩
    have hpos : 0 < (4:ℕ)^b := by positivity
    rw [hb, pow_add, show (4:ℕ)^2 = 16 by decide]
    omega
  have hpow : 16 ≤ (4:ℚ)^L := by
    exact_mod_cast show 16 ≤ (4:ℕ)^L from Nat.pow_le_pow_right (by decide : 0 < 4) hL
  have hx : 0 < x := by
    unfold x
    exact one_div_pos.mpr (by linarith)
  have hx' : x ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨hunit,hnum⟩ := join_prefix hn hn4 ha hp ht
  have hnrep : ∀ u v w : ℚ, greedyUnitFractionRem sq x (L+3) ≠ u^2 + v^2 + w^2 := by
    obtain ⟨a,ha',hna,heq⟩ := (departure hn hn4 ha).2.2
    unfold x
    rw [ht 2, heq]
    exact obstruction hs hz hn16 he ha' hna
  refine ⟨small_mem hx.le hx', hunit, ?_, hnrep, ?_⟩
  · have h1 : (2:ℤ)^(L*2^L) ≤ n := by exact_mod_cast hbig
    have h2 : (9:ℤ) ≤ n := by exact_mod_cast hn
    have h3 : (2:ℤ)^(2*L*2^L) ≤ (n:ℤ)^2 := by
      rw [mul_assoc, mul_comm 2 (L*2^L), pow_mul]
      gcongr
    unfold x
    nlinarith
  · intro i hi
    by_cases hi' : i < L+3
    · obtain ⟨q,hq,hqq⟩ := hunit i hi'
      exact hqq.symm ▸ (by positivity : 1 / (q:ℚ) ≠ 0)
    by_cases heq : i = L+3
    · subst i
      simpa using hnrep 0 0 0
    obtain ⟨C, hc, hy, hs'⟩ := continuation (Set.Subset.rfl : sq ⊆ sq) hx.le (L+3)
    rw [show i = L+3+1+(i-(L+4)) by omega, hs']
    exact no_three hc hy hnrep (by omega)

/- Arithmetic of a terminating two-term tail

Write K = d k and M = m k with k = gcd(K,M). Clearing denominators
forces H = d h and d² dividing h²+k². The strict greedy inequality rules out
equality d² = h²+k², giving the factor two in the sharp bound. -/

private theorem terminal_data {A M H K : ℕ} (hM : 0 < M) (hh : 0 < H)
    (hk : H < K) (hid : A * H^2 * K^2 = M^2 * (H^2+K^2)) :
    ∃ k d m h : ℕ, k = K.gcd M ∧ K = d*k ∧ M = m*k ∧ H = d*h ∧
      d^2 ∣ h^2+k^2 ∧ m^2 ∣ A*h^2 := by
  obtain ⟨d, m, hcop, hK, hM'⟩ := Nat.exists_coprime K M
  let k := K.gcd M
  change K = d*k at hK
  change M = m*k at hM'
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by intro he; rw [he, mul_zero] at hM'; omega)
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by intro he; rw [he, zero_mul] at hK; omega)
  have hmain : A * H^2 * d^2 = m^2 * (H^2 + K^2) := by
    apply Nat.mul_left_cancel (show 0 < k^2 by positivity)
    calc
      _ = A * H^2 * K^2 := by rw [hK]; ring
      _ = M^2 * (H^2+K^2) := hid
      _ = _ := by rw [hM']; ring
  have hdvd : d^2 ∣ H^2+K^2 := (hcop.pow 2 2).dvd_of_dvd_mul_left
    (by rw [← hmain]; exact dvd_mul_left _ _)
  have hdH : d ∣ H := by
    apply (Nat.pow_dvd_pow_iff two_ne_zero).mp
    exact (Nat.dvd_add_left (pow_dvd_pow_of_dvd (show d ∣ K from ⟨k,hK⟩) 2)).mp hdvd
  obtain ⟨h, hH⟩ := hdH
  have hm2 : A * h^2 * d^2 = m^2 * (h^2 + k^2) := by
    apply Nat.mul_left_cancel (show 0 < d^2 by positivity)
    rw [hH, hK] at hmain
    linarith only [hmain]
  refine ⟨k, d, m, h, rfl, hK, hM', hH, ?_, ?_⟩
  · exact (hcop.pow 2 2).dvd_of_dvd_mul_left
      (by rw [← hm2]; exact dvd_mul_left _ _)
  · exact (hcop.symm.pow 2 2).dvd_of_dvd_mul_right
      (by rw [hm2]; exact dvd_mul_right _ _)

private theorem terminal_skip {H K : ℕ} (hh : 3 ≤ H)
    (hskip : (H-1)^2 * (H^2+K^2) < H^2 * K^2) : H^3 < 4*K^2 := by
  obtain ⟨u, hu⟩ : ∃ u : ℕ, H = u+3 := ⟨H-3, by omega⟩
  rw [hu, show u+3-1 = u+2 by omega] at hskip
  rw [hu]
  have h1 : (u+2)^2 * (u+3)^2 < (2*u+5) * K^2 := by linarith only [hskip]
  have h2 : (2*u+5) * (u+3) ≤ 4*(u+2)^2 := by nlinarith
  apply Nat.lt_of_mul_lt_mul_left (a := (u+2)^2)
  calc
    _ = (u+2)^2 * (u+3)^2 * (u+3) := by ring
    _ < (2*u+5) * K^2 * (u+3) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
    _ = (2*u+5) * (u+3) * K^2 := by ring
    _ ≤ 4*(u+2)^2 * K^2 := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

/-- A skipped predecessor of the penultimate root forces large overlap
between the final root and every common square denominator of the remainder. -/
theorem terminal_overlap_sharp {A M H K : ℕ} (hM : 0 < M) (hh : 3 ≤ H)
    (hk : H < K)
    (hskip : (H-1)^2 * (H^2+K^2) < H^2 * K^2)
    (hid : A * H^2 * K^2 = M^2 * (H^2+K^2)) :
    2 * K^4 ≤ (K.gcd M)^4 * (K^2 + H^2) := by
  obtain ⟨k, d, m, h, hg, hK, _, hH, hdiv, _⟩ := terminal_data hM (by omega) hk hid
  have hh0 : 0 < h := Nat.pos_of_ne_zero (by intro he; rw [he, mul_zero] at hH; omega)
  have hbound : 2 * d^2 ≤ h^2+k^2 := by
    by_contra! hlt
    have hc := Nat.eq_of_dvd_of_lt_two_mul (by positivity : h^2+k^2 ≠ 0) hdiv hlt
    have hkd : k < d := by nlinarith
    have hhk : h < k := Nat.lt_of_mul_lt_mul_left (a := d) (by rw [← hH, ← hK]; exact hk)
    have hd3 : 3 ≤ d := by omega
    have hdh : 2*d ≤ h^2+1 := by
      have haux : k^2 ≤ (d-1)^2 := Nat.pow_le_pow_left (by omega) 2
      have haux' : (d-1)^2+2*d = d^2+1 := by
        obtain ⟨w,hw⟩ : ∃ w : ℕ, d = w+1 := ⟨d-1, by omega⟩
        rw [hw, Nat.add_sub_cancel]; ring
      omega
    have hh3 : 3 ≤ h := by
      by_contra! hb
      have : h^2 ≤ 2^2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hcube : 4*d ≤ h^3 := by
      nlinarith [Nat.mul_le_mul_right (h^2) hh3]
    apply (terminal_skip hh hskip).not_ge
    calc
      4*K^2 ≤ 4*(d*d)^2 := by rw [hK]; gcongr
      _ = d^3 * (4*d) := by ring
      _ ≤ d^3 * h^3 := Nat.mul_le_mul_left _ hcube
      _ = H^3 := by rw [hH]; ring
  rw [← hg, hK, hH]
  calc
    _ = d^2*k^4 * (2*d^2) := by ring
    _ ≤ d^2*k^4 * (h^2+k^2) := Nat.mul_le_mul_left _ hbound
    _ = _ := by ring

/-- With the least possible square denominator of the remainder, the
numerator controls the same overlap, without any lower bound on the roots. -/
theorem terminal_overlap_normalized {A M H K : ℕ} (hM : 0 < M) (hh : 0 < H)
    (hk : H < K) (hid : A * H^2 * K^2 = M^2 * (H^2+K^2))
    (hmin : ∀ n : ℕ, n ∣ M → n^2 ∣ A → n = 1) :
    A * K^4 ≤ (K.gcd M)^4 * (K^2 + H^2) := by
  obtain ⟨k, d, m, h, hg, hK, hM', hH, _, hdiv⟩ := terminal_data hM hh hk hid
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro he; rw [he, zero_mul] at hM'; omega)
  have hh0 : 0 < h := Nat.pos_of_ne_zero (by intro he; rw [he, mul_zero] at hH; omega)
  have hmh : m ∣ h := by
    obtain ⟨u,v,hcop,hm',hh'⟩ := Nat.exists_coprime m h
    generalize hgcd : m.gcd h = g at hm' hh'
    have hpos : 0 < g^2 := by
      have : 0 < g := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hm'; omega)
      positivity
    have huA : u^2 ∣ A := by
      apply (hcop.pow 2 2).dvd_of_dvd_mul_right
      apply Nat.dvd_of_mul_dvd_mul_left hpos
      rw [hm', hh', mul_pow, mul_pow] at hdiv
      rw [mul_comm (g^2), mul_comm (g^2), mul_assoc]
      exact hdiv
    have huM : u ∣ M := dvd_trans (show u ∣ m from ⟨_,hm'⟩) ⟨_,hM'⟩
    rw [hmin u huM huA, one_mul] at hm'
    exact ⟨v, by rw [hm']; exact hh'.trans (mul_comm _ _)⟩
  have hbound : M*K ≤ (K.gcd M)^2*H := by
    rw [← hg, hK, hM', hH]
    calc
      _ = m * (k^2*d) := by ring
      _ ≤ h * (k^2*d) := Nat.mul_le_mul_right _ (Nat.le_of_dvd hh0 hmh)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < H^2 by positivity)
  calc
    _ = A * H^2 * K^2 * K^2 := by ring
    _ = (M*K)^2 * (K^2+H^2) := by rw [hid]; ring
    _ ≤ ((K.gcd M)^2*H)^2 * (K^2+H^2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbound 2)
    _ = _ := by ring

/-- If an ordinary greedy choice H is followed immediately by termination, the
last root K has substantial common factors with M. The first inequality works
for every square denominator M². The second uses the minimal such denominator. -/
theorem greedy_terminal_overlap {A : Set ℕ} {a M H : ℕ}
    (ha : available A H) (hM : 0 < M) (hh : 4 ≤ H)
    (hl : 1 / (H : ℚ)^2 < a / (M : ℚ)^2)
    (hu : (a : ℚ) / (M : ℚ)^2 < 1 / ((H : ℚ)-1)^2)
    (hstop : greedyUnitFractionRem A (a / (M : ℚ)^2) 1 = 0) :
    ∃ K : ℕ, H < K ∧
      (a : ℚ) / (M : ℚ)^2 = 1 / (H : ℚ)^2 + 1 / (K : ℚ)^2 ∧
      2 * K^4 ≤ (K.gcd M)^4 * (K^2 + H^2) ∧
      ((∀ n : ℕ, n ∣ M → n^2 ∣ a → n = 1) →
        a * K^4 ≤ (K.gcd M)^4 * (K^2 + H^2)) := by
  let y := (a : ℚ) / (M : ℚ)^2 - 1 / (H : ℚ)^2
  have hy : 0 < y := sub_pos.mpr hl
  rw [(step ha (by omega) hl.le hu).2 0] at hstop
  change greedyUnitFractionRem (A \ {H^2}) y 0 = 0 at hstop
  let S : Set ℕ := { j | j ∈ A \ {H^2} ∧ 1 / y ≤ (j : ℚ) }
  obtain ⟨i, hi⟩ := exists_nat_gt (1 / y)
  have hS : S.Nonempty := by
    refine ⟨(i+H+1)^2, (ha.next (Nat.lt_succ_self _)).2 _ (by omega), hi.le.trans ?_⟩
    exact_mod_cast show i ≤ (i+H+1)^2 by nlinarith
  obtain ⟨hmem, htest⟩ := show sInf S ∈ S from Nat.sInf_mem hS
  obtain ⟨K, he⟩ := ha.1 hmem.1
  rw [← pow_two] at he
  have hk : H < K := by
    by_contra! hbad
    have hne : K ≠ H := fun heq => hmem.2 (show sInf S = H^2 by rw [he, heq])
    have hcomp : (K : ℚ) ≤ H-1 := by
      have : (K : ℚ) + 1 ≤ H := by exact_mod_cast show K+1 ≤ H by omega
      linarith
    have hp : 1 < (H : ℚ) := by exact_mod_cast show 1 < H by omega
    rw [he, Nat.cast_pow] at htest
    have hle : 1 ≤ ((H : ℚ)-1)^2 * y := by
      refine ((div_le_iff₀ hy).mp htest).trans ?_
      gcongr
    have hg := (lt_div_iff₀ (show 0 < ((H : ℚ)-1)^2 by positivity)).mp hu
    have hlt : y < a / (M : ℚ)^2 := sub_lt_self _ (by positivity)
    nlinarith [mul_lt_mul_of_pos_right hlt (show 0 < ((H : ℚ)-1)^2 by positivity)]
  have heq : (a : ℚ) / (M : ℚ)^2 = 1 / (H : ℚ)^2 + 1 / (K : ℚ)^2 := by
    rw [greedyUnitFractionRem, if_neg hy.not_ge] at hstop
    change y - 1 / (↑(sInf S) : ℚ) = 0 at hstop
    rw [he, Nat.cast_pow] at hstop
    unfold y at hstop
    linarith
  have hH : 1 < (H : ℚ) := by exact_mod_cast show 1 < H by omega
  have hK : 0 < (K : ℚ) := by exact_mod_cast show 0 < K by omega
  have hi' : a * H^2 * K^2 = M^2 * (H^2+K^2) := by
    suffices (a : ℚ) * H^2 * K^2 = (M : ℚ)^2 * ((H : ℚ)^2+(K : ℚ)^2) by
      exact_mod_cast this
    field_simp at heq
    linarith only [heq]
  have hs : (H-1)^2 * (H^2+K^2) < H^2 * K^2 := by
    rw [heq] at hu
    have hdiff : 0 < (H : ℚ) - 1 := by linarith
    field_simp at hu
    suffices (↑(H-1 : ℕ) : ℚ)^2 * ((H : ℚ)^2+(K : ℚ)^2) < (H : ℚ)^2 * (K : ℚ)^2 by
      exact_mod_cast this
    rw [Nat.cast_sub (by omega : 1 ≤ H), Nat.cast_one]
    linarith only [hu]
  exact ⟨K, hk, heq, terminal_overlap_sharp hM (by omega) hk hs hi',
    terminal_overlap_normalized hM (by omega) hk hi'⟩

private theorem overlap_pell (N : ℕ) :
    ∃ k d : ℕ, 7 ≤ k ∧ 5 ≤ d ∧ N ≤ d ∧ k^2+1 = 2*d^2 := by
  induction N with
  | zero => exact ⟨7, 5, by decide, by decide, Nat.zero_le _, by decide⟩
  | succ n ih =>
    obtain ⟨k, d, hk, hd, hn, he⟩ := ih
    refine ⟨3*k+4*d, 2*k+3*d, by omega, by omega, by omega, ?_⟩
    linarith only [he]

/-- The overlap bound with coefficient two is attained at unbounded greedy
root pairs. Both roots are selected by the algorithm on the full square set. -/
theorem terminal_overlap_equality (N : ℕ) :
    ∃ M H K : ℕ, 7 ≤ M ∧ 5 ≤ H ∧ N ≤ H ∧ H < K ∧
      (H-1)^2 * (H^2+K^2) < H^2 * K^2 ∧
      2 * H^2 * K^2 = M^2 * (H^2+K^2) ∧
      2 * K^4 = (K.gcd M)^4 * (K^2 + H^2) ∧
      greedyUnitFractionRem sq (2 / (M : ℚ)^2) 0 = 1 / (K : ℚ)^2 ∧
      greedyUnitFractionRem sq (2 / (M : ℚ)^2) 1 = 0 := by
  obtain ⟨k, d, hk, hd, hn, he⟩ := overlap_pell N
  have hdk : d < d*k := by nlinarith
  have hstep : 2*(d-1)^2 < k^2 := by
    obtain ⟨w,hw⟩ : ∃ w : ℕ, d = w+1 := ⟨d-1, by omega⟩
    rw [hw, Nat.add_sub_cancel]
    rw [hw] at he
    nlinarith
  refine ⟨k, d, d*k, hk, hd, hn, hdk, ?_, ?_, ?_, ?_⟩
  · calc
      _ = (2*(d-1)^2)*d^4 := by
        rw [show d^2+(d*k)^2 = d^2*(k^2+1) by ring, he]
        ring
      _ < k^2*d^4 := Nat.mul_lt_mul_of_pos_right hstep (by positivity)
      _ = _ := by ring
  · rw [show d^2+(d*k)^2 = d^2*(k^2+1) by ring, he]
    ring
  · have hgcd : (d*k).gcd k = k := Nat.gcd_eq_right (dvd_mul_left _ _)
    rw [hgcd, show (d*k)^2+d^2 = d^2*(k^2+1) by ring, he]
    ring
  · have hdq : 5 ≤ (d : ℚ) := by exact_mod_cast hd
    have hkq : 7 ≤ (k : ℚ) := by exact_mod_cast hk
    have hKq : (d : ℚ) < ↑(d*k) := by exact_mod_cast hdk
    have heq : (k : ℚ)^2+1 = 2*d^2 := by exact_mod_cast he
    have hl : 1 / (d : ℚ)^2 ≤ 2 / (k : ℚ)^2 := by
      field_simp
      linarith
    have hu : 2 / (k : ℚ)^2 < 1 / ((d : ℚ)-1)^2 := by
      have hq : 0 < (d : ℚ)-1 := by linarith
      field_simp
      linarith
    have ha : available sq d := ⟨Set.Subset.rfl, fun i _ => ⟨i, pow_two i⟩⟩
    obtain ⟨h0, hs⟩ := step ha (by omega) hl hu
    have hrem : 2 / (k : ℚ)^2 - 1 / (d : ℚ)^2 = 1 / ((d*k : ℕ) : ℚ)^2 := by
      push_cast
      field_simp
      linarith
    refine ⟨h0.trans hrem, ?_⟩
    rw [hs, hrem]
    have hu' : 1 / ((d*k : ℕ) : ℚ)^2 < 1 / (((d*k : ℕ) : ℚ)-1)^2 := by
      apply one_div_lt_one_div_of_lt (by exact sq_pos_of_pos (by linarith))
      nlinarith
    rw [(step (ha.next hdk) (by omega) le_rfl hu').1, sub_self]

end OMA
