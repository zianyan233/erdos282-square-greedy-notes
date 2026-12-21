import InertStrictOrbit
import TerminalLCM

/-!
# The radical cost of a fixed forward window

Only the last digit of the strict orbit is decreased by one. This defines
a tuple at every index, independently of whether any equality occurs.
-/

open Finset Filter Real UniqueFactorizationMonoid SqInertStrictOrbit
noncomputable section
namespace SqWindow

variable {a m w : ℕ}

def block (a m w j : ℕ) (i : Fin (w+1)) : ℕ :=
  if i.val = w then orbN a m (j+w) - 1 else orbN a m (j+i.val)

def common (v : Fin (w+1) → ℕ) := univ.lcm v

def height (v : Fin (w+1) → ℕ) := ∑ i, (common v / v i)^2

def conductor (v : Fin (w+1) → ℕ) := radical (common v * height v)

def boundary (a m i : ℕ) : Prop :=
  orbR a m i = 1 / ((orbN a m i - 1 : ℕ) : ℚ)^2

theorem block_pos (ha : 0 < a) (h6 : 6 ≤ orbN a m 0) (j : ℕ) (i : Fin (w+1)) :
    0 < block a m w j i := by
  unfold block
  split
  · have := (orb_gap_two_of_ge_six ha h6 (j+w)).1
    omega
  exact orbN_pos ..

theorem telescope (ha : 0 < a) (hm : 0 < m) (j w : ℕ) :
    orbR a m j = (∑ i ∈ range w, 1 / (orbN a m (j+i) : ℚ)^2) + orbR a m (j+w) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ, ← Nat.add_assoc, ← orbR_step ha hm (j+w)]
    linarith

theorem block_sum (ha : 0 < a) (hm : 0 < m) (j : ℕ) (hb : boundary a m (j+w)) :
    orbR a m j = ∑ i, 1 / (block a m w j i : ℚ)^2 := by
  rw [telescope ha hm j w, Fin.sum_univ_castSucc, hb]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    simp [block, i.isLt.ne]
  simp [block]

/-- This bound charges the radical once, even at primes of both L and S. -/
theorem radical_cost {A M S L : ℕ} (ha : 0 < A) (hs : 0 < S) (hl : 0 < L)
    (he : M^2 * S = A * L^2) : radical (L*S) * L ≤ M^2 * S := by
  have hd : radical (L*S) ∣ A*L := by
    apply (exists_dvd_pow_iff_radical_dvd (by positivity : L*S ≠ 0)).mp
    refine ⟨3, A^2*M^2, ?_⟩
    calc
      (A*L)^3 = A^2 * L * (A*L^2) := by ring
      _ = _ := by rw [← he]; ring
  rw [he, pow_two, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (by positivity) hd)

theorem boundary_bounds (ha : 0 < a) (hm : 0 < m) (h6 : 6 ≤ orbN a m 0)
    (j : ℕ) (hb : boundary a m (j+w)) :
    let v := block a m w j
    let L := common v
    let S := height v
    0 < L ∧ 0 < S ∧ orbN a m (j+w) ≤ 2*L ∧
      conductor v * L ≤ orbM a m j ^ 2 * S ∧ S * orbN a m j ^ 2 ≤ 4*L^2 := by
  intro v L S
  have hv : ∀ i, 0 < v i := block_pos ha h6 j
  have hl : 0 < L := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ => (hv i).ne')
  have ht : v (Fin.last w) ∣ L := dvd_lcm (mem_univ _)
  have hlower : orbN a m (j+w) ≤ 2*L := by
    have := Nat.le_of_dvd hl ht
    simp only [v, block, Fin.val_last, ↓reduceIte] at this
    omega
  have hM := orbM_pos (A₀ := a) hm j
  have hA := orbA_pos (M₀ := m) ha j
  have he : orbM a m j ^ 2 * S = orbA a m j * L^2 := by
    apply OMA.TerminalLCM.clear (by positivity) hl.ne' (fun i hi => dvd_lcm hi)
    rw [Nat.cast_pow]
    exact block_sum ha hm j hb
  have hs : 0 < S := Nat.pos_of_ne_zero (by
    intro h
    rw [h, mul_zero] at he
    exact (show 0 < orbA a m j * L^2 by positivity).ne he)
  refine ⟨hl,hs,hlower,radical_cost hA hs hl he,?_⟩
  have hn := (orb_gap_two_of_ge_six ha h6 j).1
  have hx : orbN a m j ^ 2 ≤ 4 * (orbN a m j - 1)^2 := by
    convert Nat.pow_le_pow_left (show orbN a m j ≤ 2*(orbN a m j - 1) by omega) 2 using 1
    ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < orbM a m j ^ 2 by positivity)
  rw [← mul_assoc, he]
  calc
    _ ≤ orbA a m j * L^2 * (4 * (orbN a m j - 1)^2) := Nat.mul_le_mul_left _ hx
    _ = orbA a m j * (orbN a m j - 1)^2 * (4 * L^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (orb_floor_bound ha j)

def X (a m i : ℕ) := log (orbN a m i)
def H (a m i : ℕ) := log (orbM a m i)

theorem log_step (ha : 0 < a) (h6 : 6 ≤ orbN a m 0) (i : ℕ) :
    3 * X a m i ≤ log 4 + 2 * X a m (i+1) := by
  have hg := orb_growth ha i (le_trans (by decide : 4 ≤ 6) (orb_gap_two_of_ge_six ha h6 i).1)
  have hn := orbN_pos a m i
  have hn' := orbN_pos a m (i+1)
  have hr : (orbN a m i : ℝ)^3 ≤ 4 * (orbN a m (i+1) : ℝ)^2 := by exact_mod_cast hg.le
  have h := log_le_log (by positivity) hr
  rw [log_mul (by norm_num) (by positivity), log_pow, log_pow] at h
  norm_num at h
  exact h

theorem prefix_height (ha : 0 < a) (hm : 0 < m) (h6 : 6 ≤ orbN a m 0) (i : ℕ) :
    H a m i ≤ 2 * X a m i + log m + i * log 4 := by
  induction i with
  | zero =>
    change log (m : ℝ) ≤ _
    simp only [Nat.cast_zero, zero_mul, add_zero]
    unfold X
    linarith [log_natCast_nonneg (orbN a m 0)]
  | succ i ih =>
    have hM := orbM_pos (A₀ := a) hm i
    have hN := orbN_pos a m i
    have he : H a m (i+1) = H a m i + X a m i := by
      unfold H X
      rw [orbM_step, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    rw [he, Nat.cast_succ]
    linarith [log_step ha h6 i]

theorem stretch (ha : 0 < a) (h6 : 6 ≤ orbN a m 0) (i w : ℕ) :
    (3/2:ℝ)^w * (X a m i - log 4) ≤ X a m (i+w) - log 4 := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [pow_succ, ← Nat.add_assoc]
    linarith [log_step ha h6 (i+w)]

/-- Absorb any linear cost in the index, including the prefactor in
the bound on the unreduced denominator. -/
theorem outrun (ha : 0 < a) (h6 : 6 ≤ orbN a m 0) {δ : ℝ} (hd : 0 < δ) (B C : ℝ) :
    ∀ᶠ i in atTop, B + i*C < δ * X a m i := by
  have ht : Tendsto (fun i => δ * X a m i) atTop atTop :=
    Tendsto.const_mul_atTop hd (tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (orbN_strictMono ha h6).tendsto_atTop))
  obtain ⟨k,hk⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop (2*C+2+δ*log 4)))
  have aux (n : ℕ) : δ * X a m k + (n:ℝ) * (C+1) ≤ δ * X a m (k+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← Nat.add_assoc]
      have hs := mul_le_mul_of_nonneg_left (log_step ha h6 (k+n)) hd.le
      have hlarge := hk (k+n) (by omega)
      have hs' : δ * X a m (k+n) + C + 1 ≤ δ * X a m (k+n+1) := by linarith
      linarith
  obtain ⟨l,hl⟩ := exists_nat_gt (B+k*C-δ*X a m k)
  refine eventually_atTop.mpr ⟨k+l,?_⟩
  intro i hi
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
  have hn : (l:ℝ) ≤ n := by exact_mod_cast (show l ≤ n by omega)
  rw [Nat.cast_add]
  linarith [aux n]

/-- A logarithmic bound in which the term from the first root is kept. -/
theorem log_budget {θ C : ℝ} (ht : 1 ≤ θ)
    (ha : 0 < a) (hm : 0 < m) (h6 : 6 ≤ orbN a m 0)
    (j : ℕ) (hb : boundary a m (j+w))
    (hr : log (height (block a m w j)) ≤ θ * log (conductor (block a m w j)) + C) :
    (2-θ) * log (common (block a m w j)) ≤
      (2+2*θ)*X a m j + 2*θ*(log m + j*log 4) + (θ-1)*log 4 + C := by
  let v := block a m w j
  obtain ⟨hl,hs,_,hd,hx⟩ := boundary_bounds ha hm h6 j hb
  have hN := orbN_pos a m j
  have hM := orbM_pos (A₀ := a) hm j
  have hD : 0 < conductor v := Nat.radical_pos _
  have d : (conductor v : ℝ) * common v ≤ (orbM a m j : ℝ)^2 * height v := by
    exact_mod_cast hd
  have u : (height v : ℝ) * (orbN a m j : ℝ)^2 ≤ 4 * (common v : ℝ)^2 := by
    exact_mod_cast hx
  have hL : 0 < common v := hl
  have hS : 0 < height v := hs
  have hd' := log_le_log (by positivity) d
  have hx' := log_le_log (by positivity) u
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow] at hd'
  rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_pow, log_pow] at hx'
  norm_num only [Nat.cast_ofNat] at hd' hx'
  have hp := prefix_height ha hm h6 j
  change log (height v) ≤ θ * log (conductor v) + C at hr
  change (2-θ)*log (common v) ≤ _
  unfold H X at *
  have ht0 : 0 ≤ θ := by linarith
  linarith only [hr, mul_le_mul_of_nonneg_left hd' ht0,
    mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr ht), mul_le_mul_of_nonneg_left hp ht0]

/-- One good window per endpoint suffices. Its length may change with
the endpoint and the left endpoint can even remain bounded. -/
def RadicalBound (a m w : ℕ) (θ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ t in atTop, ∃ j k : ℕ, j+k = t ∧ w ≤ k ∧
    log (height (block a m k j)) ≤ θ * log (conductor (block a m k j)) + C

theorem simultaneous_failure {θ : ℝ} (ht : 1 ≤ θ) (ht' : θ < 2)
    (gap : 2+2*θ < (2-θ)*(3/2:ℝ)^w)
    (ha : 0 < a) (hm : 0 < m) (h6 : 6 ≤ orbN a m 0) (C : ℝ) :
    ∀ᶠ t in atTop, boundary a m t →
      ∀ j k : ℕ, j+k = t → w ≤ k →
        θ * log (conductor (block a m k j)) + C < log (height (block a m k j)) := by
  let D := (2-θ)*(3/2:ℝ)^w - (2+2*θ)
  let B := 2*θ*log m + (θ-1)*log 4 + C + (2-θ)*(((3/2:ℝ)^w-1)*log 4+log 2)
  obtain ⟨i₀,hi⟩ := eventually_atTop.mp
    (outrun ha h6 (show 0 < D from sub_pos.mpr gap) B (2*θ*log 4))
  refine eventually_atTop.mpr ⟨i₀+w,?_⟩
  intro t ht0 hb j k hj hk
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show w ≤ t by omega)
  have hji : j ≤ i := by omega
  have hlarge := hi i (by omega)
  have hst := stretch ha h6 i w
  rw [← hj] at hb hst
  by_contra! h
  have hcost := log_budget ht ha hm h6 j hb h
  obtain ⟨hl,_,hu,_⟩ := boundary_bounds ha hm h6 j hb
  have hl' : 0 < common (block a m k j) := hl
  have hN := orbN_pos a m (j+k)
  have hu' : (orbN a m (j+k) : ℝ) ≤ 2 * common (block a m k j) := by exact_mod_cast hu
  have hbnd := log_le_log (by positivity) hu'
  rw [log_mul (by norm_num) (by positivity)] at hbnd
  have hx : X a m j ≤ X a m i := by
    apply log_le_log (Nat.cast_pos.mpr (orbN_pos a m j))
    exact_mod_cast (orbN_strictMono ha h6).monotone hji
  have hθ : 0 ≤ 2+2*θ := by linarith
  have hθ' : 0 ≤ 2*θ*log 4 := by have : 0 ≤ θ := by linarith
                                 exact mul_nonneg (by positivity) (log_nonneg (by norm_num))
  have hδ := sub_nonneg.mpr ht'.le
  change X a m (j+k) ≤ _ at hbnd
  unfold B D at hlarge
  linarith only [hlarge, hcost, mul_le_mul_of_nonneg_left hst hδ,
    mul_le_mul_of_nonneg_left hbnd hδ, mul_le_mul_of_nonneg_left hx hθ,
    mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ i by exact_mod_cast hji) hθ']

theorem disproof_of_radical {θ : ℝ} (ht : 1 ≤ θ) (ht' : θ < 2)
    (gap : 2+2*θ < (2-θ)*(3/2:ℝ)^w)
    (ha : 0 < a) (hm : 0 < m) (h6 : 6 ≤ orbN a m 0)
    (hrad : RadicalBound a m w θ) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  obtain ⟨C,h⟩ := hrad
  obtain ⟨t₀,hh⟩ := eventually_atTop.mp
    ((simultaneous_failure ht ht' gap ha hm h6 C).and h)
  apply disproof_of_parametric_hit_avoidance ha hm h6
  refine eventually_atTop.mpr ⟨t₀,?_⟩
  intro i hi
  have hn := (orb_gap_two_of_ge_six ha h6 (i+1)).1
  refine lt_of_le_of_ne (orbR_hi ha hm (i+1) (by omega)) fun hb => ?_
  obtain ⟨hf,j,k,hj,hk,hr⟩ := hh (i+1) (by omega)
  exact (hf hb j k hj hk).not_ge hr

/-- The exceptional-set form specialized to positive reciprocal-square
tuples. The polynomial is in the roots, after clearing denominators. -/
def HigherABC (w : ℕ) (θ : ℝ) : Prop :=
  ∃ (P : MvPolynomial (Fin (w+1)) ℚ) (C : ℝ), P ≠ 0 ∧
    ∀ v : Fin (w+1) → ℕ, (∀ i, 0 < v i) →
      MvPolynomial.eval (fun i => (v i : ℚ)) P ≠ 0 →
      log (height v) ≤ θ * log (conductor v) + C

def GenericBlocks (a m w : ℕ) : Prop :=
  ∀ P : MvPolynomial (Fin (w+1)) ℚ, P ≠ 0 → ∀ᶠ j in atTop,
    MvPolynomial.eval (fun i => (block a m w j i : ℚ)) P ≠ 0

theorem disproof_of_generic {θ : ℝ} (ht : 1 ≤ θ) (ht' : θ < 2)
    (gap : 2+2*θ < (2-θ)*(3/2:ℝ)^w)
    (ha : 0 < a) (hm : 0 < m) (h6 : 6 ≤ orbN a m 0)
    (habc : HigherABC w θ) (hg : GenericBlocks a m w) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  apply disproof_of_radical ht ht' gap ha hm h6
  obtain ⟨P,C,hP,h⟩ := habc
  obtain ⟨j₀,hj⟩ := eventually_atTop.mp (hg P hP)
  refine ⟨C,eventually_atTop.mpr ⟨j₀+w,?_⟩⟩
  intro t ht₀
  exact ⟨t-w,w,by omega,le_rfl,h _ (block_pos ha h6 _) (hj _ (by omega))⟩

theorem five_inert {p : ℕ} (hp : p.Prime) (hp31 : 31 ≤ p)
    {θ : ℝ} (ht : 1 ≤ θ) (hu : θ < 130/113)
    (hrad : RadicalBound p p 4 θ) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  exact disproof_of_radical ht (by linarith) (by norm_num; linarith)
    hp.pos hp.pos (inert_seed_init hp hp31).2.1 hrad

theorem five_dyadic {θ : ℝ} (ht : 1 ≤ θ) (hu : θ < 130/113)
    (hrad : RadicalBound 2 (2^44) 4 θ) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  apply disproof_of_radical ht (by linarith) (by norm_num; linarith)
    (by decide) (by positivity) _ hrad
  change 6 ≤ Nat.sqrt (((2:ℕ)^44)^2/2) + 1
  apply Nat.le_succ_of_le
  rw [Nat.le_sqrt]
  norm_num

end SqWindow
