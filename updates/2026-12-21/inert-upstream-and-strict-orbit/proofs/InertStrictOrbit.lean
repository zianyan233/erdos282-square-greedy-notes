import FormalConjectures.ErdosProblems.«282»
import InertUpstream

/-!
# Parametric Multi-Seed `StrictOrbit` Transfer & Inert-Prime Orbit Sparsity Criteria

This module generalizes the single-seed (`1 / 2^87`) `StrictOrbit` framework to arbitrary
rational seeds `A₀ / M₀²` with `6 ≤ orbN A₀ M₀ 0` (completely self-contained on top of
`FormalConjectures.ErdosProblems.«282»` and `InertUpstream`), and couples it with the
universal odd-valuation inert-prime 3-collision law (`SqInertUpstream.odd_inert_valuation_law`):

1. Exact upstream transfer `greedyUnitFractionRem {d | IsSquare d} (A₀ / M₀²) t = orbR A₀ M₀ (t + 1)`
   whenever boundary hits `orbR j = 1 / (orbN j - 1)²` are avoided through index `t`.
2. Parametric multi-seed disproof theorems (`¬ type_of% @Erdos282.erdos_282.variants.sq`)
   from eventual boundary-hit avoidance or eventual overlap failure
   `∀ᶠ i in Filter.atTop, orbHist A₀ M₀ i * orbG A₀ M₀ i < orbN A₀ M₀ i` on *any* seed
   `(A₀, M₀)` with `6 ≤ orbN A₀ M₀ 0`, via orbit-shift invariance.
3. **Inert-Orbit Mod-`p` Sparsity Bridge (`1 / p = p / p²`, `p ≡ 3 (mod 4)`, `p ≥ 31`)**:
   Every boundary hit at index `i + 1` along the strict orbit of `1 / p` forms a genuine
   finite reciprocal-square expansion of `1 / p`, forcing at least **two** earlier orbit
   roots `j ≤ i` to satisfy `p ∣ orbN p p j`. Consequently:
   - At most one multiple of `p` in `orbN p p 0, ..., orbN p p (T - 1)` unconditionally
     certifies `0 < greedyUnitFractionRem {d | IsSquare d} (1 / p) t` for all `t ≤ T`;
   - If *any* inert prime `p ≥ 31` (`p % 4 = 3`) has at most one multiple of `p` along
     its entire strict orbit `orbN p p`, then `¬ type_of% @Erdos282.erdos_282.variants.sq`.
-/

open Erdos282 Finset Filter SqInertUpstream

namespace SqInertStrictOrbit

/-- Strict upper integer square root `⌊M / √A⌋ + 1`. -/
def stepRoot (s : ℕ × ℕ) : ℕ := Nat.sqrt (s.2 ^ 2 / s.1) + 1

/-- Parametric strict reciprocal-square orbit starting from `(A₀, M₀)`. -/
def orbState (A₀ M₀ : ℕ) : ℕ → ℕ × ℕ
  | 0 => (A₀, M₀)
  | i + 1 =>
    let s := orbState A₀ M₀ i
    (s.1 * (stepRoot s) ^ 2 - s.2 ^ 2, s.2 * stepRoot s)

def orbA (A₀ M₀ i : ℕ) : ℕ := (orbState A₀ M₀ i).1
def orbM (A₀ M₀ i : ℕ) : ℕ := (orbState A₀ M₀ i).2
def orbN (A₀ M₀ i : ℕ) : ℕ := stepRoot (orbState A₀ M₀ i)
def orbR (A₀ M₀ i : ℕ) : ℚ := (orbA A₀ M₀ i : ℚ) / (orbM A₀ M₀ i : ℚ) ^ 2
def orbG (A₀ M₀ i : ℕ) : ℕ := (orbN A₀ M₀ i).gcd (orbN A₀ M₀ (i + 1) - 1)
def orbHist (A₀ M₀ i : ℕ) : ℕ := (orbN A₀ M₀ i).gcd (orbM A₀ M₀ i)
def orbPrefixSet (A₀ M₀ k : ℕ) : Finset ℕ := (Finset.range k).image (orbN A₀ M₀)

lemma orbM_step (A₀ M₀ i : ℕ) : orbM A₀ M₀ (i + 1) = orbM A₀ M₀ i * orbN A₀ M₀ i := rfl

lemma orbN_pos (A₀ M₀ i : ℕ) : 0 < orbN A₀ M₀ i := Nat.succ_pos _

lemma orbM_pos {A₀ M₀ : ℕ} (hM₀ : 0 < M₀) (i : ℕ) : 0 < orbM A₀ M₀ i := by
  induction i with
  | zero => exact hM₀
  | succ i ih => rw [orbM_step]; exact Nat.mul_pos ih (orbN_pos A₀ M₀ i)

lemma orb_ceiling {A₀ M₀ : ℕ} (i : ℕ) (ha : 0 < orbA A₀ M₀ i) :
    (orbM A₀ M₀ i) ^ 2 < orbA A₀ M₀ i * (orbN A₀ M₀ i) ^ 2 := by
  rw [mul_comm]
  exact (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_sqrt' _)

lemma orbA_pos {A₀ M₀ : ℕ} (hA₀ : 0 < A₀) (i : ℕ) : 0 < orbA A₀ M₀ i := by
  induction i with
  | zero => exact hA₀
  | succ i ih => exact Nat.sub_pos_of_lt (orb_ceiling i ih)

lemma orbA_step {A₀ M₀ : ℕ} (hA₀ : 0 < A₀) (i : ℕ) :
    orbA A₀ M₀ (i + 1) + (orbM A₀ M₀ i) ^ 2 = orbA A₀ M₀ i * (orbN A₀ M₀ i) ^ 2 :=
  Nat.sub_add_cancel (orb_ceiling i (orbA_pos hA₀ i)).le

lemma orb_floor_bound {A₀ M₀ : ℕ} (hA₀ : 0 < A₀) (i : ℕ) :
    orbA A₀ M₀ i * (orbN A₀ M₀ i - 1) ^ 2 ≤ (orbM A₀ M₀ i) ^ 2 := by
  rw [mul_comm, ← Nat.le_div_iff_mul_le (orbA_pos hA₀ i)]
  change (Nat.sqrt ((orbM A₀ M₀ i) ^ 2 / orbA A₀ M₀ i) + 1 - 1) ^ 2 ≤
    (orbM A₀ M₀ i) ^ 2 / orbA A₀ M₀ i
  rw [Nat.add_sub_cancel, sq]
  exact Nat.sqrt_le _

lemma orbState_shift (A₀ M₀ k j : ℕ) :
    orbState (orbA A₀ M₀ k) (orbM A₀ M₀ k) j = orbState A₀ M₀ (k + j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ]
    simp only [orbState, ih]
    rfl

lemma orbR_pos {A₀ M₀ : ℕ} (hA₀ : 0 < A₀) (hM₀ : 0 < M₀) (i : ℕ) :
    0 < orbR A₀ M₀ i := by
  unfold orbR
  have ha : (0 : ℚ) < orbA A₀ M₀ i := Nat.cast_pos.mpr (orbA_pos hA₀ i)
  have hm : (0 : ℚ) < orbM A₀ M₀ i := Nat.cast_pos.mpr (orbM_pos hM₀ i)
  positivity

lemma orbR_step {A₀ M₀ : ℕ} (hA₀ : 0 < A₀) (hM₀ : 0 < M₀) (i : ℕ) :
    orbR A₀ M₀ i - 1 / (orbN A₀ M₀ i : ℚ) ^ 2 = orbR A₀ M₀ (i + 1) := by
  unfold orbR
  have hm : (orbM A₀ M₀ i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (orbM_pos hM₀ i).ne'
  have hn : (orbN A₀ M₀ i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (orbN_pos A₀ M₀ i).ne'
  have hm1 : (orbM A₀ M₀ (i + 1) : ℚ) = (orbM A₀ M₀ i : ℚ) * (orbN A₀ M₀ i : ℚ) := by
    exact_mod_cast orbM_step A₀ M₀ i
  have ha1 : (orbA A₀ M₀ (i + 1) : ℚ) + (orbM A₀ M₀ i : ℚ) ^ 2 =
      (orbA A₀ M₀ i : ℚ) * (orbN A₀ M₀ i : ℚ) ^ 2 := by
    exact_mod_cast orbA_step hA₀ i
  rw [hm1]
  field_simp [hm, hn]
  linarith

lemma orbR_lo {A₀ M₀ : ℕ} (hA₀ : 0 < A₀) (hM₀ : 0 < M₀) (i : ℕ) :
    1 / (orbN A₀ M₀ i : ℚ) ^ 2 < orbR A₀ M₀ i := by
  have hstep := orbR_step hA₀ hM₀ i
  have hpos := orbR_pos hA₀ hM₀ (i + 1)
  linarith

lemma orbR_hi {A₀ M₀ : ℕ} (hA₀ : 0 < A₀) (hM₀ : 0 < M₀) (i : ℕ)
    (hn1 : 1 < orbN A₀ M₀ i) :
    orbR A₀ M₀ i ≤ 1 / ((orbN A₀ M₀ i - 1 : ℕ) : ℚ) ^ 2 := by
  unfold orbR
  have hm_pos : (0 : ℚ) < (orbM A₀ M₀ i : ℚ) ^ 2 := by
    have : (0 : ℚ) < orbM A₀ M₀ i := Nat.cast_pos.mpr (orbM_pos hM₀ i)
    positivity
  have hn_pos : (0 : ℚ) < ((orbN A₀ M₀ i - 1 : ℕ) : ℚ) ^ 2 := by
    have : 0 < orbN A₀ M₀ i - 1 := by omega
    positivity
  rw [div_le_div_iff₀ hm_pos hn_pos, one_mul]
  exact_mod_cast orb_floor_bound hA₀ i

lemma orb_growth {A₀ M₀ : ℕ} (hA₀ : 0 < A₀) (i : ℕ) (hi : 4 ≤ orbN A₀ M₀ i) :
    (orbN A₀ M₀ i) ^ 3 < 4 * (orbN A₀ M₀ (i + 1)) ^ 2 := by
  let ni := orbN A₀ M₀ i
  let ni1 := orbN A₀ M₀ (i + 1)
  have hsq2 : ni ^ 2 < 2 * (ni - 1) ^ 2 := by
    have h1 : ni = (ni - 1) + 1 := by omega
    have h2 : 3 ≤ ni - 1 := by omega
    conv_lhs => rw [h1]
    nlinarith
  have h1 : orbA A₀ M₀ i * ni ^ 2 < 2 * (orbM A₀ M₀ i) ^ 2 := by
    have := Nat.mul_lt_mul_of_pos_left hsq2 (orbA_pos (M₀ := M₀) hA₀ i)
    nlinarith [this, orb_floor_bound (M₀ := M₀) hA₀ i]
  have h2 : orbA A₀ M₀ (i + 1) ≤ 2 * orbA A₀ M₀ i * ni := by
    have h3 : ni ^ 2 ≤ (ni - 1) ^ 2 + 2 * ni := by
      have h1' : ni = (ni - 1) + 1 := by omega
      conv_lhs => rw [h1']
      nlinarith
    nlinarith [Nat.mul_le_mul_left (orbA A₀ M₀ i) h3,
      orb_floor_bound (M₀ := M₀) hA₀ i, orbA_step (M₀ := M₀) hA₀ i]
  have hceil1 : (orbM A₀ M₀ (i + 1)) ^ 2 ≤ orbA A₀ M₀ (i + 1) * ni1 ^ 2 :=
    (orb_ceiling (i + 1) (orbA_pos hA₀ (i + 1))).le
  apply Nat.lt_of_mul_lt_mul_left (a := orbA A₀ M₀ i * ni)
  calc orbA A₀ M₀ i * ni * ni ^ 3
      = (orbA A₀ M₀ i * ni ^ 2) * ni ^ 2 := by ring
    _ < (2 * (orbM A₀ M₀ i) ^ 2) * ni ^ 2 :=
        Nat.mul_lt_mul_of_pos_right h1 (pow_pos (orbN_pos A₀ M₀ i) 2)
    _ = 2 * (orbM A₀ M₀ (i + 1)) ^ 2 := by rw [orbM_step]; ring
    _ ≤ 2 * (orbA A₀ M₀ (i + 1) * ni1 ^ 2) := Nat.mul_le_mul_left 2 hceil1
    _ ≤ 2 * ((2 * orbA A₀ M₀ i * ni) * ni1 ^ 2) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ h2)
    _ = orbA A₀ M₀ i * ni * (4 * ni1 ^ 2) := by ring

lemma orb_gap_two_of_ge_six {A₀ M₀ : ℕ} (hA₀ : 0 < A₀) (h6 : 6 ≤ orbN A₀ M₀ 0) (i : ℕ) :
    6 ≤ orbN A₀ M₀ i ∧ orbN A₀ M₀ i + 2 ≤ orbN A₀ M₀ (i + 1) := by
  have hge6 : ∀ k : ℕ, 6 ≤ orbN A₀ M₀ k := by
    intro k
    induction k with
    | zero => exact h6
    | succ k ih =>
      have hg := orb_growth (M₀ := M₀) hA₀ k (by omega)
      by_contra! hlt
      nlinarith [Nat.pow_le_pow_left ih 3]
  have hi6 := hge6 i
  refine ⟨hi6, ?_⟩
  have hg := orb_growth (M₀ := M₀) hA₀ i (by omega)
  by_contra! hlt
  have hle1 : orbN A₀ M₀ (i + 1) ≤ orbN A₀ M₀ i + 1 := by omega
  have hsq_le : 4 * (orbN A₀ M₀ (i + 1)) ^ 2 ≤ 4 * (orbN A₀ M₀ i + 1) ^ 2 :=
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hle1 2)
  have hcube_ge : 6 * (orbN A₀ M₀ i) ^ 2 ≤ (orbN A₀ M₀ i) ^ 3 := by
    calc 6 * (orbN A₀ M₀ i) ^ 2 ≤ orbN A₀ M₀ i * (orbN A₀ M₀ i) ^ 2 :=
          Nat.mul_le_mul_right _ hi6
      _ = (orbN A₀ M₀ i) ^ 3 := by ring
  nlinarith

lemma orbN_strictMono {A₀ M₀ : ℕ} (hA₀ : 0 < A₀) (h6 : 6 ≤ orbN A₀ M₀ 0) :
    StrictMono (orbN A₀ M₀) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := (orb_gap_two_of_ge_six hA₀ h6 i).2
  omega

lemma orbPrefixSet_succ (A₀ M₀ k : ℕ) :
    insert (orbN A₀ M₀ k) (orbPrefixSet A₀ M₀ k) = orbPrefixSet A₀ M₀ (k + 1) := by
  unfold orbPrefixSet
  rw [Finset.range_add_one, Finset.image_insert]

/-- Direct `SqAvail` transfer along any hit-free window `[k, k + t]` of the strict orbit. -/
lemma orb_sqAvail_transfer {A₀ M₀ : ℕ} (hA₀ : 0 < A₀) (hM₀ : 0 < M₀)
    (h6 : 6 ≤ orbN A₀ M₀ 0) (k t : ℕ)
    (hstrict : ∀ j ≤ t, orbR A₀ M₀ (k + j) < 1 / ((orbN A₀ M₀ (k + j) - 1 : ℕ) : ℚ) ^ 2) :
    greedyUnitFractionRem (SqAvail (orbPrefixSet A₀ M₀ k)) (orbR A₀ M₀ k) t =
      orbR A₀ M₀ (k + t + 1) := by
  induction t generalizing k with
  | zero =>
    have hr_pos : 0 < orbR A₀ M₀ k := orbR_pos hA₀ hM₀ k
    obtain ⟨m, _, hm_not, hpick, hge, hmin⟩ :=
      least_sqAvail_root (orbPrefixSet A₀ M₀ k) hr_pos
    have hnk_not : orbN A₀ M₀ k ∉ orbPrefixSet A₀ M₀ k := by
      unfold orbPrefixSet
      simp only [mem_image, mem_range, not_exists, not_and]
      intro j hjk heq
      exact (ne_of_lt ((orbN_strictMono hA₀ h6) hjk)) heq
    have hm_eq : m = orbN A₀ M₀ k := by
      apply le_antisymm
      · by_contra! hgt
        have hlo := orbR_lo hA₀ hM₀ k
        have hnk_ge : 1 / orbR A₀ M₀ k ≤ (orbN A₀ M₀ k : ℚ) ^ 2 := by
          have hn2_pos : (0 : ℚ) < (orbN A₀ M₀ k : ℚ) ^ 2 := by
            have : (0 : ℚ) < orbN A₀ M₀ k := Nat.cast_pos.mpr (orbN_pos A₀ M₀ k)
            positivity
          rw [div_le_iff₀ hr_pos]
          have := (div_lt_iff₀ hn2_pos).mp hlo
          linarith
        exact (hmin (orbN A₀ M₀ k) hgt hnk_not).not_ge hnk_ge
      · by_contra! hlt
        have hm_le : m ≤ orbN A₀ M₀ k - 1 := by omega
        have hm_sq_le : (m : ℚ) ^ 2 ≤ ((orbN A₀ M₀ k - 1 : ℕ) : ℚ) ^ 2 := by
          exact_mod_cast Nat.pow_le_pow_left hm_le 2
        have hcut0 := hstrict 0 (Nat.zero_le 0)
        rw [Nat.add_zero] at hcut0
        have hn1_pos : (0 : ℚ) < ((orbN A₀ M₀ k - 1 : ℕ) : ℚ) ^ 2 := by
          have := (orb_gap_two_of_ge_six hA₀ h6 k).1
          have : 0 < orbN A₀ M₀ k - 1 := by omega
          positivity
        have hlt_inv : ((orbN A₀ M₀ k - 1 : ℕ) : ℚ) ^ 2 < 1 / orbR A₀ M₀ k := by
          rw [lt_div_iff₀ hr_pos]
          have := (lt_div_iff₀ hn1_pos).mp hcut0
          linarith
        linarith
    subst hm_eq
    rw [greedyUnitFractionRem, if_neg (not_le.mpr hr_pos)]
    dsimp only
    rw [hpick, Nat.cast_pow, orbR_step hA₀ hM₀ k, Nat.add_zero]
  | succ t ih =>
    have hr_pos : 0 < orbR A₀ M₀ k := orbR_pos hA₀ hM₀ k
    obtain ⟨m, _, _, hpick, hge, hmin⟩ :=
      least_sqAvail_root (orbPrefixSet A₀ M₀ k) hr_pos
    have hnk_not : orbN A₀ M₀ k ∉ orbPrefixSet A₀ M₀ k := by
      unfold orbPrefixSet
      simp only [mem_image, mem_range, not_exists, not_and]
      intro j hjk heq
      exact (ne_of_lt ((orbN_strictMono hA₀ h6) hjk)) heq
    have hm_eq : m = orbN A₀ M₀ k := by
      apply le_antisymm
      · by_contra! hgt
        have hlo := orbR_lo hA₀ hM₀ k
        have hnk_ge : 1 / orbR A₀ M₀ k ≤ (orbN A₀ M₀ k : ℚ) ^ 2 := by
          have hn2_pos : (0 : ℚ) < (orbN A₀ M₀ k : ℚ) ^ 2 := by
            have : (0 : ℚ) < orbN A₀ M₀ k := Nat.cast_pos.mpr (orbN_pos A₀ M₀ k)
            positivity
          rw [div_le_iff₀ hr_pos]
          have := (div_lt_iff₀ hn2_pos).mp hlo
          linarith
        exact (hmin (orbN A₀ M₀ k) hgt hnk_not).not_ge hnk_ge
      · by_contra! hlt
        have hm_le : m ≤ orbN A₀ M₀ k - 1 := by omega
        have hm_sq_le : (m : ℚ) ^ 2 ≤ ((orbN A₀ M₀ k - 1 : ℕ) : ℚ) ^ 2 := by
          exact_mod_cast Nat.pow_le_pow_left hm_le 2
        have hcut0 := hstrict 0 (Nat.zero_le _)
        rw [Nat.add_zero] at hcut0
        have hn1_pos : (0 : ℚ) < ((orbN A₀ M₀ k - 1 : ℕ) : ℚ) ^ 2 := by
          have := (orb_gap_two_of_ge_six hA₀ h6 k).1
          have : 0 < orbN A₀ M₀ k - 1 := by omega
          positivity
        have hlt_inv : ((orbN A₀ M₀ k - 1 : ℕ) : ℚ) ^ 2 < 1 / orbR A₀ M₀ k := by
          rw [lt_div_iff₀ hr_pos]
          have := (lt_div_iff₀ hn1_pos).mp hcut0
          linarith
        linarith
    subst hm_eq
    rw [greedyUnitFractionRem, if_neg (not_le.mpr hr_pos)]
    dsimp only
    rw [hpick, sqAvail_diff, orbPrefixSet_succ, Nat.cast_pow, orbR_step hA₀ hM₀ k]
    have hstrict' : ∀ j ≤ t,
        orbR A₀ M₀ (k + 1 + j) < 1 / ((orbN A₀ M₀ (k + 1 + j) - 1 : ℕ) : ℚ) ^ 2 := by
      intro j hj
      rw [show k + 1 + j = k + (j + 1) by omega]
      exact hstrict (j + 1) (by omega)
    rw [show k + (t + 1) + 1 = k + 1 + t + 1 by omega]
    exact ih (k + 1) hstrict'

/-- **Direct Parametric Upstream Orbit Transfer**:
Whenever a seed `(A₀, M₀)` with `6 ≤ orbN A₀ M₀ 0` avoids boundary hits up to index `t`,
`greedyUnitFractionRem {d | IsSquare d} (A₀ / M₀²) t = orbR A₀ M₀ (t + 1) > 0`. -/
theorem upstream_orbit_rem_eq {A₀ M₀ : ℕ} (hA₀ : 0 < A₀) (hM₀ : 0 < M₀)
    (h6 : 6 ≤ orbN A₀ M₀ 0) (t : ℕ)
    (hstrict : ∀ j ≤ t, orbR A₀ M₀ j < 1 / ((orbN A₀ M₀ j - 1 : ℕ) : ℚ) ^ 2) :
    greedyUnitFractionRem {d : ℕ | IsSquare d} ((A₀ : ℚ) / (M₀ : ℚ) ^ 2) t =
      orbR A₀ M₀ (t + 1) ∧
      0 < greedyUnitFractionRem {d : ℕ | IsSquare d} ((A₀ : ℚ) / (M₀ : ℚ) ^ 2) t := by
  have h0 : SqAvail (orbPrefixSet A₀ M₀ 0) = {d : ℕ | IsSquare d} := by
    unfold orbPrefixSet
    simp [sqAvail_empty]
  have hr0 : orbR A₀ M₀ 0 = (A₀ : ℚ) / (M₀ : ℚ) ^ 2 := rfl
  have heq := orb_sqAvail_transfer hA₀ hM₀ h6 0 t
    (fun j hj => by rw [Nat.zero_add]; exact hstrict j hj)
  rw [h0, hr0, Nat.zero_add] at heq
  exact ⟨heq, heq ▸ orbR_pos hA₀ hM₀ (t + 1)⟩

/-- At any boundary hit `orbR (i + 1) = 1 / (orbN (i + 1) - 1)²`, the shifted root divides
`orbM (i + 1)` and `orbN i` divides `orbHist i * orbG i`. -/
theorem orb_hit_divisibility {A₀ M₀ : ℕ} (hA₀ : 0 < A₀) (hM₀ : 0 < M₀)
    (h6 : 6 ≤ orbN A₀ M₀ 0) (i : ℕ)
    (hhit : orbR A₀ M₀ (i + 1) = 1 / ((orbN A₀ M₀ (i + 1) - 1 : ℕ) : ℚ) ^ 2) :
    (orbN A₀ M₀ (i + 1) - 1) ∣ orbM A₀ M₀ (i + 1) ∧
      orbN A₀ M₀ i ∣ orbHist A₀ M₀ i * orbG A₀ M₀ i := by
  let k := orbN A₀ M₀ (i + 1) - 1
  have hk_pos : 0 < k := by
    have := (orb_gap_two_of_ge_six hA₀ h6 (i + 1)).1
    omega
  have hm_pos := orbM_pos (A₀ := A₀) hM₀ (i + 1)
  have he : orbA A₀ M₀ (i + 1) * k ^ 2 = (orbM A₀ M₀ (i + 1)) ^ 2 := by
    unfold orbR at hhit
    have hmQ : (0 : ℚ) < (orbM A₀ M₀ (i + 1) : ℚ) ^ 2 := by
      have : (0 : ℚ) < orbM A₀ M₀ (i + 1) := Nat.cast_pos.mpr hm_pos
      positivity
    have hkQ : (0 : ℚ) < (k : ℚ) ^ 2 := by
      have : (0 : ℚ) < k := Nat.cast_pos.mpr hk_pos
      positivity
    have hq := (div_eq_div_iff hmQ.ne' hkQ.ne').mp hhit
    rw [one_mul] at hq
    exact_mod_cast hq
  have hdvd_M : k ∣ orbM A₀ M₀ (i + 1) := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [← he]
    exact dvd_mul_left _ _
  have h2 : (orbN A₀ M₀ i) ^ 2 ∣
      (orbM A₀ M₀ i * k) ^ 2 + (orbM A₀ M₀ (i + 1)) ^ 2 := by
    refine ⟨orbA A₀ M₀ i * k ^ 2, ?_⟩
    rw [← he, mul_pow, ← add_mul, add_comm ((orbM A₀ M₀ i) ^ 2), orbA_step hA₀ i]
    ring
  have hn_dvd : (orbN A₀ M₀ i) ^ 2 ∣ (orbM A₀ M₀ (i + 1)) ^ 2 := by
    rw [orbM_step, mul_pow]
    exact dvd_mul_left _ _
  have hd : orbN A₀ M₀ i ∣ orbM A₀ M₀ i * k :=
    (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
      ((Nat.dvd_add_iff_left hn_dvd).mpr h2)
  have hov : orbN A₀ M₀ i ∣ orbHist A₀ M₀ i * orbG A₀ M₀ i := by
    unfold orbHist orbG
    have hstep1 : orbN A₀ M₀ i ∣ ((orbN A₀ M₀ i).gcd (orbM A₀ M₀ i)) * k := by
      rw [← Nat.gcd_mul_right]
      exact Nat.dvd_gcd (dvd_mul_right _ _) hd
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left _ _) hstep1
  exact ⟨hdvd_M, hov⟩

/-- Telescoping identity along `orbR`: `A₀ / M₀² = orbR k + ∑_{m ∈ orbPrefixSet k} 1 / m²`. -/
lemma orbR_telescope {A₀ M₀ : ℕ} (hA₀ : 0 < A₀) (hM₀ : 0 < M₀)
    (h6 : 6 ≤ orbN A₀ M₀ 0) (k : ℕ) :
    ((A₀ : ℚ) / (M₀ : ℚ) ^ 2) =
      orbR A₀ M₀ k + ∑ m ∈ orbPrefixSet A₀ M₀ k, 1 / (m : ℚ) ^ 2 := by
  induction k with
  | zero =>
    unfold orbPrefixSet
    simp [orbR, orbA, orbM, orbState]
  | succ k ih =>
    have hnot : orbN A₀ M₀ k ∉ orbPrefixSet A₀ M₀ k := by
      unfold orbPrefixSet
      simp only [mem_image, mem_range, not_exists, not_and]
      intro j hjk heq
      exact (ne_of_lt ((orbN_strictMono hA₀ h6) hjk)) heq
    rw [← orbPrefixSet_succ, sum_insert hnot, ih, ← orbR_step hA₀ hM₀ k]
    ring

/-- Every boundary hit at `i + 1` produces an exact finite distinct reciprocal-square
expansion of `A₀ / M₀²` of cardinality `i + 2`. -/
lemma orb_hit_finite_expansion {A₀ M₀ : ℕ} (hA₀ : 0 < A₀) (hM₀ : 0 < M₀)
    (h6 : 6 ≤ orbN A₀ M₀ 0) (i : ℕ)
    (hhit : orbR A₀ M₀ (i + 1) = 1 / ((orbN A₀ M₀ (i + 1) - 1 : ℕ) : ℚ) ^ 2) :
    let s := insert (orbN A₀ M₀ (i + 1) - 1) (orbPrefixSet A₀ M₀ (i + 1))
    orbN A₀ M₀ (i + 1) - 1 ∉ orbPrefixSet A₀ M₀ (i + 1) ∧
      (∀ m ∈ s, 0 < m) ∧
      ((A₀ : ℚ) / (M₀ : ℚ) ^ 2) = ∑ m ∈ s, 1 / (m : ℚ) ^ 2 := by
  intro s
  have hnot : orbN A₀ M₀ (i + 1) - 1 ∉ orbPrefixSet A₀ M₀ (i + 1) := by
    unfold orbPrefixSet
    simp only [mem_image, mem_range, not_exists, not_and]
    intro j hji heq
    have hle_i : orbN A₀ M₀ j ≤ orbN A₀ M₀ i :=
      (orbN_strictMono hA₀ h6).monotone (by omega)
    have hgap := (orb_gap_two_of_ge_six hA₀ h6 i).2
    omega
  have hpos : ∀ m ∈ s, 0 < m := by
    intro m hm
    rcases mem_insert.mp hm with rfl | hmp
    · have := (orb_gap_two_of_ge_six hA₀ h6 (i + 1)).1
      omega
    · unfold orbPrefixSet at hmp
      obtain ⟨j, _, rfl⟩ := mem_image.mp hmp
      exact orbN_pos A₀ M₀ j
  have hsum : ((A₀ : ℚ) / (M₀ : ℚ) ^ 2) = ∑ m ∈ s, 1 / (m : ℚ) ^ 2 := by
    rw [orbR_telescope hA₀ hM₀ h6 (i + 1), hhit]
    change _ = ∑ m ∈ insert (orbN A₀ M₀ (i + 1) - 1) (orbPrefixSet A₀ M₀ (i + 1)),
      1 / (m : ℚ) ^ 2
    rw [sum_insert hnot]
  exact ⟨hnot, hpos, hsum⟩

/-- **Parametric Multi-Seed Disproof Theorem via Eventual Hit Avoidance**:
If *any* positive seed `(A₀, M₀)` with `6 ≤ orbN A₀ M₀ 0` eventually avoids boundary hits
`orbR (i + 1) < 1 / (orbN (i + 1) - 1)²` (in particular, if eventually
`orbHist i * orbG i < orbN i` or `¬ (orbN (i + 1) - 1 ∣ orbM (i + 1))`), then
`¬ type_of% @Erdos282.erdos_282.variants.sq`. -/
theorem disproof_of_parametric_hit_avoidance {A₀ M₀ : ℕ} (hA₀ : 0 < A₀) (hM₀ : 0 < M₀)
    (h6 : 6 ≤ orbN A₀ M₀ 0)
    (hevent : ∀ᶠ i in atTop,
      orbR A₀ M₀ (i + 1) < 1 / ((orbN A₀ M₀ (i + 1) - 1 : ℕ) : ℚ) ^ 2) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hevent
  let A' := orbA A₀ M₀ (k₀ + 1)
  let M' := orbM A₀ M₀ (k₀ + 1)
  have hA' : 0 < A' := orbA_pos hA₀ (k₀ + 1)
  have hM' : 0 < M' := orbM_pos hM₀ (k₀ + 1)
  have hshift_N (j : ℕ) : orbN A' M' j = orbN A₀ M₀ (k₀ + 1 + j) := by
    unfold orbN
    rw [orbState_shift]
  have hshift_R (j : ℕ) : orbR A' M' j = orbR A₀ M₀ (k₀ + 1 + j) := by
    unfold orbR orbA orbM
    rw [orbState_shift]
  have h6' : 6 ≤ orbN A' M' 0 := by
    rw [hshift_N 0, Nat.add_zero]
    exact (orb_gap_two_of_ge_six hA₀ h6 (k₀ + 1)).1
  have hstrict' (j : ℕ) : orbR A' M' j < 1 / ((orbN A' M' j - 1 : ℕ) : ℚ) ^ 2 := by
    rw [hshift_R j, hshift_N j, show k₀ + 1 + j = (k₀ + j) + 1 by omega]
    exact hk₀ (k₀ + j) (by omega)
  let x : ℚ := (A' : ℚ) / (M' : ℚ) ^ 2
  have hx_mem : (x : ℝ) ∈ Set.Ico 0 (Real.pi ^ 2 / 6 - 1) ∪ Set.Ico 1 (Real.pi ^ 2 / 6) := by
    left
    have hx_nonneg : (0 : ℝ) ≤ (x : ℝ) := by
      have : (0 : ℚ) ≤ x := (orbR_pos hA' hM' 0).le
      exact_mod_cast this
    have hx_le : x < 1 / 25 := by
      have hcut0 := hstrict' 0
      have h5 : (25 : ℚ) ≤ ((orbN A' M' 0 - 1 : ℕ) : ℚ) ^ 2 := by
        have h5n : 5 ≤ orbN A' M' 0 - 1 := by omega
        have h25n : 25 ≤ (orbN A' M' 0 - 1) ^ 2 := by nlinarith
        exact_mod_cast h25n
      have hle_inv : 1 / ((orbN A' M' 0 - 1 : ℕ) : ℚ) ^ 2 ≤ 1 / 25 :=
        one_div_le_one_div_of_le (by norm_num) h5
      exact lt_of_lt_of_le hcut0 hle_inv
    have hxR_lt : (x : ℝ) < ((1 / 25 : ℚ) : ℝ) := Rat.cast_lt.mpr hx_le
    norm_num at hxR_lt
    refine ⟨hx_nonneg, ?_⟩
    nlinarith [Real.pi_gt_three]
  intro hsq
  have hev0 := hsq x hx_mem
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev0
  have hposT :=
    (upstream_orbit_rem_eq hA' hM' h6' T (fun j _ => hstrict' j)).2
  have hzeroT : greedyUnitFractionRem {n : ℕ | IsSquare n} x T = 0 := hT T le_rfl
  linarith

/-- Corollary: eventual `orbHist i * orbG i < orbN i` on any seed with `6 ≤ orbN 0`
disproves `Erdos282.erdos_282.variants.sq`. -/
theorem disproof_of_parametric_overlap {A₀ M₀ : ℕ} (hA₀ : 0 < A₀) (hM₀ : 0 < M₀)
    (h6 : 6 ≤ orbN A₀ M₀ 0)
    (hover : ∀ᶠ i in atTop, orbHist A₀ M₀ i * orbG A₀ M₀ i < orbN A₀ M₀ i) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  apply disproof_of_parametric_hit_avoidance hA₀ hM₀ h6
  filter_upwards [hover] with i hi
  have hn1 : 1 < orbN A₀ M₀ (i + 1) := by
    have := (orb_gap_two_of_ge_six hA₀ h6 (i + 1)).1
    omega
  refine lt_of_le_of_ne (orbR_hi hA₀ hM₀ (i + 1) hn1) fun heq => ?_
  have hdvd := (orb_hit_divisibility hA₀ hM₀ h6 i heq).2
  have hh_pos : 0 < orbHist A₀ M₀ i :=
    Nat.gcd_pos_of_pos_left _ (orbN_pos A₀ M₀ i)
  have hg_pos : 0 < orbG A₀ M₀ i :=
    Nat.gcd_pos_of_pos_left _ (orbN_pos A₀ M₀ i)
  exact hi.not_ge (Nat.le_of_dvd (Nat.mul_pos hh_pos hg_pos) hdvd)

/-- Initialization properties of the inert-prime seed `1 / p = p / p²` for `p ≥ 31`. -/
lemma inert_seed_init {p : ℕ} (hp : p.Prime) (hp31 : 31 ≤ p) :
    orbR p p 0 = 1 / (p : ℚ) ∧
      6 ≤ orbN p p 0 ∧
      orbR p p 0 < 1 / ((orbN p p 0 - 1 : ℕ) : ℚ) ^ 2 ∧
      ((1 / (p : ℚ) : ℚ) : ℝ) ∈
        Set.Ico 0 (Real.pi ^ 2 / 6 - 1) ∪ Set.Ico 1 (Real.pi ^ 2 / 6) := by
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hr0 : orbR p p 0 = 1 / (p : ℚ) := by
    unfold orbR orbA orbM orbState
    dsimp only
    field_simp [hpQ]
  have hdiv_self : p ^ 2 / p = p := by
    rw [sq, Nat.mul_div_cancel _ hp.pos]
  have hsqrt5 : 5 ≤ Nat.sqrt p := by
    rw [Nat.le_sqrt]
    omega
  have hn0_eq : orbN p p 0 = Nat.sqrt p + 1 := by
    unfold orbN stepRoot orbState
    dsimp only
    rw [hdiv_self]
  have h6 : 6 ≤ orbN p p 0 := by omega
  have hsq_lt : (Nat.sqrt p) ^ 2 < p := by
    have hle : (Nat.sqrt p) ^ 2 ≤ p := by
      rw [sq]
      exact Nat.sqrt_le p
    refine lt_of_le_of_ne hle fun heq => ?_
    have hdvd : Nat.sqrt p ∣ p := ⟨Nat.sqrt p, by rw [← sq, heq]⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hself
    · omega
    · have : 25 ≤ (Nat.sqrt p) ^ 2 := by nlinarith
      nlinarith
  have hstrict0 : orbR p p 0 < 1 / ((orbN p p 0 - 1 : ℕ) : ℚ) ^ 2 := by
    rw [hr0, hn0_eq, Nat.add_sub_cancel]
    have hs_pos : (0 : ℚ) < ((Nat.sqrt p : ℕ) : ℚ) ^ 2 := by positivity
    have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
    exact one_div_lt_one_div_of_lt hs_pos (by exact_mod_cast hsq_lt)
  have hwin : ((1 / (p : ℚ) : ℚ) : ℝ) ∈
      Set.Ico 0 (Real.pi ^ 2 / 6 - 1) ∪ Set.Ico 1 (Real.pi ^ 2 / 6) := by
    left
    have hnonneg : (0 : ℝ) ≤ ((1 / (p : ℚ) : ℚ) : ℝ) := by positivity
    have hlt_half : (1 / (p : ℚ)) < 1 / 2 := by
      have hpQ_gt : (2 : ℚ) < p := by exact_mod_cast (show 2 < p by omega)
      exact one_div_lt_one_div_of_lt (by norm_num) hpQ_gt
    have hltR : ((1 / (p : ℚ) : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hlt_half
    have hhalf : (((1 / 2 : ℚ) : ℝ)) = 1 / 2 := by norm_num
    rw [hhalf] at hltR
    refine ⟨hnonneg, ?_⟩
    nlinarith [Real.pi_gt_three]
  exact ⟨hr0, h6, hstrict0, hwin⟩

/-- **Inert-Orbit Hit Multiplicity Obstruction**:
For any prime `p ≡ 3 (mod 4)` with `p ≥ 31`, any boundary hit at index `i + 1` along
the strict orbit of `1 / p` forces at least **2** indices `j ∈ range (i + 1)` to satisfy
`p ∣ orbN p p j`. -/
theorem inert_hit_requires_two_prefix_multiples {p : ℕ} (hp : p.Prime)
    (h3 : p % 4 = 3) (hp31 : 31 ≤ p) (i : ℕ)
    (hhit : orbR p p (i + 1) = 1 / ((orbN p p (i + 1) - 1 : ℕ) : ℚ) ^ 2) :
    2 ≤ ((Finset.range (i + 1)).filter (fun j => p ∣ orbN p p j)).card := by
  obtain ⟨hr0, h6, _, _⟩ := inert_seed_init hp hp31
  obtain ⟨hnot, hpos, hsum⟩ := orb_hit_finite_expansion hp.pos hp.pos h6 i hhit
  let s := insert (orbN p p (i + 1) - 1) (orbPrefixSet p p (i + 1))
  have hx_eq : (1 / (p : ℚ)) = ∑ m ∈ s, 1 / (m : ℚ) ^ 2 := by
    have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hpp : ((p : ℚ) / (p : ℚ) ^ 2) = 1 / (p : ℚ) := by field_simp [hpQ]
    rw [← hpp]
    exact hsum
  have hx_pos : (0 : ℚ) < 1 / (p : ℚ) := by
    have : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
    positivity
  have hden_p : (1 / (p : ℚ)).den = p := by
    let x : ℚ := 1 / (p : ℚ)
    have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hxdQ : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_pos.ne'
    have hx_div := rat_eq_natAbs_div_den hx_pos
    have hcrossQ : ((x.num.natAbs : ℕ) : ℚ) * (p : ℚ) = (x.den : ℚ) := by
      have heq : ((x.num.natAbs : ℕ) : ℚ) / (x.den : ℚ) = 1 / (p : ℚ) := hx_div.symm
      have h1 := (div_eq_div_iff hxdQ hpQ).mp heq
      linarith
    have hcrossN : x.num.natAbs * p = x.den := by exact_mod_cast hcrossQ
    have hdvd_den : x.num.natAbs ∣ x.den := ⟨p, hcrossN.symm⟩
    have hdvd_one : x.num.natAbs ∣ 1 := by
      rw [← x.reduced.gcd_eq_one]
      exact Nat.dvd_gcd dvd_rfl hdvd_den
    have hnum1 : x.num.natAbs = 1 := Nat.eq_one_of_dvd_one hdvd_one
    rw [hnum1, one_mul] at hcrossN
    exact hcrossN.symm
  have hodd_p : Odd (((1 / (p : ℚ)).den).factorization p) := by
    rw [hden_p, hp.factorization_self]
    exact ⟨0, rfl⟩
  obtain ⟨⟨he₀_pos, he₀_le⟩, htop3, _, _, _⟩ :=
    odd_inert_valuation_law hx_pos hpos hx_eq hp h3 hodd_p
  let e := (s.lcm id).factorization p
  let top := s.filter (fun m => m.factorization p = e)
  change 3 ≤ top.card at htop3
  have he_pos : 1 ≤ e := he₀_pos.trans he₀_le
  have htop_sub : top ⊆ s.filter (fun m => p ∣ m) := by
    intro m hm
    obtain ⟨hms, hve⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨hms, ?_⟩
    rw [hp.dvd_iff_one_le_factorization (hpos m hms).ne', hve]
    exact he_pos
  have hs_mult3 : 3 ≤ (s.filter (fun m => p ∣ m)).card :=
    htop3.trans (card_le_card htop_sub)
  have hins_sub : s.filter (fun m => p ∣ m) ⊆
      insert (orbN p p (i + 1) - 1) ((orbPrefixSet p p (i + 1)).filter (fun m => p ∣ m)) := by
    intro m hm
    obtain ⟨hms, hpm⟩ := mem_filter.mp hm
    rcases mem_insert.mp hms with rfl | hmp
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hmp, hpm⟩)
  have hcard_ins : (s.filter (fun m => p ∣ m)).card ≤
      ((orbPrefixSet p p (i + 1)).filter (fun m => p ∣ m)).card + 1 :=
    (card_le_card hins_sub).trans (card_insert_le _ _)
  have hpref2 : 2 ≤ ((orbPrefixSet p p (i + 1)).filter (fun m => p ∣ m)).card := by omega
  have himg : (orbPrefixSet p p (i + 1)).filter (fun m => p ∣ m) =
      ((Finset.range (i + 1)).filter (fun j => p ∣ orbN p p j)).image (orbN p p) := by
    ext m
    simp only [orbPrefixSet, mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hpm⟩
      exact ⟨j, ⟨hj, hpm⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hpm⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, hpm⟩
  rw [himg] at hpref2
  exact hpref2.trans card_image_le

/-- **Unconditional Mod-`p` Sparsity Prefix Positivity Theorem**:
For any prime `p ≡ 3 (mod 4)` (`p ≥ 31`) and any horizon `T : ℕ`, if at most **one**
index `j < T` satisfies `p ∣ orbN p p j`, then for every `t ≤ T`,
`greedyUnitFractionRem {d | IsSquare d} (1 / p) t = orbR p p (t + 1) > 0`. -/
theorem inert_orbit_pos_of_at_most_one_mult {p : ℕ} (hp : p.Prime)
    (h3 : p % 4 = 3) (hp31 : 31 ≤ p) (T : ℕ)
    (hsparse : ((Finset.range T).filter (fun j => p ∣ orbN p p j)).card ≤ 1) :
    ∀ t ≤ T,
      greedyUnitFractionRem {d : ℕ | IsSquare d} (1 / (p : ℚ)) t = orbR p p (t + 1) ∧
      0 < greedyUnitFractionRem {d : ℕ | IsSquare d} (1 / (p : ℚ)) t := by
  obtain ⟨hr0, h6, hstrict0, _⟩ := inert_seed_init hp hp31
  have hstrict_all : ∀ j ≤ T,
      orbR p p j < 1 / ((orbN p p j - 1 : ℕ) : ℚ) ^ 2 := by
    intro j hjT
    cases j with
    | zero => exact hstrict0
    | succ i =>
      have hn1 : 1 < orbN p p (i + 1) := by
        have := (orb_gap_two_of_ge_six hp.pos h6 (i + 1)).1
        omega
      refine lt_of_le_of_ne (orbR_hi hp.pos hp.pos (i + 1) hn1) fun heq => ?_
      have h2 := inert_hit_requires_two_prefix_multiples hp h3 hp31 i heq
      have hsub : (Finset.range (i + 1)).filter (fun r => p ∣ orbN p p r) ⊆
          (Finset.range T).filter (fun r => p ∣ orbN p p r) :=
        filter_subset_filter _ (Finset.range_mono (by omega))
      have hle1 : ((Finset.range (i + 1)).filter (fun r => p ∣ orbN p p r)).card ≤ 1 :=
        (card_le_card hsub).trans hsparse
      omega
  intro t htT
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpp : ((p : ℚ) / (p : ℚ) ^ 2) = 1 / (p : ℚ) := by field_simp [hpQ]
  rw [← hpp]
  exact upstream_orbit_rem_eq hp.pos hp.pos h6 t (fun j hjt => hstrict_all j (hjt.trans htT))

/-- **Inert-Orbit Mod-`p` Sparsity Disproof Theorem**:
If *any* prime `p ≡ 3 (mod 4)` with `p ≥ 31` has at most one multiple of `p` along its
entire strict orbit `orbN p p` (i.e. `∀ j₁ j₂, j₁ < j₂ → p ∣ orbN p p j₁ → ¬ p ∣ orbN p p j₂`),
then `1 / p` never terminates under `greedyUnitFractionRem {d | IsSquare d}`, disproving
`Erdos282.erdos_282.variants.sq`. -/
theorem disproof_of_inert_orbit_at_most_one_mult {p : ℕ} (hp : p.Prime)
    (h3 : p % 4 = 3) (hp31 : 31 ≤ p)
    (hunique : ∀ j₁ j₂ : ℕ, j₁ < j₂ → p ∣ orbN p p j₁ → ¬ p ∣ orbN p p j₂) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  obtain ⟨_, _, _, hwin⟩ := inert_seed_init hp hp31
  have hcard_le1 : ∀ T : ℕ,
      ((Finset.range T).filter (fun j => p ∣ orbN p p j)).card ≤ 1 := by
    intro T
    rw [Finset.card_le_one_iff]
    intro a b ha hb
    have hpa : p ∣ orbN p p a := (mem_filter.mp ha).2
    have hpb : p ∣ orbN p p b := (mem_filter.mp hb).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hunique a b hlt hpa hpb
    · exact hunique b a hgt hpb hpa
  intro hsq
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hsq (1 / (p : ℚ)) hwin)
  have hposT := (inert_orbit_pos_of_at_most_one_mult hp h3 hp31 T (hcard_le1 T) T le_rfl).2
  have hzeroT : greedyUnitFractionRem {n : ℕ | IsSquare n} (1 / (p : ℚ)) T = 0 :=
    hT T le_rfl
  linarith

/-- Contrapositive necessity: if `Erdos282.erdos_282.variants.sq` holds, then for *every*
prime `p ≡ 3 (mod 4)` with `p ≥ 31`, the strict orbit `orbN p p` of `1 / p` must hit
at least **two** distinct indices divisible by `p`. -/
theorem necessary_two_inert_orbit_multiples
    (hsq : type_of% @Erdos282.erdos_282.variants.sq)
    {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) (hp31 : 31 ≤ p) :
    ∃ j₁ j₂ : ℕ, j₁ < j₂ ∧ p ∣ orbN p p j₁ ∧ p ∣ orbN p p j₂ := by
  by_contra! hno
  exact disproof_of_inert_orbit_at_most_one_mult hp h3 hp31 hno hsq

end SqInertStrictOrbit

#print axioms SqInertStrictOrbit.orbM_step
#print axioms SqInertStrictOrbit.orbN_pos
#print axioms SqInertStrictOrbit.orbM_pos
#print axioms SqInertStrictOrbit.orb_ceiling
#print axioms SqInertStrictOrbit.orbA_pos
#print axioms SqInertStrictOrbit.orbA_step
#print axioms SqInertStrictOrbit.orb_floor_bound
#print axioms SqInertStrictOrbit.orbState_shift
#print axioms SqInertStrictOrbit.orbR_pos
#print axioms SqInertStrictOrbit.orbR_step
#print axioms SqInertStrictOrbit.orbR_lo
#print axioms SqInertStrictOrbit.orbR_hi
#print axioms SqInertStrictOrbit.orb_growth
#print axioms SqInertStrictOrbit.orb_gap_two_of_ge_six
#print axioms SqInertStrictOrbit.orbN_strictMono
#print axioms SqInertStrictOrbit.orbPrefixSet_succ
#print axioms SqInertStrictOrbit.orb_sqAvail_transfer
#print axioms SqInertStrictOrbit.upstream_orbit_rem_eq
#print axioms SqInertStrictOrbit.orb_hit_divisibility
#print axioms SqInertStrictOrbit.orbR_telescope
#print axioms SqInertStrictOrbit.orb_hit_finite_expansion
#print axioms SqInertStrictOrbit.disproof_of_parametric_hit_avoidance
#print axioms SqInertStrictOrbit.disproof_of_parametric_overlap
#print axioms SqInertStrictOrbit.inert_seed_init
#print axioms SqInertStrictOrbit.inert_hit_requires_two_prefix_multiples
#print axioms SqInertStrictOrbit.inert_orbit_pos_of_at_most_one_mult
#print axioms SqInertStrictOrbit.disproof_of_inert_orbit_at_most_one_mult
#print axioms SqInertStrictOrbit.necessary_two_inert_orbit_multiples
