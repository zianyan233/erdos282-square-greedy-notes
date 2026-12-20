import GreedyTransfer

/-!
# Shifted gcds along a strict reciprocal-square orbit

This module uses the type of the upstream question and the orbit lemma in
GreedyTransfer. The auxiliary process always rounds strictly up, so it is
infinite unconditionally. Its integer recurrence uses neither reduction
of fractions nor a stopping test.
-/

open Erdos282 Filter Real

namespace OMA.StrictOrbit

def root (s : ℕ × ℕ) : ℕ := Nat.sqrt (s.2^2 / s.1) + 1

def state : ℕ → ℕ × ℕ
  | 0 => (2, 2^44)
  | i+1 =>
    let s := state i
    (s.1 * root s ^ 2 - s.2^2, s.2 * root s)

def A (i : ℕ) := (state i).1
def M (i : ℕ) := (state i).2
def n (i : ℕ) := root (state i)
def r (i : ℕ) : ℚ := (A i : ℚ) / (M i : ℚ)^2
def g (i : ℕ) := (n i).gcd (n (i+1) - 1)

theorem m_step (i : ℕ) : M (i+1) = M i * n i := rfl

theorem n_pos (i : ℕ) : 0 < n i := Nat.succ_pos _

theorem m_pos (i : ℕ) : 0 < M i := by
  induction i with
  | zero => exact (show 0 < (2:ℕ)^44 by norm_num)
  | succ i ih => rw [m_step]; exact Nat.mul_pos ih (n_pos _)

theorem ceiling (i : ℕ) (ha : 0 < A i) :
    M i ^ 2 < A i * n i ^ 2 := by
  rw [mul_comm]
  exact (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_sqrt' _)

theorem a_pos (i : ℕ) : 0 < A i := by
  induction i with
  | zero => exact (show 0 < (2:ℕ) by decide)
  | succ i ih => exact Nat.sub_pos_of_lt (ceiling i ih)

theorem a_step (i : ℕ) : A (i+1) + M i ^ 2 = A i * n i ^ 2 := by
  exact Nat.sub_add_cancel (ceiling i (a_pos i)).le

theorem floor_bound (i : ℕ) : A i * (n i - 1)^2 ≤ M i ^ 2 := by
  rw [mul_comm, ← Nat.le_div_iff_mul_le (a_pos i)]
  change (Nat.sqrt (M i ^ 2 / A i) + 1 - 1)^2 ≤ M i ^ 2 / A i
  rw [Nat.add_sub_cancel, pow_two]
  exact Nat.sqrt_le _

theorem growth_aux (i k : ℕ) (hi : 4 ≤ n i)
    (hu : M (i+1) ^ 2 ≤ A (i+1) * k ^ 2) : n i ^ 3 < 4 * k ^ 2 := by
  have h : n i ^ 2 < 2 * (n i - 1)^2 := by
    have h1 : n i = n i - 1 + 1 := by omega
    have h2 : 3 ≤ n i - 1 := by omega
    conv_lhs => rw [h1]
    nlinarith
  have h1 : A i * n i ^ 2 < 2 * M i ^ 2 := by
    have := Nat.mul_lt_mul_of_pos_left h (a_pos i)
    nlinarith only [this, floor_bound i]
  have h2 : A (i+1) ≤ 2 * A i * n i := by
    have h3 : (n i)^2 ≤ (n i - 1)^2 + 2 * n i := by
      have he : n i = n i - 1 + 1 := by omega
      conv_lhs => rw [he]
      nlinarith
    nlinarith only [Nat.mul_le_mul_left (A i) h3, floor_bound i, a_step i]
  apply Nat.lt_of_mul_lt_mul_left (a := A i * n i)
  calc
    A i * n i * n i ^ 3 = A i * n i ^ 2 * n i ^ 2 := by ring
    _ < 2 * M i ^ 2 * n i ^ 2 := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    _ = 2 * M (i+1) ^ 2 := by rw [m_step]; ring
    _ ≤ 2 * (A (i+1) * k ^ 2) := Nat.mul_le_mul_left 2 hu
    _ ≤ 2 * (2 * A i * n i * k ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
    _ = _ := by ring

theorem growth (i : ℕ) (hi : 4 ≤ n i) : n i ^ 3 < 4 * n (i+1) ^ 2 :=
  growth_aux i _ hi (ceiling _ (a_pos _)).le

theorem jump (i : ℕ) (hi : 2^42 ≤ n i) : 16^5 * n i < n (i+1) := by
  have h := growth i (by omega)
  by_contra! hle
  have hh : 4 * (16^5 * n i)^2 ≤ n i ^ 3 := by
    calc
      _ = 2^42 * n i ^ 2 := by ring
      _ ≤ n i * n i ^ 2 := Nat.mul_le_mul_right _ hi
      _ = _ := by ring
  exact h.not_ge ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hle 2)).trans hh)

theorem large (i : ℕ) : 2^42 ≤ n i := by
  induction i with
  | zero =>
    change 2^42 ≤ Nat.sqrt (((2:ℕ)^44)^2 / 2) + 1
    apply Nat.le_succ_of_le
    rw [Nat.le_sqrt]
    norm_num
  | succ i ih =>
    have := jump i ih
    omega

theorem rising : StrictMono n := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := jump i (large i)
  omega

theorem height (i : ℕ) : M i ≤ 4^i * n i ^ 2 := by
  induction i with
  | zero =>
    change 2^44 ≤ 4^0 * n 0 ^ 2
    have h := Nat.pow_le_pow_left (large 0) 2
    norm_num at h ⊢
    omega
  | succ i ih =>
    have h := growth i (by have := large i; omega)
    calc
      M (i+1) = M i * n i := m_step i
      _ ≤ 4^i * n i ^ 2 * n i := Nat.mul_le_mul_right _ ih
      _ = 4^i * n i ^ 3 := by ring
      _ ≤ 4^i * (4 * n (i+1) ^ 2) := Nat.mul_le_mul_left _ h.le
      _ = _ := by ring

theorem exponential (i : ℕ) : (4 * (4^i)^2)^5 ≤ n i := by
  induction i with
  | zero => have := large 0; norm_num; omega
  | succ i ih =>
    calc
      _ = 16^5 * (4 * (4^i)^2)^5 := by ring
      _ ≤ 16^5 * n i := Nat.mul_le_mul_left _ ih
      _ ≤ _ := (jump i (large i)).le


/-- If two inverse squares sum to a/B², the product of their two
coprime cofactors divides B. There is no minimality assumption on B. -/
theorem pair_dvd {a B x y : ℕ} (hx : 0 < x)
    (he : a * x^2 * y^2 = B^2 * (x^2 + y^2)) :
    x * y ∣ B * (x.gcd y)^2 := by
  obtain ⟨u,v,hc,hx',hy'⟩ := Nat.exists_coprime x y
  generalize hg : x.gcd y = d at hx' hy' ⊢
  have hd : 0 < d := by
    by_contra! hh
    simp [show d = 0 by omega] at hx'
    omega
  have h : B^2 * (u^2 + v^2) = a * d^2 * (u*v)^2 := by
    rw [hx', hy'] at he
    apply Nat.eq_of_mul_eq_mul_left (show 0 < d^2 by positivity)
    linear_combination -he
  have hdvd : (u*v)^2 ∣ (u^2 + v^2) * B^2 := by
    rw [mul_comm (u^2 + v^2) (B^2), h]
    exact dvd_mul_left _ _
  have hu : (u^2).Coprime (u^2 + v^2) := by
    rw [add_comm, Nat.coprime_add_self_right]
    exact hc.pow _ _
  have hv : (v^2).Coprime (u^2 + v^2) := by
    rw [Nat.coprime_add_self_right]
    exact hc.symm.pow _ _
  have hcop : ((u*v)^2).Coprime (u^2 + v^2) := by
    rw [mul_pow]
    exact hu.mul_left hv
  have huv := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (hcop.dvd_of_dvd_mul_left hdvd)
  rw [hx', hy', show u*d*(v*d) = u*v*d^2 by ring]
  exact mul_dvd_mul huv (dvd_refl _)

theorem r_step (i : ℕ) : r i - 1/(n i : ℚ)^2 = r (i+1) := by
  have h : (A (i+1) : ℚ) + (M i : ℚ)^2 = (A i : ℚ) * (n i : ℚ)^2 := by
    exact_mod_cast a_step i
  have hm := m_pos i
  have hn := n_pos i
  unfold r
  rw [m_step, Nat.cast_mul]
  field_simp
  nlinarith only [h]

theorem r_pos (i : ℕ) : 0 < r i := by
  have ha := a_pos i
  have hm := m_pos i
  unfold r
  positivity

theorem r_lo (i : ℕ) : 1/(n i : ℚ)^2 < r i := by
  linarith only [r_pos (i+1), r_step i]

theorem one_lt (i : ℕ) : 1 < n i := by
  have := large i
  omega

theorem r_hi (i : ℕ) : r i ≤ 1/((n i : ℚ)-1)^2 := by
  have h : 1 < (n i : ℚ) := by exact_mod_cast one_lt i
  have hm := m_pos i
  unfold r
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← Nat.cast_one (R := ℚ), ← Nat.cast_sub (one_lt i).le]
  exact_mod_cast floor_bound i

theorem window (i : ℕ) :
    (r i : ℝ) ∈ Set.Ico 0 (π^2/6-1) ∪ Set.Ico 1 (π^2/6) := by
  have h : (4:ℚ) ≤ n i := by
    exact_mod_cast (show 4 ≤ n i by have := large i; omega)
  have hr : r i ≤ 1/9 := by
    apply (r_hi i).trans
    have hpos : 0 < (n i : ℚ)-1 := by linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine Or.inl ⟨by exact_mod_cast (r_pos i).le, ?_⟩
  have hh : (r i : ℝ) ≤ 1/9 := by
    have hl : (r i : ℝ) ≤ ((1/9 : ℚ) : ℝ) := by exact_mod_cast hr
    norm_num at hl
    exact hl
  nlinarith [Real.pi_gt_three]

/-- An ordinary equality at the next input forces a large gcd of two
adjacent outputs in the strict process. The factor 16^i is explicit. -/
theorem spike_bound (i : ℕ)
    (hit : r (i+1) = 1/((n (i+1) : ℚ)-1)^2) :
    n i < 4 * (4^i)^2 * g i ^ 4 := by
  let k := n (i+1) - 1
  have hk : 0 < k := Nat.sub_pos_of_lt (one_lt _)
  have hnk : (k:ℚ) = (n (i+1):ℚ)-1 := by
    dsimp [k]; rw [Nat.cast_sub (one_lt _).le, Nat.cast_one]
  have he : A i * n i ^ 2 * k^2 = M i ^ 2 * (n i ^ 2 + k^2) := by
    have hr : (A i:ℚ)/(M i:ℚ)^2 = 1/(n i:ℚ)^2 + 1/(k:ℚ)^2 := by
      rw [hnk, ← hit, ← r_step]
      unfold r
      ring
    have hm := m_pos i
    have hn := n_pos i
    have h : (A i:ℚ) * (n i:ℚ)^2 * (k:ℚ)^2 =
        (M i:ℚ)^2 * ((n i:ℚ)^2 + (k:ℚ)^2) := by
      field_simp at hr
      linarith only [hr]
    exact_mod_cast h
  have hm := m_pos i
  have hg : 0 < g i := Nat.gcd_pos_of_pos_left _ (n_pos i)
  have hp : n i * k ≤ M i * g i ^ 2 :=
    Nat.le_of_dvd (by positivity) (pair_dvd (n_pos i) he)
  have hj : k ≤ 4^i * n i * g i ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ (n_pos i)
    exact hp.trans ((Nat.mul_le_mul_right _ (height i)).trans_eq (by ring))
  have hc : n i ^ 3 < 4 * k^2 := by
    have heq : A (i+1) * k^2 = M (i+1)^2 := by
      have he' : (A (i+1):ℚ)/(M (i+1):ℚ)^2 = 1/(k:ℚ)^2 := by
        rw [hnk]; exact hit
      have hp' := m_pos (i+1)
      rw [div_eq_div_iff (by positivity) (by positivity), one_mul] at he'
      exact_mod_cast he'
    exact growth_aux i k (by have := large i; omega) heq.ge
  apply Nat.lt_of_mul_lt_mul_left (a := n i ^ 2)
  calc
    _ = n i ^ 3 := by ring
    _ < 4 * k^2 := hc
    _ ≤ 4 * (4^i * n i * g i ^ 2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj 2)
    _ = _ := by ring

theorem spike (i : ℕ)
    (hit : r (i+1) = 1/((n (i+1) : ℚ)-1)^2) :
    n i < g i ^ 5 := by
  by_contra! h
  have h1 := Nat.pow_lt_pow_left (spike_bound i hit) (by decide : 5 ≠ 0)
  rw [mul_pow, show (g i ^ 4)^5 = (g i ^ 5)^4 by ring] at h1
  exact h1.not_ge ((Nat.mul_le_mul (exponential i) (Nat.pow_le_pow_left h 4)).trans_eq (by ring))

/-- The strict orbit never encounters an ordinary equality after this cut. -/
theorem avoids_after {j : ℕ} (h : ∀ i, j ≤ i → g i ^ 5 ≤ n i) (t : ℕ) :
    r (j+t+1) < 1/((n (j+t+1):ℚ)-1)^2 :=
  lt_of_le_of_ne (r_hi _) (fun he => (spike (j+t) he).not_ge (h _ (by omega)))

/-- An eventual strict upper inequality suffices, even if the ordinary process
starting at the original seed were to terminate. -/
theorem disproof_of_avoidance (h : ∀ᶠ i in atTop, r (i+1) < 1/((n (i+1):ℚ)-1)^2) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp h
  refine OMA.Transfer.disproof_of_orbit (fun t => r (j+t+1)) (fun t => n (j+t+1))
    ?_ (fun _ => one_lt _) (fun _ => r_lo _) (fun t => hj (j+t) (by omega)) ?_ (window _)
  · intro a b hab
    have he : j+a+1 = j+b+1 := rising.injective hab
    omega
  · intro t
    rw [r_step, show j+(t+1)+1 = j+t+1+1 by omega]

/-- The factor multiplying the fourth power depends only on the index. -/
theorem disproof_of_weighted_gcd
    (h : ∀ᶠ i in atTop, 4 * (4^i)^2 * g i ^ 4 ≤ n i) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  apply disproof_of_avoidance
  filter_upwards [h] with i hi
  exact lt_of_le_of_ne (r_hi _) (fun he => (spike_bound i he).not_ge hi)

theorem disproof_of_eventual_gcd (h : ∀ᶠ i in atTop, g i ^ 5 ≤ n i) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  apply disproof_of_avoidance
  filter_upwards [h] with i hi
  exact lt_of_le_of_ne (r_hi _) (fun he => (spike i he).not_ge hi)

theorem frequent_spikes (h : type_of% @Erdos282.erdos_282.variants.sq) :
    ∀ j : ℕ, ∃ i, j ≤ i ∧ n i < g i ^ 5 := by
  intro j
  by_contra! hf
  exact disproof_of_eventual_gcd (eventually_atTop.mpr ⟨j,hf⟩) h

theorem seed_value : r 0 = 1/2^87 := by
  change (2:ℚ)/((↑((2:ℕ)^44) : ℚ)^2) = _
  norm_num

theorem seed_strict : r 0 < 1/((n 0 : ℚ)-1)^2 := by
  have hn : n 0 = 12439554047902 := by
    change Nat.sqrt (((2:ℕ)^44)^2 / 2) + 1 = _
    have hx : 12439554047901 ≤ Nat.sqrt (((2:ℕ)^44)^2 / 2) := by
      rw [Nat.le_sqrt]
      norm_num
    have hy : Nat.sqrt (((2:ℕ)^44)^2 / 2) < 12439554047902 := by
      rw [Nat.sqrt_lt]
      norm_num
    omega
  rw [seed_value, hn]
  norm_num

/-- With the gcd hypothesis from index zero, the original rational itself
has strictly positive upstream remainders at every step. -/
theorem seed_positive (h : ∀ i, g i ^ 5 ≤ n i) (t : ℕ) :
    0 < greedyUnitFractionRem {k | IsSquare k} (1/2^87) t := by
  have hhi (j : ℕ) : r j < 1/((n j:ℚ)-1)^2 := by
    cases j with
    | zero => exact seed_strict
    | succ j => exact lt_of_le_of_ne (r_hi _) (fun he => (spike j he).not_ge (h j))
  rw [← seed_value, OMA.Transfer.orbit_rem r n rising.injective one_lt r_lo hhi
    r_step 0 t _ Set.Subset.rfl (fun j _ => ⟨n j, pow_two _⟩)]
  exact r_pos _

/-- Equality also forces divisibility by the shifted digit in the
unreduced denominator root. -/
theorem recycle (i : ℕ)
    (hit : r (i+1) = 1/((n (i+1) : ℚ)-1)^2) :
    n (i+1) - 1 ∣ M (i+1) := by
  have hk : 0 < n (i+1) - 1 := Nat.sub_pos_of_lt (one_lt _)
  have hm := m_pos (i+1)
  have he : A (i+1) * (n (i+1) - 1)^2 = M (i+1)^2 := by
    have he' : (A (i+1):ℚ)/(M (i+1):ℚ)^2 = 1/((↑(n (i+1) - 1 : ℕ):ℚ))^2 := by
      rw [Nat.cast_sub (one_lt _).le, Nat.cast_one]; exact hit
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul] at he'
    exact_mod_cast he'
  apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
  rw [← he]
  exact dvd_mul_left _ _

/-- The two tests can be alternated in any way after a finite prefix. -/
theorem disproof_of_either_test
    (h : ∀ᶠ i in atTop, 4 * (4^i)^2 * g i ^ 4 ≤ n i ∨ ¬ (n (i+1) - 1 ∣ M (i+1))) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  apply disproof_of_avoidance
  filter_upwards [h] with i hi
  apply lt_of_le_of_ne (r_hi _)
  intro he
  exact hi.elim (spike_bound i he).not_ge (fun h₀ => h₀ (recycle i he))

theorem frequent_joint (h : type_of% @Erdos282.erdos_282.variants.sq) :
    ∀ j : ℕ, ∃ i, j ≤ i ∧ n i < 4 * (4^i)^2 * g i ^ 4 ∧ n (i+1) - 1 ∣ M (i+1) := by
  intro j
  apply Classical.byContradiction
  intro hno
  apply disproof_of_either_test _ h
  refine eventually_atTop.mpr ⟨j,fun i hi => ?_⟩
  rcases le_or_gt (4 * (4^i)^2 * g i ^ 4) (n i) with hg | hg
  · exact Or.inl hg
  · exact Or.inr (fun hd => hno ⟨i,hi,hg,hd⟩)

def history (i : ℕ) := (n i).gcd (M i)

/-- At a hit, the part of the current root missing from the prefix
product must occur in the shifted next root, with full multiplicity. -/
theorem overlap (i : ℕ)
    (hit : r (i+1) = 1/((n (i+1) : ℚ)-1)^2) :
    n i ∣ history i * g i := by
  have hk : 0 < n (i+1) - 1 := Nat.sub_pos_of_lt (one_lt _)
  have hm := m_pos (i+1)
  have he : A (i+1) * (n (i+1) - 1)^2 = M (i+1)^2 := by
    have he' : (A (i+1):ℚ)/(M (i+1):ℚ)^2 = 1/((↑(n (i+1) - 1 : ℕ):ℚ))^2 := by
      rw [Nat.cast_sub (one_lt _).le, Nat.cast_one]; exact hit
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul] at he'
    exact_mod_cast he'
  let k := n (i+1) - 1
  have h2 : n i ^ 2 ∣ (M i * k)^2 + M (i+1)^2 := by
    refine ⟨A i * k^2, ?_⟩
    change A (i+1) * k^2 = M (i+1)^2 at he
    rw [← he, mul_pow, ← add_mul, add_comm (M i ^ 2), a_step]
    ring
  have hn : n i^2 ∣ M (i+1)^2 := by
    rw [m_step, mul_pow]
    exact dvd_mul_left _ _
  have hd : n i ∣ M i * k :=
    (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ((Nat.dvd_add_iff_left hn).mpr h2)
  exact dvd_mul_gcd_of_dvd_mul (dvd_gcd_mul_of_dvd_mul hd)

theorem disproof_of_overlap (h : ∀ᶠ i in atTop, history i * g i < n i) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  apply disproof_of_avoidance
  filter_upwards [h] with i hi
  have hh : 0 < history i := Nat.gcd_pos_of_pos_left _ (n_pos _)
  have hg : 0 < g i := Nat.gcd_pos_of_pos_left _ (n_pos _)
  exact lt_of_le_of_ne (r_hi _) (fun he =>
    hi.not_ge (Nat.le_of_dvd (Nat.mul_pos hh hg) (overlap i he)))

/-- All three conditions must recur at the same indices. -/
theorem frequent_overlap (h : type_of% @Erdos282.erdos_282.variants.sq) :
    ∀ j : ℕ, ∃ i, j ≤ i ∧ n i < 4 * (4^i)^2 * g i ^ 4 ∧
      n (i+1) - 1 ∣ M (i+1) ∧ n i ∣ history i * g i := by
  intro j
  apply Classical.byContradiction
  intro hno
  apply disproof_of_avoidance _ h
  refine eventually_atTop.mpr ⟨j, fun i hi => ?_⟩
  exact lt_of_le_of_ne (r_hi _) (fun he =>
    hno ⟨i,hi,spike_bound i he,recycle i he,overlap i he⟩)

end OMA.StrictOrbit
