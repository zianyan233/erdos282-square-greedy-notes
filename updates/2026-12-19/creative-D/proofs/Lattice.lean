import FormalConjectures.ErdosProblems.«282»

/-!
# Integer constraints on consecutive square deficits

For an ordinary square greedy step with unit remainder 1/B and chosen root n,
the deficit is n² − B. This file examines the case when that deficit is itself
a square v². The estimates concern finite blocks. Nothing here assumes that
arbitrary square greedy trajectories have square deficits.
-/

namespace OMA.SquareLattice

/-- The reciprocal 1/(n² − v²) is positive and selects the square n²
    by the ordinary greedy rule. -/
def Cell (n v : ℤ) : Prop :=
  0 < n ∧ 0 < v ∧ (n - 1)^2 < n^2 - v^2

/-- Two consecutive cells with the actual unit fraction subtracted. -/
def Step (n v m w : ℤ) : Prop :=
  Cell n v ∧ Cell m w ∧
    (1 : ℚ) / ((n : ℚ)^2 - v^2) - 1 / (n : ℚ)^2 = 1 / ((m : ℚ)^2 - w^2)

variable {h u n v m w d e g A : ℤ}

theorem unit_next_divides (hn : Cell n v) (B : ℤ)
    (hB : 0 < B)
    (heq : (1 : ℚ) / ((n : ℚ)^2 - v^2) - 1 / (n : ℚ)^2 = 1 / B) :
    v^2 * B = n^2 * (n^2 - v^2) ∧ v ∣ n^2 := by
  obtain ⟨hn, hv, hgap⟩ := hn
  have hp : 0 < n^2 - v^2 := lt_of_le_of_lt (sq_nonneg _) hgap
  have hq : (0 : ℚ) < (n : ℚ)^2 - v^2 := by exact_mod_cast hp
  have hBq : (0 : ℚ) < B := by exact_mod_cast hB
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have h : v^2 * B = n^2 * (n^2 - v^2) := by
    suffices (v : ℚ)^2 * B = n^2 * ((n : ℚ)^2 - v^2) by exact_mod_cast this
    field_simp at heq
    linarith
  refine ⟨h, (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨B + n^2, ?_⟩⟩
  linarith

/-- On the odd branch the square root of the deficit determines the
    half-integer rounding correction exactly. -/
theorem odd_step (hs : Step n v m w) (ho : Odd v) :
    v ∣ n^2 ∧ 4 * m = 4 * w^2 - v^2 + 1 ∧
      4 * v * w^2 = 4 * n^2 + v * (v - 1)^2 ∧ v^3 < 4 * w^2 := by
  obtain ⟨hn, ⟨hm, hw, hgap⟩, heq⟩ := hs
  have hB : 0 < m^2 - w^2 := lt_of_le_of_lt (sq_nonneg _) hgap
  obtain ⟨hid, hd⟩ := unit_next_divides hn (m^2 - w^2) hB (by push_cast; exact heq)
  obtain ⟨hn, hv, hngap⟩ := hn
  obtain ⟨k, hk⟩ := hd
  obtain ⟨c, hc⟩ := ho
  have hnv : v < n := by nlinarith [sq_nonneg (n - 1)]
  have hnk : n < k := by nlinarith
  have hkc : (c + 1)^2 < k := by nlinarith
  have hkc' : 0 < k - c := by nlinarith
  have hB' : m^2 - w^2 = k^2 - n^2 := by
    apply Int.eq_of_mul_eq_mul_left (show v^2 ≠ 0 by positivity)
    rw [hid, hk]
    ring
  have hm' : m = k - c := by
    rcases lt_trichotomy m (k - c) with h | h | h
    · have : m ≤ k - c - 1 := by omega
      nlinarith [mul_nonneg (show 0 ≤ k - c - 1 - m by omega)
        (show 0 ≤ k - c - 1 + m by omega), congrArg (· * k) hc]
    · exact h
    · have : k - c ≤ m - 1 := by omega
      nlinarith [mul_nonneg (show 0 ≤ m - 1 - (k - c) by omega)
        (show 0 ≤ m - 1 + (k - c) by omega), congrArg (· * k) hc]
  have hw' : w^2 = k + c^2 := by
    rw [hm'] at hB'
    nlinarith [congrArg (· * k) hc]
  refine ⟨⟨k, hk⟩, ?_, ?_, ?_⟩
  · rw [hm', hw', hc]
    ring
  · rw [hw', hk, hc]
    ring
  · have hh : v^2 < 2 * n := by nlinarith
    have hj : v^4 < 4 * n^2 := by
      nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < 2*n + v^2 by positivity)]
    apply lt_of_mul_lt_mul_left _ hv.le
    rw [hw']
    nlinarith [mul_nonneg hv.le (sq_nonneg c)]

/-- Eliminate v modulo the common factor g of the succeeding root and
    deficit root. The square divisibility on the first branch is essential. -/
theorem cubic_divisor
    (hm : 4 * m = 4 * w^2 - v^2 + 1)
    (hw : 4 * d^2 * w^2 = 4 * v * (d*v-A)^2 + d^2 * (v-1)^2)
    (hgw : g ∣ w) (hgm : g ∣ m) :
    g ∣ 2 * A * (A-d) * (A+2*d) := by
  obtain ⟨e, he⟩ := hgw
  obtain ⟨t, ht⟩ := hgm
  have hq : v^2 - 1 = 4 * g * (g*e^2 - t) := by
    rw [he, ht] at hm
    linarith
  have hx : g ∣ v * (d*v-A) * (v+1) := by
    apply (Int.pow_dvd_pow_iff two_ne_zero).mp
    refine ⟨v * d^2 * (e^2 * (v+1)^2 - 4*(g*e^2 - t)^2), ?_⟩
    rw [he] at hw
    apply Int.eq_of_mul_eq_mul_left (show (4 : ℤ) ≠ 0 by decide)
    linear_combination -v * (v+1)^2 * hw -
      v*d^2*(v^2 - 1 + 4*g*(g*e^2 - t)) * hq
  have hx' : g ∣ (d-A) * (v+1) := by
    obtain ⟨r, hr⟩ := hx
    refine ⟨r - 4 * (g*e^2 - t) * (d*(v+1)-A), ?_⟩
    linear_combination hr - (d*(v+1)-A) * hq
  have hy : g ∣ v^2 * ((d*v-A)^2 - d^2) * (v-1) := by
    refine ⟨v * d^2 * (g*e^2*(v-1) - (g*e^2 - t)*(v+1)), ?_⟩
    rw [he] at hw
    apply Int.eq_of_mul_eq_mul_left (show (4 : ℤ) ≠ 0 by decide)
    linear_combination -v*(v-1) * hw - v*d^2*(v+1) * hq
  have hy' : g ∣ A * (A+2*d) * (v-1) := by
    obtain ⟨r, hr⟩ := hy
    let B := ((d*v-A)^2-d^2)*(v-1) + d^2*(v-1) - 2*d*A
    refine ⟨r - 4*(g*e^2 - t)*B, ?_⟩
    unfold B
    linear_combination hr - (((d*v-A)^2-d^2)*(v-1) + d^2*(v-1) - 2*d*A) * hq
  obtain ⟨x, hx⟩ := hx'
  obtain ⟨y, hy⟩ := hy'
  refine ⟨-A*(A+2*d)*x - (A-d)*y, ?_⟩
  linear_combination -A*(A+2*d)*hx - (A-d)*hy


/-- Denominator of n/v, for positive v. -/
def den (n v : ℤ) : ℤ := v / (v.gcd n : ℤ)

theorem den_pos (n : ℤ) (hv : 0 < v) : 0 < den n v :=
  Int.ediv_pos_of_pos_of_dvd hv (by positivity) (Int.gcd_dvd_left v n)

theorem den_mul (n v : ℤ) : den n v * (v.gcd n : ℤ) = v :=
  Int.ediv_mul_cancel (Int.gcd_dvd_left v n)

theorem den_sq_dvd (hv : 0 < v) (hd : v ∣ n^2) : den n v ^ 2 ∣ v := by
  obtain ⟨k, hk⟩ := hd
  let a := v.gcdA n
  let b := v.gcdB n
  have h : (v.gcd n : ℤ)^2 = v * (v*a^2 + 2*n*a*b + k*b^2) := by
    rw [Int.gcd_eq_gcd_ab]
    unfold a b
    linear_combination (v.gcdB n)^2 * hk
  refine ⟨v*a^2 + 2*n*a*b + k*b^2, ?_⟩
  apply Int.eq_of_mul_eq_mul_left hv.ne'
  calc
    v*v = (den n v * (v.gcd n : ℤ))^2 := by rw [den_mul, sq]
    _ = _ := by rw [mul_pow, h]; ring

private theorem cube_bound (hu : 1 < u) (hv : 0 < v)
    (hd : 0 < d) (ha : 4*A*v = d*(u^2-1)) (hgr : u^3 < 4*v^2) :
    0 < A ∧ 4*A^3 < d^3*v := by
  have hpos : 0 < d*(u^2-1) := mul_pos hd (by nlinarith)
  have ha' : 0 < A := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg (show 4*A ≤ 0 by omega) hv.le]
  have h1 := pow_lt_pow_left₀ (show 4*A*v < d*u^2 by linarith)
    (by positivity) (show (3:ℕ) ≠ 0 by decide)
  have h2 := pow_lt_pow_left₀ hgr (by positivity) two_ne_zero
  refine ⟨ha', ?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 16*v^3 by positivity)
  linarith only [h1, mul_lt_mul_of_pos_left h2 (show 0 < d^3 by positivity)]

private theorem divisor_bound (hv : 3 ≤ v) (hd : 0 < d) (ha : 0 < A)
    (hne : A ≠ d) (hb : 4*A^3 < d^3*v)
    (hdv : g ∣ 2*A*(A-d)*(A+2*d)) : 16*g < 9*d^3*v := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hpos : 0 < 2*A*(d-A)*(A+2*d) := by
      have : 0 < d-A := by omega
      positivity
    have hg : g ≤ 2*A*(d-A)*(A+2*d) := by
      apply Int.le_of_dvd hpos
      convert Int.dvd_neg.mpr hdv using 1
      ring
    have hq := mul_le_mul_of_nonneg_right
      (show 4*A*(d-A) ≤ d^2 by nlinarith [sq_nonneg (2*A-d)])
      (show 0 ≤ A+2*d by positivity)
    linarith only [hg, hq, mul_lt_mul_of_pos_right h (show 0 < d^2 by positivity),
      mul_le_mul_of_nonneg_left hv (show 0 ≤ d^3 by positivity),
      show 0 < d^3 by positivity]
  · have : 0 < A-d := by omega
    have hg := Int.le_of_dvd (by positivity) hdv
    linarith only [hg, hb, mul_nonneg ha.le (sq_nonneg (A-4*d))]

/-- In three successive square-deficit cells with first two deficits odd,
    a large denominator is necessary in at least one of the last two ratios.
    The assumptions allow the third deficit root to be even. -/
theorem three_cells (h₁ : Step h u n v) (h₂ : Step n v m w)
    (hu : Odd u) (hv : Odd v) (hu1 : 1 < u) (hv3 : 3 ≤ v) :
    64 * v < 81 * (den n v)^6 * (den m w)^2 := by
  obtain ⟨_, hn, _, huv⟩ := odd_step h₁ hu
  obtain ⟨_, hm, hw, hvw⟩ := odd_step h₂ hv
  have hv0 : 0 < v := h₂.1.2.1
  have hw0 : 0 < w := h₂.2.1.2.1
  let d := den n v
  let e := den m w
  let g : ℤ := w.gcd m
  let A := d*v - n / (v.gcd n : ℤ)
  have hd : 0 < d := den_pos n hv0
  have he : 0 < e := den_pos m hw0
  have hge : e*g = w := den_mul m w
  have hnv : v * (d*v-A) = d*n := by
    have h0 := den_mul n v
    change d * (v.gcd n : ℤ) = v at h0
    unfold A
    rw [sub_sub_cancel]
    nth_rw 1 [← h0]
    rw [mul_assoc, Int.mul_ediv_cancel' (Int.gcd_dvd_right v n)]
  have ha : 4*A*v = d*(u^2-1) := by
    linear_combination -4 * hnv - d * hn
  have hne : A ≠ d := by
    intro h
    rw [h] at ha
    have h4 : 4*v = u^2-1 :=
      Int.eq_of_mul_eq_mul_left hd.ne' (by linarith only [ha])
    obtain ⟨i, hi⟩ := hu
    obtain ⟨j, hj⟩ := hv
    have hh : i*(i+1) = 2*j+1 := by rw [hi, hj] at h4; linarith
    have hpar : Even (i*(i+1)) := by
      rcases Int.even_or_odd i with h | h
      · exact h.mul_right _
      · exact h.add_one.mul_left _
    rw [hh] at hpar
    obtain ⟨k, hk⟩ := hpar
    omega
  obtain ⟨ha0, hab⟩ := cube_bound hu1 hv0 hd ha huv
  have hdiff : 4*d^2*w^2 = 4*v*(d*v-A)^2 + d^2*(v-1)^2 := by
    apply Int.eq_of_mul_eq_mul_left hv0.ne'
    linear_combination d^2 * hw - 4*(v*(d*v-A)+d*n)*hnv
  have hdiv := cubic_divisor hm hdiff (Int.gcd_dvd_left w m) (Int.gcd_dvd_right w m)
  have hlim : 16*g < 9*d^3*v := divisor_bound hv3 hd ha0 hne hab hdiv
  have h16 : 16*w < 9*d^3*v*e := by
    linarith only [hge, mul_lt_mul_of_pos_right hlim he]
  have hh := pow_lt_pow_left₀ h16 (by positivity) two_ne_zero
  change 64*v < 81*d^6*e^2
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ v^2 by positivity)
  linarith only [hvw, hh]


/-- A separate lattice obstruction only needs one transition. -/
theorem two_cells (hs : Step n v m w) (ho : Odd v) (hv : 1 < v)
    (hn : v ∣ n) (hm : w ∣ m) : False := by
  obtain ⟨_, h1, h2, h3⟩ := odd_step hs ho
  obtain ⟨N, hN⟩ := hn
  obtain ⟨M, hM⟩ := hm
  have hv0 : 0 < v := hs.1.2.1
  have hw0 : 0 < w := hs.2.1.2.1
  let a := w-M
  have h4 : 4*a*w = v^2-1 := by
    unfold a
    rw [hM] at h1
    linarith
  have ha : 0 < a := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn hw0.le]
  have h5 : 4*w^2 = 4*v*N^2 + (v-1)^2 := by
    apply Int.eq_of_mul_eq_mul_left hv0.ne'
    rw [hN] at h2
    linarith
  have hd : v ∣ 4*a^2-1 := by
    refine ⟨v*(v^2-2) - 4*a^2*(4*N^2+v-2), ?_⟩
    linear_combination (4*a*w+v^2-1) * h4 - 4*a^2 * h5
  have hbound : v ≤ 4*a^2-1 := Int.le_of_dvd (by nlinarith) hd
  have hlow := mul_le_mul_of_nonneg_right hbound (sq_nonneg w)
  have hhigh := congrArg (· ^ 2) h4
  linarith only [mul_lt_mul_of_pos_left h3 hv0, hlow, hhigh, sq_nonneg w,
    show 1 < v^2 by nlinarith]

/-- A third positive unit remainder is impossible when the two consecutive
    deficit roots are squarefree, the first odd and greater than one. -/
theorem no_squarefree_pair (hs : Step n v m w) (ho : Odd v) (hv : 1 < v)
    (hvs : Squarefree v) (hws : Squarefree w) (B : ℤ) (hB : 0 < B)
    (heq : (1 : ℚ) / ((m : ℚ)^2 - w^2) - 1 / (m : ℚ)^2 = 1 / B) : False := by
  exact two_cells hs ho hv
    ((hvs.dvd_pow_iff_dvd two_ne_zero).mp (odd_step hs ho).1)
    ((hws.dvd_pow_iff_dvd two_ne_zero).mp (unit_next_divides hs.2.1 B hB heq).2)

/-- The rational point represented by an integer cell. -/
def input (n v : ℤ) : ℚ := 1 / ((n:ℚ)^2 - v^2)

private theorem input_pos (h : Cell n v) : 0 < input n v := by
  have hp : 0 < n^2 - v^2 := lt_of_le_of_lt (sq_nonneg _) h.2.2
  have hq : (0 : ℚ) < (n:ℚ)^2 - v^2 := by exact_mod_cast hp
  exact one_div_pos.mpr hq

private theorem choose {A : Set ℕ} (h : Cell n v)
    (ha : A ⊆ {k | IsSquare k}) (hn : n.toNat^2 ∈ A) :
    sInf {k : ℕ | k ∈ A ∧ 1 / input n v ≤ (k:ℚ)} = n.toNat^2 := by
  have hn' : (n.toNat:ℤ) = n := Int.toNat_of_nonneg h.1.le
  apply IsLeast.csInf_eq
  refine ⟨⟨hn, ?_⟩, ?_⟩
  · unfold input
    rw [one_div_one_div]
    have : n^2 - v^2 ≤ (n.toNat : ℤ)^2 := by rw [hn']; nlinarith
    exact_mod_cast this
  · rintro k ⟨hk, hl⟩
    obtain ⟨j, rfl⟩ := ha hk
    unfold input at hl
    rw [one_div_one_div] at hl
    have hj : n^2 - v^2 ≤ (j:ℤ)*j := by exact_mod_cast hl
    have : n.toNat ≤ j := by
      by_contra! hlt
      have : (j:ℤ) ≤ n-1 := by omega
      nlinarith [h.2.2, mul_nonneg (show 0 ≤ n-1-j by omega)
        (show 0 ≤ n-1+j by omega)]
    nlinarith

open Erdos282 in
/-- The obstruction applies to the original distinct-denominator recursion
    starting at this cell, through its first three subtractions. -/
theorem upstream (hs : Step n v m w) (ho : Odd v) (hv : 1 < v)
    (hvs : Squarefree v) (hws : Squarefree w) :
    (input n v : ℝ) ∈ Set.Ico 0 (Real.pi^2/6 - 1) ∧
    greedyUnitFractionRem {k | IsSquare k} (input n v) 0 = input m w ∧
    0 < greedyUnitFractionRem {k | IsSquare k} (input n v) 1 ∧
    greedyUnitFractionRem {k | IsSquare k} (input n v) 2 ≠ 0 := by
  have hv3 : 3 ≤ v := by obtain ⟨j,hj⟩ := ho; omega
  have hn0 := hs.1.1
  have hm0 := hs.2.1.1
  have hn : 2*v ≤ n := by
    nlinarith [hs.1.2.2, mul_nonneg (show 0 ≤ v-3 by omega) (show 0 ≤ v-1 by omega)]
  have hn2 : 2*v^2 < n^2 := by
    nlinarith [pow_le_pow_left₀ (show 0 ≤ 2*v by omega) hn 2]
  have hB : 0 < m^2-w^2 := lt_of_le_of_lt (sq_nonneg _) hs.2.1.2.2
  have hstep := (unit_next_divides hs.1 (m^2-w^2) hB (by push_cast; exact hs.2.2)).1
  have hnm : n < m := by
    by_contra! h
    have : m^2 ≤ n^2 := pow_le_pow_left₀ hm0.le h 2
    nlinarith only [hstep, mul_le_mul_of_nonneg_left
      (show m^2-w^2 ≤ n^2 by nlinarith) (sq_nonneg v),
      mul_lt_mul_of_pos_left hn2 (show 0 < n^2 by positivity)]
  have hx := input_pos hs.1
  have hy := input_pos hs.2.1
  have hz : 0 < input m w - 1/(m:ℚ)^2 := by
    apply sub_pos.mpr
    unfold input
    apply one_div_lt_one_div_of_lt (by exact_mod_cast hB)
    have : (0:ℚ) < w := by exact_mod_cast hs.2.1.2.1
    nlinarith
  constructor
  · have hb : 4 ≤ n^2-v^2 := by nlinarith
    have hb' : (4:ℝ) ≤ (n:ℝ)^2 - v^2 := by exact_mod_cast hb
    refine ⟨by exact_mod_cast hx.le, ?_⟩
    unfold input
    push_cast
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by norm_num) hb')
      (by nlinarith [Real.pi_gt_three])
  have hc1 := choose (A := {k | IsSquare k}) hs.1 Set.Subset.rfl ⟨n.toNat, pow_two _⟩
  have hlt : n.toNat < m.toNat := by omega
  have hc2 := choose (A := {k | IsSquare k} \ {n.toNat^2}) hs.2.1 (fun _ h => h.1)
    ⟨⟨m.toNat, pow_two _⟩, (Nat.pow_lt_pow_left hlt two_ne_zero).ne'⟩
  have hcn : (n.toNat : ℚ) = n := by exact_mod_cast Int.toNat_of_nonneg hn0.le
  have hcm : (m.toNat : ℚ) = m := by exact_mod_cast Int.toNat_of_nonneg hm0.le
  have hxy : input n v - 1/(n:ℚ)^2 = input m w := hs.2.2
  have hlast (k : ℕ) : input m w - 1/(m:ℚ)^2 - 1/k ≠ 0 := by
    intro he
    have hk : 0 < k := by
      by_contra! h
      have : k = 0 := by omega
      rw [this, Nat.cast_zero, div_zero, sub_zero] at he
      exact hz.ne' he
    exact no_squarefree_pair hs ho hv hvs hws k (by exact_mod_cast hk)
      (by push_cast; exact sub_eq_zero.mp he)
  simp only [greedyUnitFractionRem, if_neg hx.not_ge, hc1, Nat.cast_pow, hcn, hxy,
    if_neg hy.not_ge, hc2, hcm, if_neg hz.not_ge]
  exact ⟨True.intro, hz, hlast _⟩

#print axioms unit_next_divides
#print axioms odd_step
#print axioms cubic_divisor
#print axioms den_sq_dvd
#print axioms three_cells
#print axioms two_cells
#print axioms no_squarefree_pair
#print axioms upstream

end OMA.SquareLattice
