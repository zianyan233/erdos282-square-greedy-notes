import Reset

/-! # Exact detection of hits by the two adjacent roots and the earlier product -/
open Erdos282 Filter OMA.StrictOrbit OMA.Reset
namespace OMA.PairTest

def k (i : ℕ) := n (i+1) - 1
def Hit (i : ℕ) : Prop := r (i+1) = 1/(k i:ℚ)^2
def test (i : ℕ) : ℚ :=
  (M i:ℚ)^2 * (1/(n i:ℚ)^2 + 1/(k i:ℚ)^2)
def D (i : ℕ) := (test i).den

theorem k_large (i : ℕ) : 10 ≤ k i := by
  have := large (i+1)
  unfold k
  omega

theorem k_pos (i : ℕ) : 0 < k i := by have := k_large i; omega

theorem k_cast (i : ℕ) : (k i:ℚ) = (n (i+1):ℚ) - 1 := by
  rw [k, Nat.cast_sub (one_lt _).le, Nat.cast_one]

theorem k_growth (i : ℕ) : n i ^ 3 < 5 * k i ^ 2 := by
  have he : n (i+1) = k i + 1 := by unfold k; have := one_lt (i+1); omega
  have hg := growth i (by have := large i; omega)
  rw [he] at hg
  have hk := k_large i
  nlinarith

theorem gap (i : ℕ) :
    1/(k i:ℚ)^2 - r (i+1) < 2/(k i:ℚ)^3 := by
  have hl := r_lo (i+1)
  have hh : (n (i+1):ℚ) = (k i:ℚ)+1 := by rw [k_cast]; ring
  have hp : (0:ℚ) < k i := by exact_mod_cast k_pos i
  rw [hh] at hl
  apply lt_trans (sub_lt_sub_left hl _)
  field_simp
  nlinarith [sq_nonneg (k i:ℚ)]

theorem miss {i : ℕ} (h : ¬ Hit i) : r (i+1) < 1/(k i:ℚ)^2 := by
  apply lt_of_le_of_ne _ h
  rw [k_cast]
  exact r_hi _

theorem separation {x y : ℚ} (h : x < y) :
    1 ≤ (y-x)*((x.den:ℚ)*y.den) := by
  let z := y-x
  have hz : 0 < z := sub_pos.mpr h
  have hd : (0:ℚ) < z.den := by exact_mod_cast z.den_pos
  have he : (z.num:ℚ) = z * (z.den:ℚ) := (div_eq_iff hd.ne').mp z.num_div_den
  have hu : 0 < z.num := by
    have : (0:ℚ) < z.num := he.symm ▸ (mul_pos hz hd)
    exact_mod_cast this
  have hn : 1 ≤ z.num := by omega
  have hb : z.den ≤ x.den * y.den := by
    rw [mul_comm]
    exact Nat.le_of_dvd (Nat.mul_pos y.den_pos x.den_pos) (Rat.sub_den_dvd _ _)
  calc
    (1:ℚ) ≤ (z.num:ℚ) := by exact_mod_cast hn
    _ = z * z.den := he
    _ ≤ z * ((x.den:ℚ)*y.den) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hb) hz.le

theorem gap_cost {x y : ℚ} {i w : ℕ}
    (hw : 0 < w) (hm : ¬ Hit i) (he : y-x = (w:ℚ)*(1/(k i:ℚ)^2-r (i+1))) :
    k i ^ 3 < 2*w*x.den*y.den := by
  have hk : (0:ℚ) < k i := by exact_mod_cast k_pos i
  have hp : (0:ℚ) < w := by exact_mod_cast hw
  have hd : (0:ℚ) < (x.den:ℚ)*y.den := by exact_mod_cast Nat.mul_pos x.den_pos y.den_pos
  have hxy : x < y := sub_pos.mp (he.symm ▸ mul_pos hp (sub_pos.mpr (miss hm)))
  have hu := separation hxy
  rw [he] at hu
  have hb := lt_of_le_of_lt hu
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (gap i) hp) hd)
  have hv : (k i:ℚ)^3 < 2*w*x.den*y.den := by
    field_simp at hb
    linarith
  exact_mod_cast hv

theorem test_eq (i : ℕ) :
    test i - (A i:ℚ) = ((M i^2:ℕ):ℚ)*(1/(k i:ℚ)^2-r (i+1)) := by
  unfold test
  rw [Nat.cast_pow, ← r_step i]
  unfold r
  have hm := m_pos i
  have hn := n_pos i
  have hk := k_pos i
  field_simp
  ring

theorem denominator_gap {i : ℕ} (hm : ¬ Hit i) :
    n i < 500 * (4^i)^4 * D i ^ 2 := by
  have hb := gap_cost (pow_pos (m_pos i) 2) hm (test_eq i)
  rw [Rat.den_natCast, mul_one] at hb
  have hn := n_pos i
  have hi : n i ^ 9 < (500 * (4^i)^4 * D i ^ 2) * n i ^ 8 := by
    calc
      n i ^ 9 = (n i ^ 3)^3 := by ring
      _ < (5*k i^2)^3 := Nat.pow_lt_pow_left (k_growth i) (by decide)
      _ = 125 * (k i ^ 3)^2 := by ring
      _ ≤ 125 * (2*M i^2 * D i)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb.le 2)
      _ ≤ 125 * (2*(4^i*n i^2)^2 * D i)^2 := by
        gcongr
        exact height i
      _ = _ := by ring
  apply Nat.lt_of_mul_lt_mul_right (a := n i^8)
  convert hi using 1
  ring

theorem hit_iff (i : ℕ) : Hit i ↔ D i = 1 := by
  constructor
  · intro h
    have ht := test_eq i
    unfold Hit at h
    rw [h,sub_self,mul_zero] at ht
    rw [D, sub_eq_zero.mp ht, Rat.den_natCast]
  · intro h
    by_contra hh
    have hb := denominator_gap hh
    rw [h, one_pow, mul_one] at hb
    have hl := exponential i
    have hp : 1 ≤ (4:ℕ)^i := Nat.one_le_pow _ _ (by decide)
    have hu : 500 * (4^i)^4 ≤ (4 * (4^i)^2)^5 := by
      rw [mul_pow, ← pow_mul (4^i) 2 5]
      exact Nat.mul_le_mul (by decide)
        (Nat.pow_le_pow_right hp (by decide : 4 ≤ 2*5))
    exact hb.not_ge (hu.trans hl)

def NormDiv (i : ℕ) : Prop :=
  (n i * k i)^2 ∣ M i^2 * (n i^2 + k i^2)

theorem test_integer (i a : ℕ) :
    test i = (a:ℚ) ↔ M i^2 * (n i^2 + k i^2) = (n i * k i)^2 * a := by
  have hn := n_pos i
  have hk := k_pos i
  have he : test i * (↑(n i * k i):ℚ)^2 =
      (↑(M i^2 * (n i^2 + k i^2)):ℚ) := by
    unfold test
    push_cast
    field_simp
    ring
  constructor
  · intro ht
    rw [ht, mul_comm] at he
    exact_mod_cast he.symm
  · intro ht
    apply mul_right_cancel₀ (show (↑(n i * k i):ℚ)^2 ≠ 0 by positivity)
    rw [he, ht, Nat.cast_mul, Nat.cast_pow, mul_comm]

/-- An exact simultaneous test involving no numerator and no remainder. -/
theorem hit_iff_norm (i : ℕ) : Hit i ↔ NormDiv i := by
  constructor
  · intro h
    refine ⟨A i,(test_integer i _).mp ?_⟩
    have ht := test_eq i
    unfold Hit at h
    rw [h, sub_self, mul_zero] at ht
    exact sub_eq_zero.mp ht
  · rintro ⟨a,h⟩
    apply (hit_iff i).mpr
    rw [D, (test_integer i a).mpr h, Rat.den_natCast]

/-- The prefix defect with the predecessor of the next root as completion
jumps from at most q to above k²/(2q) as soon as the equality fails. -/
theorem defect_gap {i : ℕ} (hm : ¬ Hit i) :
    k i ^ 2 < 2 * (r 0).den * defect (spent (i+1)) (k i) := by
  let y := (spent (i+1)+1/(k i:ℚ)^2)*(k i:ℚ)
  let x := r 0 * (k i:ℚ)
  have he : y-x = (k i:ℚ)*(1/(k i:ℚ)^2-r (i+1)) := by
    unfold y x spent
    ring
  have hb := gap_cost (k_pos i) hm he
  have hx : x.den ≤ (r 0).den :=
    Nat.le_of_dvd (Rat.den_pos _) ((Rat.mul_den_dvd _ _).trans (by simp))
  apply Nat.lt_of_mul_lt_mul_left (a := k i)
  calc
    _ = k i ^ 3 := by ring
    _ < _ := hb
    _ ≤ 2*k i*(r 0).den*y.den := by gcongr
    _ = _ := by unfold defect y; ring

theorem disproof_of_no_norm (h : ∀ᶠ i in atTop, ¬ NormDiv i) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  apply disproof_of_avoidance
  filter_upwards [h] with i hi
  rw [← k_cast]
  exact miss (mt (hit_iff_norm i).mp hi)

theorem forced (sq : type_of% @Erdos282.erdos_282.variants.sq) (j : ℕ) :
    ∃ i ≥ j, NormDiv i ∧ D i = 1 ∧ n i < 4*(4^i)^2*g i^4 ∧
      k i ∣ M (i+1) ∧ n i ∣ history i * g i ∧
      defect (spent (i+1)) (k i) ≤ (r 0).den ∧
      ∀ B : ℕ, 0 < B → 2*k i+1 ≤ (cost (r 0) (spent (i+2)) B)^2 := by
  by_contra hn
  apply disproof_of_no_norm _ sq
  refine eventually_atTop.mpr ⟨j, fun i hi h => ?_⟩
  have hh := (hit_iff_norm i).mpr h
  have ha := (hit_iff i).mp hh
  unfold Hit at hh
  rw [k_cast] at hh
  exact hn ⟨i,hi,h,ha,spike_bound i hh,recycle i hh,overlap i hh,hit_price hh⟩

end OMA.PairTest
