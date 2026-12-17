import FormalConjectures.ErdosProblems.«282»

/-!
# Integer height barrier for the five-root Padé certificate

First prove the height bounds from a negative small linear form. Then check
the explicit coefficients, the polynomial identity, and the analytic estimates
to obtain the full theorem five_root_height. Arrays are indexed by the
exponents of u,v.
-/

namespace OMA.PadeHeight

/-- An integer polynomial of bidegree at most (5,5), evaluated in ℚ. -/
def ev (C : Fin 6 → Fin 6 → ℤ) (u v : ℚ) : ℚ :=
  ∑ i, ∑ j, (C i j : ℚ) * u^i.val * v^j.val

/-- The integral value after reversing both exponent ranges. -/
def rev (C : Fin 6 → Fin 6 → ℤ) (x y : ℕ) : ℤ :=
  ∑ i, ∑ j, C i j * (x:ℤ)^(5-i.val) * (y:ℤ)^(5-j.val)

/-- Clearing the powers of a single root. -/
theorem clear_power (i : Fin 6) {x : ℕ} (hx : 0 < x) :
    (x:ℚ)^5 * (1/(x:ℚ))^i.val = (x:ℚ)^(5-i.val) := by
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_eq_iff (by positivity),
    ← pow_add, Nat.sub_add_cancel (by omega)]

/-- The two common powers clear every entry of the coefficient array. -/
theorem clear_ev (C : Fin 6 → Fin 6 → ℤ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    ((x:ℚ)^5*y^5) * ev C (1/x) (1/y) = (rev C x y : ℚ) := by
  unfold ev rev
  push_cast
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← clear_power i hx, ← clear_power j hy]
  ring

/-- If the linear form has negative sign, clearing its denominator yields
an integer at most −1. -/
theorem nonzero_integer (A B : Fin 6 → Fin 6 → ℤ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (r : ℚ) (hneg : ev A (1/x) (1/y) + ev B (1/x) (1/y)*r < 0) :
    ((x:ℚ)^5*y^5) * r.den * (ev A (1/x) (1/y) + ev B (1/x) (1/y)*r) ≤ -1 := by
  let z : ℤ := rev A x y * r.den + rev B x y * r.num
  have hd := r.den_pos
  have hre : (r.den:ℚ)*r = r.num := by
    have hh : (r.num:ℚ) / r.den = r := Rat.num_div_den r
    rw [mul_comm]
    exact ((div_eq_iff (by positivity)).mp hh).symm
  have hz : ((x:ℚ)^5*y^5) * r.den *
      (ev A (1/x) (1/y) + ev B (1/x) (1/y)*r) = (z:ℚ) := by
    unfold z
    push_cast
    rw [← clear_ev A hx hy, ← clear_ev B hx hy, ← hre]
    ring
  have hn : (z:ℚ) < 0 := by rw [← hz]; exact mul_neg_of_pos_of_neg (by positivity) hneg
  have hn' : z < 0 := by exact_mod_cast hn
  rw [hz]
  exact_mod_cast show z ≤ -1 by omega

/-- The two explicit small monomials of the certificate. -/
def errorScale (u v : ℚ) : ℚ := u^6*v^8 + u^9*v^7

/-- Clearing the polynomial factors leaves two reciprocal monomials. -/
theorem clear_error {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    ((x:ℚ)^5*y^5) * errorScale (1/x) (1/y) =
      1/((x:ℚ)*y^3) + 1/((x:ℚ)^4*y^2) := by
  unfold errorScale
  field_simp

/-- The exact arithmetic consequence of the sign and size tests. -/
theorem denominator_bound (A B : Fin 6 → Fin 6 → ℤ) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (r : ℚ)
    (hsmall : -100*errorScale (1/x) (1/y) ≤ ev A (1/x) (1/y) + ev B (1/x) (1/y)*r)
    (hneg : ev A (1/x) (1/y) + ev B (1/x) (1/y)*r < 0) :
    min (x*y^3) (x^4*y^2) ≤ 200*r.den := by
  have hd := r.den_pos
  have hle := (mul_le_mul_of_nonneg_left hsmall
    (show 0 ≤ ((x:ℚ)^5*y^5)*r.den by positivity)).trans (nonzero_integer A B hx hy r hneg)
  have hsmall' : (1:ℚ) ≤ 100*r.den * (((x:ℚ)^5*y^5)*errorScale (1/x) (1/y)) := by
    linarith only [hle]
  rw [clear_error hx hy] at hsmall'
  let M := min (x*y^3) (x^4*y^2)
  have hm : 0 < (M:ℚ) := by unfold M; positivity
  have h1 : (M:ℚ) ≤ (x:ℚ)*y^3 := by exact_mod_cast min_le_left (x*y^3) (x^4*y^2)
  have h2 : (M:ℚ) ≤ (x:ℚ)^4*y^2 := by exact_mod_cast min_le_right (x*y^3) (x^4*y^2)
  have hb : (1:ℚ) ≤ 100*r.den * (1/(M:ℚ)+1/(M:ℚ)) := hsmall'.trans
    (mul_le_mul_of_nonneg_left (add_le_add (one_div_le_one_div_of_le hm h1)
      (one_div_le_one_div_of_le hm h2)) (by positivity))
  have hfin : (M:ℚ) ≤ 200*r.den := by
    field_simp at hb
    linarith only [hb]
  exact_mod_cast hfin

/-- Squared version of the greedy growth calculation. -/
theorem growth_bound {x y q : ℕ} (hg : x^3 ≤ 4*y^2)
    (h : min (x*y^3) (x^4*y^2) ≤ 200*q) :
    x^11 ≤ (1600*q)^2 := by
  have h1 : x^11 ≤ (8*(x*y^3))^2 := by
    calc
      _ = x^2 * (x^3)^3 := by ring
      _ ≤ x^2 * (4*y^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg 3)
      _ = _ := by ring
  have h2 : x^11 ≤ (8*(x^4*y^2))^2 := by
    have hh : 4*y^2 ≤ 64*y^4 := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (y^2)]
    calc
      _ = x^8 * x^3 := by ring
      _ ≤ x^8 * (64*y^4) := Nat.mul_le_mul_left _ (hg.trans hh)
      _ = _ := by ring
  rcases min_le_iff.mp h with h|h
  · exact h1.trans (Nat.pow_le_pow_left (by linarith) 2)
  · exact h2.trans (Nat.pow_le_pow_left (by linarith) 2)

/-- Height portion of Theorem P. The input hypotheses are the two exact
linear-form bounds supplied by the independent polynomial certificate. -/
theorem pade_height (A B : Fin 6 → Fin 6 → ℤ) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hg : x^3 ≤ 4*y^2) (r : ℚ)
    (hsmall : -100*errorScale (1/x) (1/y) ≤ ev A (1/x) (1/y) + ev B (1/x) (1/y)*r)
    (hneg : ev A (1/x) (1/y) + ev B (1/x) (1/y)*r < 0) :
    min (x*y^3) (x^4*y^2) ≤ 200*r.den ∧ x^11 ≤ (1600*r.den)^2 := by
  have h := denominator_bound A B hx hy r hsmall hneg
  exact ⟨h,growth_bound hg h⟩

end OMA.PadeHeight

namespace OMA.PadeHeight

/- The polynomial data below are generated by experiments/build_pade_lean.py.
   All identities and estimates are proved in Lean without native_decide. -/

set_option maxHeartbeats 16000000
set_option maxRecDepth 12000

theorem mono_bound {u v : ℚ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (c : ℚ) (i j : ℕ) : |c * u^i * v^j| ≤ |c| := by
  rw [abs_mul,abs_mul,abs_pow,abs_pow]
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (abs_nonneg _) hv)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hu))

theorem sum_bound {x y a b : ℚ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x+y| ≤ a+b := (abs_add_le _ _).trans (add_le_add hx hy)


-- BEGIN generated certificate data
def matA : Fin 6 → Fin 6 → ℤ :=
  ![![0, 0, -38, -2, 0, 0],
    ![0, 0, -16, -120, -60, -3],
    ![-38, -2, -18, -34, -154, -126],
    ![-16, -120, -76, -22, -88, -66],
    ![20, -32, -96, -124, 30, -10],
    ![0, 25, -16, -34, -20, -11]]

def matB : Fin 6 → Fin 6 → ℤ :=
  ![![38, 2, 0, 0, 0, 0],
    ![16, 120, 60, 3, 0, 0],
    ![-20, 32, 116, 124, 0, 0],
    ![0, -25, 16, 19, 20, 1],
    ![0, 0, 0, 0, 10, 0],
    ![0, 0, 0, 0, 0, -5]]

def aa (u v : ℚ) : ℚ :=
  (-11 : ℚ) * u^5 * v^5 +
    (-20 : ℚ) * u^5 * v^4 +
    (-34 : ℚ) * u^5 * v^3 +
    (-16 : ℚ) * u^5 * v^2 +
    (25 : ℚ) * u^5 * v^1 +
    (-10 : ℚ) * u^4 * v^5 +
    (30 : ℚ) * u^4 * v^4 +
    (-124 : ℚ) * u^4 * v^3 +
    (-96 : ℚ) * u^4 * v^2 +
    (-32 : ℚ) * u^4 * v^1 +
    (20 : ℚ) * u^4 * v^0 +
    (-66 : ℚ) * u^3 * v^5 +
    (-88 : ℚ) * u^3 * v^4 +
    (-22 : ℚ) * u^3 * v^3 +
    (-76 : ℚ) * u^3 * v^2 +
    (-120 : ℚ) * u^3 * v^1 +
    (-16 : ℚ) * u^3 * v^0 +
    (-126 : ℚ) * u^2 * v^5 +
    (-154 : ℚ) * u^2 * v^4 +
    (-34 : ℚ) * u^2 * v^3 +
    (-18 : ℚ) * u^2 * v^2 +
    (-2 : ℚ) * u^2 * v^1 +
    (-38 : ℚ) * u^2 * v^0 +
    (-3 : ℚ) * u^1 * v^5 +
    (-60 : ℚ) * u^1 * v^4 +
    (-120 : ℚ) * u^1 * v^3 +
    (-16 : ℚ) * u^1 * v^2 +
    (-2 : ℚ) * u^0 * v^3 +
    (-38 : ℚ) * u^0 * v^2

def bb (u v : ℚ) : ℚ :=
  (-5 : ℚ) * u^5 * v^5 +
    (10 : ℚ) * u^4 * v^4 +
    (1 : ℚ) * u^3 * v^5 +
    (20 : ℚ) * u^3 * v^4 +
    (19 : ℚ) * u^3 * v^3 +
    (16 : ℚ) * u^3 * v^2 +
    (-25 : ℚ) * u^3 * v^1 +
    (124 : ℚ) * u^2 * v^3 +
    (116 : ℚ) * u^2 * v^2 +
    (32 : ℚ) * u^2 * v^1 +
    (-20 : ℚ) * u^2 * v^0 +
    (3 : ℚ) * u^1 * v^3 +
    (60 : ℚ) * u^1 * v^2 +
    (120 : ℚ) * u^1 * v^1 +
    (16 : ℚ) * u^1 * v^0 +
    (2 : ℚ) * u^0 * v^1 +
    (38 : ℚ) * u^0 * v^0

theorem aa_eq (u v : ℚ) : ev matA u v = aa u v := by
  norm_num [ev, matA, aa, Fin.sum_univ_succ]
  ring

theorem bb_eq (u v : ℚ) : ev matB u v = bb u v := by
  norm_num [ev, matB, bb, Fin.sum_univ_succ]
  ring

theorem bb_bound {u v : ℚ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |bb u v| ≤ 627 := by
  have h := (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (mono_bound hu hv (-5 : ℚ) 5 5)
    (mono_bound hu hv (10 : ℚ) 4 4))
    (mono_bound hu hv (1 : ℚ) 3 5))
    (mono_bound hu hv (20 : ℚ) 3 4))
    (mono_bound hu hv (19 : ℚ) 3 3))
    (mono_bound hu hv (16 : ℚ) 3 2))
    (mono_bound hu hv (-25 : ℚ) 3 1))
    (mono_bound hu hv (124 : ℚ) 2 3))
    (mono_bound hu hv (116 : ℚ) 2 2))
    (mono_bound hu hv (32 : ℚ) 2 1))
    (mono_bound hu hv (-20 : ℚ) 2 0))
    (mono_bound hu hv (3 : ℚ) 1 3))
    (mono_bound hu hv (60 : ℚ) 1 2))
    (mono_bound hu hv (120 : ℚ) 1 1))
    (mono_bound hu hv (16 : ℚ) 1 0))
    (mono_bound hu hv (2 : ℚ) 0 1))
    (mono_bound hu hv (38 : ℚ) 0 0))
  unfold bb
  convert h using 1
  norm_num

def partC (u v : ℚ) : ℚ :=
  (-20 : ℚ) * u^8 * v^9 +
    (-60 : ℚ) * u^8 * v^8 +
    (-65 : ℚ) * u^8 * v^7 +
    (-30 : ℚ) * u^8 * v^6 +
    (-5 : ℚ) * u^8 * v^5 +
    (-20 : ℚ) * u^7 * v^8 +
    (-130 : ℚ) * u^7 * v^7 +
    (-220 : ℚ) * u^7 * v^6 +
    (-140 : ℚ) * u^7 * v^5 +
    (-30 : ℚ) * u^7 * v^4 +
    (-20 : ℚ) * u^6 * v^11 +
    (-60 : ℚ) * u^6 * v^10 +
    (-150 : ℚ) * u^6 * v^9 +
    (-240 : ℚ) * u^6 * v^8 +
    (-215 : ℚ) * u^6 * v^7 +
    (-180 : ℚ) * u^6 * v^6 +
    (-290 : ℚ) * u^6 * v^5 +
    (-260 : ℚ) * u^6 * v^4 +
    (-75 : ℚ) * u^6 * v^3 +
    (-20 : ℚ) * u^5 * v^10 +
    (-170 : ℚ) * u^5 * v^9 +
    (-340 : ℚ) * u^5 * v^8 +
    (-480 : ℚ) * u^5 * v^7 +
    (-520 : ℚ) * u^5 * v^6 +
    (-330 : ℚ) * u^5 * v^5 +
    (-220 : ℚ) * u^5 * v^4 +
    (-240 : ℚ) * u^5 * v^3 +
    (-100 : ℚ) * u^5 * v^2 +
    (4 : ℚ) * u^4 * v^11 +
    (92 : ℚ) * u^4 * v^10 +
    (129 : ℚ) * u^4 * v^9 +
    (-418 : ℚ) * u^4 * v^8 +
    (-1229 : ℚ) * u^4 * v^7 +
    (-968 : ℚ) * u^4 * v^6 +
    (-434 : ℚ) * u^4 * v^5 +
    (-320 : ℚ) * u^4 * v^4 +
    (-160 : ℚ) * u^4 * v^3 +
    (-110 : ℚ) * u^4 * v^2 +
    (-75 : ℚ) * u^4 * v^1 +
    (12 : ℚ) * u^3 * v^10 +
    (282 : ℚ) * u^3 * v^9 +
    (448 : ℚ) * u^3 * v^8 +
    (-378 : ℚ) * u^3 * v^7 +
    (-2350 : ℚ) * u^3 * v^6 +
    (-2412 : ℚ) * u^3 * v^5 +
    (-488 : ℚ) * u^3 * v^4 +
    (30 : ℚ) * u^3 * v^3 +
    (-120 : ℚ) * u^3 * v^2 +
    (-20 : ℚ) * u^3 * v^1 +
    (-30 : ℚ) * u^3 * v^0 +
    (13 : ℚ) * u^2 * v^9 +
    (318 : ℚ) * u^2 * v^8 +
    (726 : ℚ) * u^2 * v^7 +
    (32 : ℚ) * u^2 * v^6 +
    (-2022 : ℚ) * u^2 * v^5 +
    (-3142 : ℚ) * u^2 * v^4 +
    (-1042 : ℚ) * u^2 * v^3 +
    (260 : ℚ) * u^2 * v^2 +
    (-55 : ℚ) * u^2 * v^1 +
    (6 : ℚ) * u^1 * v^8 +
    (160 : ℚ) * u^1 * v^7 +
    (634 : ℚ) * u^1 * v^6 +
    (364 : ℚ) * u^1 * v^5 +
    (-810 : ℚ) * u^1 * v^4 +
    (-1948 : ℚ) * u^1 * v^3 +
    (-1108 : ℚ) * u^1 * v^2 +
    (160 : ℚ) * u^1 * v^1 +
    (-10 : ℚ) * u^1 * v^0 +
    (1 : ℚ) * u^0 * v^7 +
    (34 : ℚ) * u^0 * v^6 +
    (280 : ℚ) * u^0 * v^5 +
    (328 : ℚ) * u^0 * v^4 +
    (-130 : ℚ) * u^0 * v^3 +
    (-538 : ℚ) * u^0 * v^2 +
    (-522 : ℚ) * u^0 * v^1 +
    (30 : ℚ) * u^0 * v^0

theorem partC_bound {u v : ℚ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |partC u v| ≤ 29812 := by
  have h := (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (sum_bound (mono_bound hu hv (-20 : ℚ) 8 9)
    (mono_bound hu hv (-60 : ℚ) 8 8))
    (mono_bound hu hv (-65 : ℚ) 8 7))
    (mono_bound hu hv (-30 : ℚ) 8 6))
    (mono_bound hu hv (-5 : ℚ) 8 5))
    (mono_bound hu hv (-20 : ℚ) 7 8))
    (mono_bound hu hv (-130 : ℚ) 7 7))
    (mono_bound hu hv (-220 : ℚ) 7 6))
    (mono_bound hu hv (-140 : ℚ) 7 5))
    (mono_bound hu hv (-30 : ℚ) 7 4))
    (mono_bound hu hv (-20 : ℚ) 6 11))
    (mono_bound hu hv (-60 : ℚ) 6 10))
    (mono_bound hu hv (-150 : ℚ) 6 9))
    (mono_bound hu hv (-240 : ℚ) 6 8))
    (mono_bound hu hv (-215 : ℚ) 6 7))
    (mono_bound hu hv (-180 : ℚ) 6 6))
    (mono_bound hu hv (-290 : ℚ) 6 5))
    (mono_bound hu hv (-260 : ℚ) 6 4))
    (mono_bound hu hv (-75 : ℚ) 6 3))
    (mono_bound hu hv (-20 : ℚ) 5 10))
    (mono_bound hu hv (-170 : ℚ) 5 9))
    (mono_bound hu hv (-340 : ℚ) 5 8))
    (mono_bound hu hv (-480 : ℚ) 5 7))
    (mono_bound hu hv (-520 : ℚ) 5 6))
    (mono_bound hu hv (-330 : ℚ) 5 5))
    (mono_bound hu hv (-220 : ℚ) 5 4))
    (mono_bound hu hv (-240 : ℚ) 5 3))
    (mono_bound hu hv (-100 : ℚ) 5 2))
    (mono_bound hu hv (4 : ℚ) 4 11))
    (mono_bound hu hv (92 : ℚ) 4 10))
    (mono_bound hu hv (129 : ℚ) 4 9))
    (mono_bound hu hv (-418 : ℚ) 4 8))
    (mono_bound hu hv (-1229 : ℚ) 4 7))
    (mono_bound hu hv (-968 : ℚ) 4 6))
    (mono_bound hu hv (-434 : ℚ) 4 5))
    (mono_bound hu hv (-320 : ℚ) 4 4))
    (mono_bound hu hv (-160 : ℚ) 4 3))
    (mono_bound hu hv (-110 : ℚ) 4 2))
    (mono_bound hu hv (-75 : ℚ) 4 1))
    (mono_bound hu hv (12 : ℚ) 3 10))
    (mono_bound hu hv (282 : ℚ) 3 9))
    (mono_bound hu hv (448 : ℚ) 3 8))
    (mono_bound hu hv (-378 : ℚ) 3 7))
    (mono_bound hu hv (-2350 : ℚ) 3 6))
    (mono_bound hu hv (-2412 : ℚ) 3 5))
    (mono_bound hu hv (-488 : ℚ) 3 4))
    (mono_bound hu hv (30 : ℚ) 3 3))
    (mono_bound hu hv (-120 : ℚ) 3 2))
    (mono_bound hu hv (-20 : ℚ) 3 1))
    (mono_bound hu hv (-30 : ℚ) 3 0))
    (mono_bound hu hv (13 : ℚ) 2 9))
    (mono_bound hu hv (318 : ℚ) 2 8))
    (mono_bound hu hv (726 : ℚ) 2 7))
    (mono_bound hu hv (32 : ℚ) 2 6))
    (mono_bound hu hv (-2022 : ℚ) 2 5))
    (mono_bound hu hv (-3142 : ℚ) 2 4))
    (mono_bound hu hv (-1042 : ℚ) 2 3))
    (mono_bound hu hv (260 : ℚ) 2 2))
    (mono_bound hu hv (-55 : ℚ) 2 1))
    (mono_bound hu hv (6 : ℚ) 1 8))
    (mono_bound hu hv (160 : ℚ) 1 7))
    (mono_bound hu hv (634 : ℚ) 1 6))
    (mono_bound hu hv (364 : ℚ) 1 5))
    (mono_bound hu hv (-810 : ℚ) 1 4))
    (mono_bound hu hv (-1948 : ℚ) 1 3))
    (mono_bound hu hv (-1108 : ℚ) 1 2))
    (mono_bound hu hv (160 : ℚ) 1 1))
    (mono_bound hu hv (-10 : ℚ) 1 0))
    (mono_bound hu hv (1 : ℚ) 0 7))
    (mono_bound hu hv (34 : ℚ) 0 6))
    (mono_bound hu hv (280 : ℚ) 0 5))
    (mono_bound hu hv (328 : ℚ) 0 4))
    (mono_bound hu hv (-130 : ℚ) 0 3))
    (mono_bound hu hv (-538 : ℚ) 0 2))
    (mono_bound hu hv (-522 : ℚ) 0 1))
    (mono_bound hu hv (30 : ℚ) 0 0))
  unfold partC
  convert h using 1
  norm_num

def partH (u v : ℚ) : ℚ :=
  (2 : ℚ) * u^0 * v^4 +
    (50 : ℚ) * u^0 * v^3 +
    (134 : ℚ) * u^0 * v^2 +
    (-48 : ℚ) * u^0 * v^0

theorem partH_bound {u v : ℚ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |partH u v| ≤ 234 := by
  have h := (sum_bound (sum_bound (sum_bound (mono_bound hu hv (2 : ℚ) 0 4)
    (mono_bound hu hv (50 : ℚ) 0 3))
    (mono_bound hu hv (134 : ℚ) 0 2))
    (mono_bound hu hv (-48 : ℚ) 0 0))
  unfold partH
  convert h using 1
  norm_num

def partI (u v : ℚ) : ℚ :=
  (1 : ℚ) * u^0 * v^1 +
    (22 : ℚ) * u^0 * v^0

theorem partI_bound {u v : ℚ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |partI u v| ≤ 23 := by
  have h := (sum_bound (mono_bound hu hv (1 : ℚ) 0 1)
    (mono_bound hu hv (22 : ℚ) 0 0))
  unfold partI
  convert h using 1
  norm_num

-- END generated certificate data

def facE (u v : ℚ) := 1+u*v
def facF (u v : ℚ) := facE u v + u*v^2
def facG (u v : ℚ) := facE u v * facF u v + u^2*v^3
def common (u v : ℚ) := (facE u v * facF u v * facG u v)^2
def cleared (u v : ℚ) :=
  (u^2+v^2)*common u v + u^2*v^2*(facF u v * facG u v)^2
    + u^2*v^4*(facE u v * facG u v)^2 + u^4*v^6*(facE u v * facF u v)^2

def residual (u v : ℚ) :=
  (-92)*u^6*v^8 - 5*u^9*v^7 + u^5*v^9
    + u^7*v^8*partC u v + u^6*v^9*partH u v + u^5*v^10*partI u v

theorem certificate (u v : ℚ) :
    common u v * aa u v + cleared u v * bb u v = residual u v := by
  unfold cleared common facG facF facE aa bb residual partC partH partI
  ring


theorem factors {u v : ℚ} (hu : 0 < u) (hv : 0 < v) (hu1 : u ≤ 1) (hv1 : v ≤ 1) :
    1 ≤ facE u v ∧ 1 ≤ facF u v ∧ 1 ≤ facG u v ∧
    1 ≤ common u v ∧ common u v ≤ 1764 := by
  have he : 1 ≤ facE u v := le_add_of_nonneg_right (by positivity)
  have he' : facE u v ≤ 2 := by
    unfold facE
    linarith only [mul_le_mul_of_nonneg_left hv1 hu.le, hu1]
  have hf : 1 ≤ facF u v := he.trans (le_add_of_nonneg_right (by positivity))
  have hf' : facF u v ≤ 3 := by
    unfold facF
    linarith only [he', mul_le_mul_of_nonneg_left (pow_le_one₀ hv.le hv1 (n:=2)) hu.le, hu1]
  have hg : 1 ≤ facG u v := by
    unfold facG
    exact (one_le_mul_of_one_le_of_one_le he hf).trans (le_add_of_nonneg_right (by positivity))
  have hg' : facG u v ≤ 7 := by
    unfold facG
    have a := mul_le_mul he' hf' (by linarith : 0 ≤ facF u v) (by norm_num)
    have b : u^2*v^3 ≤ 1 :=
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hv.le hv1)).trans (pow_le_one₀ hu.le hu1)
    linarith only [a,b]
  refine ⟨he,hf,hg,one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le he hf) hg), ?_⟩
  have pe : 0 ≤ facE u v := by linarith
  have pf : 0 ≤ facF u v := by linarith
  have pg : 0 ≤ facG u v := by linarith
  calc common u v
    _ ≤ ((2:ℚ)*3*7)^2 := by unfold common; gcongr
    _ = 1764 := by norm_num

theorem scaled_error {a b c : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hb' : b ≤ 1/10000000) (hc : |c| ≤ 10000000) : |a*b*c| ≤ a := by
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  calc a*b*|c| ≤ a*(1/10000000)*10000000 := by gcongr
       _ = a := by ring

theorem sign_bound {u v r t : ℚ} (hu : 0 < u) (hv : 0 < v)
    (hu' : u ≤ 1/10000000) (hvu : v ≤ u)
    (ht : 0 ≤ t) (ht' : t ≤ 4*u^6*v^9)
    (hs : common u v * (r-t) = cleared u v) :
    -100*errorScale u v ≤ ev matA u v + ev matB u v*r ∧
    ev matA u v + ev matB u v*r < 0 := by
  have hv' := hvu.trans hu'
  have hu1 : u ≤ 1 := by linarith
  have hv1 := hvu.trans hu1
  have hu2 : |u| ≤ 1 := by rwa [abs_of_pos hu]
  have hv2 : |v| ≤ 1 := by rwa [abs_of_pos hv]
  obtain ⟨_,_,_,hd,hd'⟩ := factors hu hv hu1 hv1
  have hd0 : 0 < common u v := by linarith
  have ha : 0 < u^6*v^8 := by positivity
  have hb : 0 < u^9*v^7 := by positivity
  have hc : 0 < u^5*v^9 := by positivity
  have hca : u^5*v^9 ≤ u^6*v^8 := by
    linarith only [mul_le_mul_of_nonneg_left hvu (show 0 ≤ u^5*v^8 by positivity)]
  have hc₁ := scaled_error ha.le hu.le hu'
    ((partC_bound hu2 hv2).trans (by norm_num))
  have hc₂ := scaled_error ha.le hv.le hv'
    ((partH_bound hu2 hv2).trans (by norm_num))
  have hc₃ := scaled_error hc.le hv.le hv'
    ((partI_bound hu2 hv2).trans (by norm_num))
  have hc₄ : |common u v*bb u v*t| ≤ u^6*v^8 := by
    rw [abs_mul,abs_mul,abs_of_pos hd0,abs_of_nonneg ht]
    have hbb := bb_bound hu2 hv2
    calc common u v * |bb u v| * t
      _ ≤ 1764*627*(4*u^6*v^9) := by gcongr
      _ ≤ u^6*v^8 := by linarith only [mul_le_mul_of_nonneg_left hv' ha.le,ha]
  rw [aa_eq, bb_eq]
  have hr : common u v * (aa u v + bb u v*r) = residual u v + common u v*bb u v*t := by
    rw [← certificate,← hs]
    ring
  unfold residual at hr
  have h₁ := abs_le.mp hc₁
  have h₂ := abs_le.mp hc₂
  have h₃ := abs_le.mp hc₃
  have h₄ := abs_le.mp hc₄
  constructor
  · apply le_of_mul_le_mul_left _ hd0
    unfold errorScale
    linarith only [hr,ha,hb,hc,hca,h₁.1,h₂.1,h₃.1,h₄.1,
      mul_le_mul_of_nonneg_right hd (add_pos ha hb).le]
  · apply lt_of_mul_lt_mul_left _ hd0.le
    linarith only [hr,ha,hb,hca,h₁.2,h₂.2,h₃.2,h₄.2]

def five (u v : ℚ) :=
  u^2 + v^2 + (u*v/facE u v)^2 + (u*v^2/facF u v)^2 + (u^2*v^3/facG u v)^2

theorem five_clear {u v : ℚ} (he : 1 ≤ facE u v) (hf : 1 ≤ facF u v)
    (hg : 1 ≤ facG u v) : common u v * five u v = cleared u v := by
  have h₁ : 0 < facE u v := by linarith
  have h₂ : 0 < facF u v := by linarith
  have h₃ : 0 < facG u v := by linarith
  unfold five cleared common
  field_simp

theorem five_sign {x y z w h t r : ℚ} (hx : 10000000 ≤ x) (hy : x ≤ y)
    (hz : z = x*y+1) (hw : w = y*z+1) (hh : h = z*w+1)
    (ht : 0 ≤ t) (ht' : t ≤ 4/h^3)
    (hr : r = 1/x^2+1/y^2+1/z^2+1/w^2+1/h^2+t) :
    -100*errorScale (1/x) (1/y) ≤ ev matA (1/x) (1/y) + ev matB (1/x) (1/y)*r ∧
    ev matA (1/x) (1/y) + ev matB (1/x) (1/y)*r < 0 := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < z := by rw [hz]; positivity
  have hw0 : 0 < w := by rw [hw]; positivity
  have hh0 : 0 < h := by rw [hh]; positivity
  let u := 1/x
  let v := 1/y
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hux : u ≤ 1/10000000 := one_div_le_one_div_of_le (by norm_num) hx
  have hvu : v ≤ u := one_div_le_one_div_of_le hx0 hy
  obtain ⟨he,hf,hg,_,_⟩ := factors hu hv (by linarith) (by linarith)
  have hz' : facE u v = u*v*z := by
    unfold facE u v
    rw [hz]
    field_simp
  have hw' : facF u v = u*v^2*w := by
    unfold facF
    rw [hz', hw]
    unfold v
    field_simp
  have hh' : facG u v = u^2*v^3*h := by
    unfold facG
    rw [hz', hw',hh]
    ring
  apply sign_bound hu hv hux hvu ht
  · have h1 : 1/h ≤ u^2*v^3 := (div_le_iff₀ hh0).mpr (by rw [← hh']; exact hg)
    calc t ≤ 4/h^3 := ht'
         _ = 4*(1/h)^3 := by ring
         _ ≤ 4*(u^2*v^3)^3 := by gcongr
         _ = 4*u^6*v^9 := by ring
  · have hr' : r-t = five u v := by
      rw [hr,add_sub_cancel_right]
      unfold five
      rw [hz',hw',hh']
      unfold u v
      field_simp
    rw [hr']
    exact five_clear he hf hg

/-- An explicit five-root height obstruction with an arbitrary admissible tail. -/
theorem five_root_height {x y z w h : ℕ} {t r : ℚ} (hx : 10000000 ≤ x) (hy : x ≤ y)
    (hxy : x^3 ≤ 4*y^2) (hz : z = x*y+1) (hw : w = y*z+1) (hh : h = z*w+1)
    (ht : 0 ≤ t) (ht' : t ≤ 4/(h:ℚ)^3)
    (hr : r = 1/(x:ℚ)^2+1/(y:ℚ)^2+1/(z:ℚ)^2+1/(w:ℚ)^2+1/(h:ℚ)^2+t) :
    min (x*y^3) (x^4*y^2) ≤ 200*r.den ∧ x^11 ≤ (1600*r.den)^2 := by
  have hs := five_sign (x:=(x:ℚ)) (y:=(y:ℚ)) (z:=(z:ℚ)) (w:=(w:ℚ)) (h:=(h:ℚ))
    (by exact_mod_cast hx) (by exact_mod_cast hy) (by exact_mod_cast hz)
    (by exact_mod_cast hw) (by exact_mod_cast hh) ht ht' hr
  exact pade_height matA matB (by omega) (by omega) hxy r hs.1 hs.2

end OMA.PadeHeight
