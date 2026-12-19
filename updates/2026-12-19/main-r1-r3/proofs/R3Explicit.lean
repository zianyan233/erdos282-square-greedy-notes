import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Arithmetic of positive unit remainders with square defects

The input to the transition lemmas is the exact rounded step in section 1 of
R3_EXPLICIT.md. The last statement is the integer obstruction on curve
degrees. The geometric hypotheses producing those degrees are on paper.
-/

namespace OMA.SquareDefects

/-- Exact divisibility when both neighboring remainders are units.
The equation for b' is the cross-multiplied subtraction equation. -/
theorem unit_divisor {x b b' s : ℕ} (hb : b+s = x^2)
    (hsub : b*b' + b*x^2 = b'*x^2) : s ∣ x^4 := by
  refine ⟨b' + x^2, ?_⟩
  nlinarith [congrArg (fun v : ℕ => v*(b'+x^2)) hb]

/-- The candidate X=u-⌊y/2⌋ is the exact ceiling of the next
inverse square root, for every incoming root x≥32. -/
theorem square_step_ceiling {x y u d X b : ℕ} (hx : 32 ≤ x)
    (hy : 0 < y) (hg : y^2 < 2*x) (hu : x^2 = u*y)
    (hd : y = 2*d ∨ y = 2*d+1)
    (hX : X+d = u) (hb : b + u*y = u^2) :
    b < X^2 ∧ X^2+1 < b+2*X := by
  have h4 : 4*y < x := by
    by_contra! h
    have hh : x^2 ≤ (4*y)^2 := Nat.pow_le_pow_left h 2
    nlinarith
  have hbig : 2*y^2 < u := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right y h, Nat.mul_lt_mul_of_pos_right h4
      (show 0 < x by omega), Nat.mul_lt_mul_of_pos_right hg hy]
  rcases hd with hd | hd <;> subst y <;> subst u
  · have : 0 < d := by omega
    constructor <;> nlinarith
  · constructor <;> nlinarith

/-- Arithmetic at an odd defect root 2d+1 after the ceiling has picked X. -/
theorem odd_transition {u d X Y b : ℕ} (hX : X+d = u)
    (hb : b + u*(2*d+1) = u^2) (hY : Y^2 + b = X^2) :
    Y^2 = u + d^2 ∧ X + d*(d+1) = Y^2 := by
  subst u
  constructor <;> nlinarith

/-- One further positive unit fraction gives the short divisor bound. -/
theorem next_divisor {d X Y : ℕ} (hX : X + d*(d+1) = Y^2)
    (hY : Y ∣ X^2) : Y ∣ (d*(d+1))^2 := by
  have ha : Y ∣ X + d*(d+1) := by
    rw [hX]
    exact dvd_pow_self Y (by decide : 2 ≠ 0)
  have h : Y ∣ (d*(d+1))^2 + X*(X + d*(d+1)) := by
    rw [show (d*(d+1))^2 + X*(X + d*(d+1)) =
       d*(d+1)*(X+d*(d+1)) + X^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_right ha _) hY
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right ha X)).mpr h

/-- The ninth power bound when the odd defect root y exceeds one. -/
theorem odd_cap {x y u d Y : ℕ} (hy : y = 2*d+1) (hd : 0 < d)
    (hx : x^2 = u*y) (hY : Y^2 = u + d^2)
    (hdiv : Y ∣ (d*(d+1))^2) : x^2 < y^9 := by
  have hyp : 0 < y := by omega
  have he : d*(d+1) < y^2 := by rw [hy]; nlinarith
  have hbound := Nat.le_of_dvd (by positivity) hdiv
  have hl : Y < (y^2)^2 := lt_of_le_of_lt hbound
    (Nat.pow_lt_pow_left he (by decide : 2 ≠ 0))
  have hu : u < ((y^2)^2)^2 := lt_of_le_of_lt (by omega : u ≤ Y^2)
    (Nat.pow_lt_pow_left hl (by decide : 2 ≠ 0))
  rw [hx,show y^9 = ((y^2)^2)^2*y by ring]
  exact Nat.mul_lt_mul_of_pos_right hu hyp

/-- Two preceding even steps force the opposite height inequality. -/
theorem two_even_lower {a b x y : ℕ} (hy : 0 < y) (ha : 8*y^2 < a)
    (hb : a^2 = (b+2*y)*(4*y)) (hx : b^2 = (x+y)*(2*y)) :
    y^9 < x^2 := by
  have ha' := Nat.pow_lt_pow_left ha (by decide : 2 ≠ 0)
  have hb' : 8*y^3 < b := by
    by_contra! he
    have he' := Nat.mul_le_mul_right (4*y) he
    have h2 : y^2 ≤ y^4 := Nat.pow_le_pow_right hy (by decide)
    nlinarith
  have hb'' := Nat.pow_lt_pow_left hb' (by decide : 2 ≠ 0)
  have hx' : y^5 < x := by
    by_contra! he
    have he' := Nat.mul_le_mul_right (2*y) he
    have h2 : y^2 ≤ y^6 := Nat.pow_le_pow_right hy (by decide)
    nlinarith
  exact lt_of_le_of_lt (Nat.pow_le_pow_right hy (by decide : 9 ≤ 10))
    (by rw [show y^10 = (y^5)^2 by ring]
        exact Nat.pow_lt_pow_left hx' (by decide))

/-- With d=(x-1)/2 the exceptional case y=1 forces d≤2. -/
theorem exceptional_one {d Z : ℕ} (hZ : Z^2 = (2*d+1)^3+d^2)
    (hdiv : Z ∣ (d*(d+1))^2) : d ≤ 2 := by
  let F := 8*d^2 + 5*d + 1
  have hF : Z^2 = (d+1)*F := by unfold F; rw [hZ]; ring
  have hc : d.Coprime F := by
    apply Nat.dvd_one.mp
    apply (Nat.dvd_add_iff_left
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d F) (8*d+5))).mpr
    rw [show 1+d*(8*d+5) = F by unfold F; ring]
    exact Nat.gcd_dvd_right _ _
  have hh : F ∣ d^4*(d+1)^3 := by
    have ht := pow_dvd_pow_of_dvd hdiv 2
    rw [hF,show ((d*(d+1))^2)^2 = (d+1)*(d^4*(d+1)^3) by ring] at ht
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) ht
  have hd : F ∣ (d+1)^3 := (hc.pow_left 4).symm.dvd_of_dvd_mul_left hh
  have h4 : F ∣ 4^3 := by
    have hm : F ∣ ((8*d-3)*(d+1))^3 := by
      rw [mul_pow]
      exact dvd_mul_of_dvd_right hd _
    by_cases h : d = 0
    · subst d
      norm_num [F]
    have he : (8*d-3)*(d+1)+4 = F := by
      have hh' : 8*d-3+3 = 8*d := by omega
      unfold F
      nlinarith [congrArg (fun b : ℕ => b*(d+1)) hh']
    let v := (8*d-3)*(d+1)
    have hv : v+4 = F := he
    have hm' : F ∣ v^3 + 4^3 := by
      have hid : v^3 + 4^3 + 4*v*F = F*(v^2+4^2) := by rw [← hv]; ring
      apply (Nat.dvd_add_iff_left (dvd_mul_left F (4*v))).mpr
      rw [hid]
      exact dvd_mul_right _ _
    exact (Nat.dvd_add_iff_right hm).mpr hm'
  have hbound := Nat.le_of_dvd (by decide : 0 < 4^3) h4
  unfold F at hbound
  by_contra! h
  nlinarith

/-- An odd product larger than the fixed degree cannot be absorbed by
a tower of quadratic covers, whatever the exponent of two. -/
theorem degree_obstruction {p d a b : ℕ} (hp : Odd p) (hd : 0 < d)
    (hpd : d < p) (he : 2^a*d = b*p) : False := by
  have hv : p ∣ 2^a*d := by rw [he]; exact dvd_mul_left _ _
  have hc : p.Coprime 2 := Nat.coprime_two_right.mpr hp
  exact (not_le.mpr hpd) (Nat.le_of_dvd hd ((hc.pow_right a).dvd_of_dvd_mul_left hv))

end OMA.SquareDefects

#print axioms OMA.SquareDefects.unit_divisor
#print axioms OMA.SquareDefects.square_step_ceiling
#print axioms OMA.SquareDefects.odd_transition
#print axioms OMA.SquareDefects.next_divisor
#print axioms OMA.SquareDefects.odd_cap
#print axioms OMA.SquareDefects.two_even_lower
#print axioms OMA.SquareDefects.exceptional_one
#print axioms OMA.SquareDefects.degree_obstruction
