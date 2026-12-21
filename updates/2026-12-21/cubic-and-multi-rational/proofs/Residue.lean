import Contact
import Backward

/-! At the repelling fixed point the order is two or four.
Both multipliers give an odd valuation at three. -/
namespace SqResidue
open SqBackward Polynomial SqBlock SqContact
noncomputable section

theorem descendThree {d u v z : ℤ} (hd : (d : ZMod 3) ≠ 0) (hz : 0 < z)
    (eq : u^2+v^2 = 3*d*z^2) : False := by
  have e := congrArg (Int.cast : ℤ → ZMod 3) eq
  push_cast at e
  rw [show (3:ZMod 3) = 0 by decide,zero_mul,zero_mul] at e
  have l : ∀ a b : ZMod 3, a^2+b^2=0 → a=0 ∧ b=0 := by decide
  obtain ⟨a,b⟩ := l _ _ e
  obtain ⟨i,hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mp a
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v 3).mp b
  norm_num at hi hj
  have h : 3*(i^2+j^2) = d*z^2 := by
    rw [hi,hj] at eq
    linarith
  have t := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at t
  rw [show (3:ZMod 3) = 0 by decide,zero_mul] at t
  have k := (mul_eq_zero.mp t.symm).resolve_left hd
  obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).mp
    ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp k)
  norm_num at hw
  have next : i^2+j^2 = 3*d*w^2 := by
    rw [hw] at h
    linarith
  exact descendThree hd (by omega : 0 < w) next
termination_by z.toNat
decreasing_by omega

theorem twoSquares {m : ℕ} (hm : m = 2 ∨ m = 4) {a b : ℚ}
    (eq : a^2+b^2 = 5^m-1) : False := by
  let z : ℤ := a.den*b.den
  have hz : 0 < z := by
    unfold z
    have := a.den_pos
    have := b.den_pos
    positivity
  have j : (a.num*(b.den:ℤ))^2+(b.num*(a.den:ℤ))^2 = (5^m-1)*z^2 := by
    apply Int.cast_injective (α := ℚ)
    unfold z
    push_cast
    rw [← a.mul_den_eq_num,← b.mul_den_eq_num]
    linear_combination ((a.den:ℚ)*b.den)^2*eq
  rcases hm with rfl|rfl
  · rw [show (5:ℤ)^2-1 = 3*8 by norm_num] at j
    exact descendThree (by decide) hz j
  rw [show (5:ℤ)^4-1 = 3*208 by norm_num] at j
  exact descendThree (by decide) hz j

local instance : Fact (∀ r : ℚ, r ^ 2 ≠ -1 + 0 * r) := ⟨fun r => by nlinarith⟩

theorem gaussian {m : ℕ} (hm : m = 2 ∨ m = 4) {s q r b i j : ℚ}
    (sn : s ≠ 0) (qn : q ≠ 0) (bn : b ≠ 0) (pos : 0 < i^2+j^2)
    (h : s^2*((5:ℚ)^m-1)*r = q*b^2*(i^2+j^2)) :
    ∀ z : Gauss, z^2 ≠ algebraMap ℚ Gauss (-q*r) := by
  have mp : 0 < (5:ℚ)^m-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have qr : 0 < q*r := by
    have e : s^2*((5:ℚ)^m-1)*(q*r) = q^2*b^2*(i^2+j^2) := by
      linear_combination q*h
    exact pos_of_mul_pos_right (a := s^2*((5:ℚ)^m-1)) (by rw [e]; positivity) (by positivity)
  intro z e
  rw [pow_two] at e
  have a := congrArg QuadraticAlgebra.re e
  have d := congrArg QuadraticAlgebra.im e
  change z.re*z.re + -1*z.im*z.im = -q*r at a
  change z.re*z.im+z.im*z.re + 0*z.im*z.im = 0 at d
  have im : z.im ≠ 0 := by intro he; rw [he] at a; nlinarith
  have re : z.re = 0 := (mul_eq_zero.mp (show z.re*z.im = 0 by linarith)).resolve_right im
  rw [re] at a
  have t : z.im^2 = q*r := by linarith
  apply twoSquares hm (a := q*b*i/(s*z.im)) (b := q*b*j/(s*z.im))
  rw [div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero _ (mul_ne_zero sn im)),mul_pow s,t]
  linear_combination -q*h

variable {P Q S G W R N U : Poly} {y : ℚ}

theorem base (p : Q*S^2 ≠ 0) (co : IsCoprime R (Q*S^2)) (n : N ≠ 0) (u : U ≠ 0)
    (ep : W^2 * (Q*S^2).comp G = Q*S^2*(N*U)^2)
    (er : W^2 * R.comp G = R*(N*U)^2-Q*S^2*(N^2+U^2))
    (fix : G.eval y = y) (py : (Q*S^2).eval y = 0) (dy : (derivative G).eval y = 5)
    (qy : Q.eval y ≠ 0) (wn : W ≠ 0) (dw : W.natDegree ≤ 2) :
    ∀ z : Gauss, z^2 ≠ algebraMap ℚ Gauss ((-Q*R).eval y) := by
  let m := (Q*S^2).rootMultiplicity y
  have mp : 0 < m := (rootMultiplicity_pos p).mpr (show (Q*S^2).IsRoot y from py)
  have rep : (derivative G).eval y ^ m ≠ 1 := by
    rw [dy]; exact (one_lt_pow₀ (by norm_num : (1:ℚ) < 5) mp.ne').ne'
  obtain ⟨w,j,Z,s,A,B,wd,o,fac,zy,sn,pos,e⟩ :=
    contact p co n u ep er fix py one_ne_zero wn (by rw [C_1,one_mul]) rep
  change 2*w = m+2*j at o
  change Q*S^2 = (X-C y)^m*Z at fac
  have hm : m = 2 ∨ m = 4 := by omega
  have sd : (X-C y)^(m/2) ∣ S := by
    have sn : S ≠ 0 := by intro h; simp [h] at p
    have k : m = S.rootMultiplicity y+S.rootMultiplicity y := by
      unfold m
      rw [rootMultiplicity_mul p,rootMultiplicity_eq_zero qy,zero_add,pow_two,
        rootMultiplicity_mul (mul_ne_zero sn sn)]
    rw [show m/2 = S.rootMultiplicity y by omega]
    exact pow_rootMultiplicity_dvd S y
  obtain ⟨L,hl⟩ := sd
  have zq : Z = Q*L^2 := by
    apply mul_left_cancel₀ (pow_ne_zero m (X_sub_C_ne_zero y))
    rw [hl,mul_pow,← pow_mul,show m/2*2=m by omega] at fac
    linear_combination -fac
  rw [dy,one_mul,zq,eval_mul,eval_pow] at e
  have ly : L.eval y ≠ 0 := fun h => zy (by simp [zq,h])
  rw [eval_mul,eval_neg]
  exact gaussian hm sn qy ly pos e

end
end SqResidue
#print axioms SqResidue.descendThree
#print axioms SqResidue.twoSquares
#print axioms SqResidue.gaussian
#print axioms SqResidue.base
