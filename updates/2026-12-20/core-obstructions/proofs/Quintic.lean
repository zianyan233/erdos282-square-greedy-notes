import Elimination
import Block

/-!
# Polynomial approximation at infinity for degrees three and five
-/

open Polynomial SqElim SqBlock
namespace SqQuintic
noncomputable section

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def term (i : ℕ) (x : ℚ) : Poly := C x * X^i

def quad (a b q : ℚ) : Poly :=
  term 2 (1-4*b) + term 1 (2*a-4*a*b) + term 0 (a^2-4*b^2*q)

def sextic (a b q : ℚ) : Poly :=
  term 6 8 + term 5 (16*a) + term 4 (8*a^2+16*b*q+8*q) +
  term 3 (16*a*b*q+16*a*q) + term 2 (8*a^2*q+8*b^2*q^2+12*b*q^2+q^2) +
  term 1 (12*a*b*q^2+2*a*q^2) + term 0 (a^2*q^2+4*b^2*q^3)

def approx (a b q : ℚ) : Poly :=
  term 5 (8*(1-4*b)^5) + term 4 ((1-4*b)^4*f1 a b) +
  term 3 ((1-4*b)^3*f2 a b q) + term 2 ((1-4*b)^2*f3 a b q) +
  term 1 ((1-4*b)*f4 a b q) + term 0 (f5 a b q)

def err (a b q : ℚ) : Poly :=
  quad a b q * approx a b q ^ 2 - term 0 ((1-4*b)^11) * sextic a b q ^ 2

theorem termMul (i j : ℕ) (x y : ℚ) : term i x * term j y = term (i+j) (x*y) := by
  unfold term; rw [map_mul,pow_add]; ring

theorem termCoeff (i j : ℕ) (x : ℚ) : (term i x).coeff j = if j = i then x else 0 := by
  simp [term,coeff_C_mul,coeff_X_pow]

theorem distL (x y z : Poly) : (x+y)*z = x*z+y*z := add_mul ..
theorem distR (x y z : Poly) : x*(y+z) = x*y+x*z := mul_add ..
theorem square (x : Poly) : x^2 = x*x := pow_two _

variable {a b q : ℚ}

-- Expand the finite convolutions before normalizing their scalar coefficients.
local macro "top_coeff" : tactic => `(tactic|
  (simp only [err, approx, sextic, quad, square, distL, distR, termMul,
    coeff_sub, coeff_add, termCoeff, Nat.reduceAdd]
   simp
   all_goals try unfold f1
   all_goals try unfold f2
   all_goals try unfold f3
   all_goals try unfold f4
   all_goals try unfold f5
   all_goals try unfold f6
   all_goals try unfold f7
   all_goals ring))

theorem approxDeg (a b q : ℚ) (l : 0 < 1-4*b) :
    (approx a b q).natDegree = 5 := by
  have hi : (approx a b q).natDegree ≤ 5 := by
    unfold approx term
    compute_degree!
  have c : (approx a b q).coeff 5 = 8*(1-4*b)^5 := by
    norm_num [approx,termCoeff]
  by_contra h
  have z := coeff_eq_zero_of_natDegree_lt (by omega : (approx a b q).natDegree < 5)
  rw [c] at z
  exact (by positivity : 8*(1-4*b)^5 ≠ 0) z

theorem errDeg (a b q : ℚ) : (err a b q).natDegree ≤ 6 := by
  have init : (err a b q).natDegree ≤ 12 := by
    unfold err approx quad sextic term
    compute_degree!
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases h : 12 < j
  · exact coeff_eq_zero_of_natDegree_lt (init.trans_lt h)
  interval_cases j <;> top_coeff

theorem sixth (a b q : ℚ) :
    (err a b q).coeff 6 = -16*(1-4*b)^5*f6 a b q := by top_coeff

theorem fifth (a b q : ℚ) :
    (err a b q).coeff 5 = -16*(1-4*b)^4*f7 a b q -
      2*(1-4*b)^4*(8*(2*a-4*a*b)+f1 a b)*f6 a b q := by top_coeff

theorem constrain (l : 0 < 1-4*b) (nq : q ≠ 0)
    (e : (err a b q).natDegree ≤ 4) : b = 0 := by
  have p := coeff_eq_zero_of_natDegree_lt (by omega : (err a b q).natDegree < 6)
  rw [sixth] at p
  have r := (mul_eq_zero.mp p).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ l.ne'))
  have s := coeff_eq_zero_of_natDegree_lt (by omega : (err a b q).natDegree < 5)
  rw [fifth,r,mul_zero,sub_zero] at s
  exact eliminate nq l r ((mul_eq_zero.mp s).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ l.ne')))

theorem unique (l : 0 < 1-4*b) (nq : q ≠ 0) (Y : Poly)
    (deg : (quad a b q).natDegree = 2)
    (small : (quad a b q*Y^2 - C ((1-4*b)^11)*sextic a b q^2).natDegree ≤ 4) :
    b = 0 := by
  have z := ne_zero_of_natDegree_gt (by omega : 0 < (quad a b q).natDegree)
  have e : (quad a b q*(Y^2-approx a b q^2)).natDegree ≤ 6 := by
    rw [show quad a b q*(Y^2-approx a b q^2) =
        (quad a b q*Y^2 - C ((1-4*b)^11)*sextic a b q^2) - err a b q by
      unfold err term; rw [pow_zero,mul_one]; ring]
    exact (natDegree_sub_le _ _).trans (max_le (by omega) (errDeg a b q))
  have same : Y^2-approx a b q^2 = 0 := by
    by_contra ne
    rw [natDegree_mul z ne] at e
    exact ne (squareGap (by rw [approxDeg a b q l]; omega))
  apply constrain l nq
  unfold err term
  rw [pow_zero,mul_one,← sub_eq_zero.mp same]
  exact small

end
end SqQuintic
#print axioms SqQuintic.termMul
#print axioms SqQuintic.termCoeff
#print axioms SqQuintic.distL
#print axioms SqQuintic.distR
#print axioms SqQuintic.square
#print axioms SqQuintic.approxDeg
#print axioms SqQuintic.errDeg
#print axioms SqQuintic.sixth
#print axioms SqQuintic.fifth
#print axioms SqQuintic.constrain
#print axioms SqQuintic.unique
