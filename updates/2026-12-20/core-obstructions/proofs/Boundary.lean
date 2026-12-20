import Cubic

/-!
# The equality case 2b = 3a at the minimum pole degree

If H is a scalar times a square and N²-H has degree a, the middle
coefficient argument gives H=(N+c)². The other subtraction would then
give a polynomial parametrization of a nonsingular cubic.
-/

namespace SqBoundary
open Polynomial SqBlock SqCubic
noncomputable section

variable {N U R P G H K Q S V : Poly}

theorem discriminant {c e : ℚ} (hc : c ≠ 0) :
    27*e^2 - 32*(c^4)^3 ≠ 0 := by
  intro bad
  have eq := sub_eq_zero.mp bad
  have en : e ≠ 0 := by
    intro h
    rw [h] at eq
    simp [hc] at eq
  have h := congrArg (padicValRat 2) eq
  have two : padicValRat 2 2 = 1 := by simpa using padicValRat.self (by decide : 1 < 2)
  have three : padicValRat 2 27 = 0 := by
    have h := padicValRat.of_nat (p := 2) (n := 27)
    rw [padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ (27:ℕ))] at h
    norm_num at h
    exact h
  rw [padicValRat.mul (by norm_num : (27:ℚ) ≠ 0) (pow_ne_zero _ en),
    padicValRat.mul (by norm_num : (32:ℚ) ≠ 0) (pow_ne_zero _ (pow_ne_zero _ hc)),
    three, show (32:ℚ) = 2^5 by norm_num, padicValRat.pow, padicValRat.pow,
    padicValRat.pow, padicValRat.pow,two] at h
  omega

/-- The derivative would have to be divisible by a larger polynomial. -/
theorem noParam {c e : ℚ} (hc : c ≠ 0) (kp : 0 < K.natDegree)
    (big : K.natDegree ≤ U.natDegree)
    (eq : 16*C (c^4)*U^2-K^3+2*C (c^4)*K = C e) : False := by
  let d := C (c^4)
  let M := 3*K^2-2*d
  have h := congrArg derivative eq
  simp only [derivative_add,derivative_sub,derivative_mul,derivative_pow,derivative_C,
    derivative_ofNat, Nat.cast_ofNat] at h
  norm_num at h
  have mult : U ∣ M * derivative K := by
    refine ⟨32*d*derivative U,?_⟩
    unfold M d
    simp only [map_pow,map_ofNat] at h ⊢
    linear_combination -h
  have u : U ∣ (3*C e-4*d*K)*derivative K := by
    convert dvd_sub (dvd_mul_right U (48*d*U*derivative K))
      (dvd_mul_of_dvd_right mult K) using 1
    unfold M d
    linear_combination -3*derivative K*eq
  have dv : U ∣ C (27*e^2-32*(c^4)^3)*derivative K := by
    convert dvd_add (dvd_mul_of_dvd_right u (3*(3*C e+4*d*K)))
      (dvd_mul_of_dvd_right mult (16*d^2)) using 1
    unfold M d
    simp only [map_sub,map_mul,map_pow,map_ofNat]
    ring
  have nz := derivative_ne_zero.mpr kp.ne'
  have small := natDegree_le_of_dvd dv
    (mul_ne_zero (C_ne_zero.mpr (discriminant hc)) nz)
  rw [natDegree_C_mul (discriminant hc),natDegree_derivative] at small
  omega

theorem boundary (n : 0 < N.natDegree) (u : N.natDegree ≤ U.natDegree)
    (k : K.natDegree = N.natDegree) (v : V.natDegree ≤ K.natDegree)
    (gap : K = N^2-H) (eq : V = K*U^2-H*N^2)
    (fac : H = Q*S^2) (q : Q.natDegree = 0) : False := by
  have low : K.natDegree < (N^2).natDegree := by rw [natDegree_pow]; omega
  have h : H = N^2-K := by linear_combination gap
  have hd := congrArg natDegree h
  rw [natDegree_sub_eq_left_of_natDegree_lt low,natDegree_pow] at hd
  have hn := ne_zero_of_natDegree_gt (by omega : 0 < H.natDegree)
  have nz := mul_ne_zero_iff.mp (fac ▸ hn : Q*S^2 ≠ 0)
  have deg := congrArg natDegree fac
  rw [natDegree_mul nz.1 nz.2,natDegree_pow] at deg
  obtain ⟨A,B,ac,ab,db⟩ := middle (U := S) (W := N) q n (by omega) (by
    rw [← fac,h,show N^2-K-N^2 = -K by ring, natDegree_neg,k])
  let c := B.coeff 0
  have form : H = (N+C c)^2 := by
    unfold c
    rw [fac,← ac,← mul_pow,ab,← eq_C_of_natDegree_eq_zero db]
  have kp : 0 < K.natDegree := by omega
  have kn := ne_zero_of_natDegree_gt kp
  have cn : c ≠ 0 := by
    intro bad
    simp only [bad,C_0,add_zero] at form
    exact kn (by rw [gap,form,sub_self])
  let E := 16*C (c^4)*U^2-K^3+2*C (c^4)*K
  have id : K*E = C (16*c^4)*V+C (c^8) := by
    unfold E
    rw [eq,gap,form]
    simp only [map_mul,map_ofNat,map_pow]
    ring
  have small : (K*E).natDegree ≤ K.natDegree := by
    rw [id]
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans v) (by simp)
  have ec : E.natDegree = 0 := by
    by_cases z : E = 0
    · simp [z]
    rw [natDegree_mul kn z] at small
    omega
  exact noParam cn kp (k.trans_le u) (eq_C_of_natDegree_eq_zero ec)

/-- At f=2a the original denominator can never be a scalar times a
square, including on the boundary 2b=3a. -/
theorem noSquareDenominator (e : Telescope [N,U] R P G 1) (p : P ≠ 0)
    (co : IsCoprime R P) (n : 0 < N.natDegree)
    (first : 3*N.natDegree ≤ 2*U.natDegree)
    (last : 3*U.natDegree ≤ 2*G.natDegree*N.natDegree)
    (f : P.natDegree = 2*N.natDegree)
    (fac : P = Q*S^2) (q : Q.natDegree = 0) : False := by
  obtain ⟨_,_,H,K,V,_,kn,_,_,k,v,gap,eq,_,_,r,rn,hr⟩ := lowerFace e p co n first last f
  have sh : H = C r * Q * S^2 := by rw [hr,fac,mul_assoc]
  have cq : (C r * Q).natDegree = 0 := by rw [natDegree_C_mul rn,q]
  rcases lt_or_eq_of_le (by omega : K.natDegree ≤ N.natDegree) with l|l
  · exact noScalarSquare n kn l gap sh cq
  exact boundary n (by omega) l (by omega) gap eq sh cq

end
end SqBoundary
#print axioms SqBoundary.discriminant
#print axioms SqBoundary.noParam
#print axioms SqBoundary.boundary
#print axioms SqBoundary.noSquareDenominator
