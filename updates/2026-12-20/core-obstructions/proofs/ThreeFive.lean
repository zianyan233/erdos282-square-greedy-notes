import Cubic
import Quintic

/-!
# Complete exclusion of degree tuple (3,5,3,6)

Center the quadratic odd part over ℚ. The small gap from N² determines the
first root up to sign. The next approximation is unique up to sign as well,
so the two coefficient constraints from SqQuintic are necessary.
-/

open Polynomial SqBlock SqCubic SqQuintic
namespace SqThreeFive
noncomputable section
set_option maxHeartbeats 1800000

variable {Q S N U H K V G P R : Poly} {a b q c : ℚ}

def shape (a b q : ℚ) : Poly := X^2 + C a * X + C (q*b)
def main (a b q : ℚ) : Poly := 2*X*shape a b q + C q*(X+C a)

theorem expandTwo (d : Q.natDegree = 2) :
    Q = C Q.leadingCoeff * X^2 + C (Q.coeff 1)*X + C (Q.coeff 0) := by
  rw [leadingCoeff,d]
  exact eq_quadratic_of_degree_le_two (by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (by omega : 0 < Q.natDegree)),d]
    norm_num)

theorem center (d : Q.natDegree = 2) (sf : Squarefree Q) :
    ∃ t q : ℚ, q ≠ 0 ∧ Q.comp (X+C t) = C Q.leadingCoeff * (X^2+C q) := by
  let u := Q.leadingCoeff
  let v := Q.coeff 1
  let w := Q.coeff 0
  let t := -v/(2*u)
  let q := (u*t^2+v*t+w)/u
  have un : u ≠ 0 := leadingCoeff_ne_zero.mpr sf.ne_zero
  have l : 2*u*t+v = 0 := by unfold t; field_simp; ring
  have k : u*q = u*t^2+v*t+w := by unfold q; field_simp
  have eq : Q = C u*((X-C t)^2+C q) := by
    conv_lhs => rw [expandTwo d]
    change C u*X^2+C v*X+C w = _
    have z := congrArg (C : ℚ →+* Poly) l
    have y := congrArg (C : ℚ →+* Poly) k
    simp only [map_add,map_mul,map_pow,map_zero,map_ofNat] at z y
    linear_combination (X-C t)*z - y
  refine ⟨t,q,?_,?_⟩
  · intro h
    have j := sf (X-C t) (by rw [eq,h,C_0,add_zero,pow_two]; exact dvd_mul_left _ _)
    have := natDegree_eq_zero_of_isUnit j
    rw [natDegree_X_sub_C] at this
    contradiction
  · change _ = C u * _
    conv_lhs => rw [eq]
    rw [mul_comp,C_comp,add_comp,pow_comp,sub_comp,X_comp,C_comp,C_comp,add_sub_cancel_right]

theorem centeredSquare (sd : S.natDegree = 2) (nq : q ≠ 0) (t : ℚ) :
    ∃ a b : ℚ, S.comp (X+C t) = C S.leadingCoeff * shape a b q := by
  let W := S.comp (X+C t)
  have dw : W.natDegree = 2 := by unfold W; rw [natDegree_comp,sd,natDegree_X_add_C]
  have lw : W.leadingCoeff = S.leadingCoeff := by
    unfold W
    rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; decide),leadingCoeff_X_add_C,one_pow,mul_one]
  let s := S.leadingCoeff
  have sn : s ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < S.natDegree))
  let a := W.coeff 1/s
  let b := W.coeff 0/(s*q)
  have h : s*a = W.coeff 1 := by unfold a; field_simp
  have i : s*(q*b) = W.coeff 0 := by unfold b; field_simp
  refine ⟨a,b,?_⟩
  change W = C s * _
  conv_lhs => rw [expandTwo dw,lw,← h,← i]
  unfold shape
  rw [map_mul,map_mul]
  change C s * X^2 + C s*C a*X + C s*C (q*b) = _
  ring

theorem shapeId (a b q : ℚ) :
    main a b q ^ 2 - 4*(X^2+C q)*shape a b q ^ 2 = C (q^2) * quad a b q ∧
    2*main a b q ^ 2 - C (q^2)*quad a b q = sextic a b q := by
  unfold main shape quad sextic term
  simp only [map_sub,map_add,map_mul,map_pow,map_one,map_ofNat]
  constructor <;> ring

theorem quadData (a b q : ℚ) :
    (quad a b q).natDegree ≤ 2 ∧ (quad a b q).coeff 2 = 1-4*b := by
  constructor
  · unfold quad term; compute_degree!
  · norm_num [quad,termCoeff]

/-- Recover both scaled identities using only a polynomial square gap. -/
theorem recover (p : H = C (c^2)*(X^2+C q)*shape a b q^2)
    (nd : N.natDegree = 3) (kd : K.natDegree = 2) (gap : K = N^2-H) :
    4*K = C (c^2*q^2)*quad a b q ∧
    4*(2*N^2-K) = C (c^2)*sextic a b q := by
  obtain ⟨id₁,id₂⟩ := shapeId a b q
  have e : (C c*main a b q)^2-(2*N)^2 = C (c^2*q^2)*quad a b q - 4*K := by
    rw [gap,p,map_mul,mul_pow (C c),← map_pow]
    linear_combination C (c^2)*id₁
  have z := squareGap (A := C c*main a b q) (B := 2*N) (by
    have two : (2*N).natDegree = N.natDegree := by
      simpa only [map_ofNat] using natDegree_C_mul (p := N) (by norm_num : (2:ℚ) ≠ 0)
    have four : (4*K).natDegree ≤ K.natDegree := by
      simpa only [map_ofNat] using natDegree_C_mul_le (4:ℚ) K
    rw [e,two,nd]
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    have le := (natDegree_C_mul_le (c^2*q^2) _).trans (quadData a b q).1
    omega)
  rw [mul_pow (C c),← map_pow] at z
  have r : 4*K = C (c^2*q^2)*quad a b q := by
    rw [mul_pow (C c),← map_pow,z] at e
    linear_combination e
  refine ⟨r,?_⟩
  rw [map_mul] at r
  linear_combination -2*z - r + C (c^2)*id₂

theorem scalar (cn : c ≠ 0) (nq : q ≠ 0)
    (kd : K.natDegree = 2) (lead : K.leadingCoeff * U.leadingCoeff^2 = c^4)
    (rk : 4*K = C (c^2*q^2)*quad a b q) :
    0 < 1-4*b ∧ (quad a b q).natDegree = 2 ∧
    ∃ y : ℚ, c^4*y^2 = 16*(1-4*b)^11*(c^2*q^2) := by
  have f : (4*K).natDegree = K.natDegree := by
    simpa only [map_ofNat] using natDegree_C_mul (p := K) (by norm_num : (4:ℚ) ≠ 0)
  have deg := congrArg natDegree rk
  rw [f,kd,natDegree_C_mul (by positivity : c^2*q^2 ≠ 0)] at deg
  have d := congrArg leadingCoeff rk
  have lc : (quad a b q).leadingCoeff = 1-4*b := by
    rw [leadingCoeff,← deg]; exact (quadData a b q).2
  rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,lc,show (4:Poly).leadingCoeff = 4 by
    simpa only [map_ofNat] using leadingCoeff_C (4:ℚ)] at d
  have j : c^2*q^2*(1-4*b)*U.leadingCoeff^2 = 4*c^4 := by
    rw [← d, mul_assoc,lead]
  have un : U.leadingCoeff ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0),mul_zero] at lead
    exact (pow_ne_zero 4 cn) lead.symm
  refine ⟨?_,deg.symm,8*(1-4*b)^5/U.leadingCoeff,?_⟩
  · apply pos_of_mul_pos_left (a := 1-4*b) (b := c^2*q^2*U.leadingCoeff^2) _
      (by positivity)
    nlinarith only [j,show 0 < c^4 by positivity]
  · rw [div_pow,← mul_div_assoc,div_eq_iff (pow_ne_zero _ un)]
    linear_combination -16*(1-4*b)^10*j

theorem centeredGap (cn : c ≠ 0) (nq : q ≠ 0)
    (p : H = C (c^2)*(X^2+C q)*shape a b q^2)
    (nd : N.natDegree = 3) (kd : K.natDegree = 2) (gap : K = N^2-H)
    (lead : K.leadingCoeff*U.leadingCoeff^2 = c^4)
    (errd : (K*U^2-H*N^2).natDegree ≤ 4) : ∃ A : Poly, K = A^2 := by
  obtain ⟨rk,rs⟩ := recover p nd kd gap
  obtain ⟨l,deg,y,hy⟩ := scalar cn nq kd lead rk
  have zero : b = 0 := by
    apply SqQuintic.unique l nq (C y*U) deg
    have vc : (4*(K*U^2-H*N^2)).natDegree ≤ 4 := by
      have h := (natDegree_C_mul_le (4:ℚ) _).trans errd
      rwa [map_ofNat] at h
    have vv : (4*(K*U^2-H*N^2)-K^2).natDegree ≤ 4 := by
      apply (natDegree_sub_le _ _).trans
      rw [natDegree_pow,kd]; omega
    have w := congrArg (C : ℚ →+* Poly) hy
    simp only [map_mul,map_ofNat] at w
    have id : C (c^4)*(quad a b q*(C y*U)^2-C ((1-4*b)^11)*sextic a b q^2) =
        C (16*(1-4*b)^11)*(4*(K*U^2-H*N^2)-K^2) := by
      have eq : 4*(K*U^2-H*N^2)-K^2 = 4*K*U^2-(2*N^2-K)^2 := by rw [gap]; ring
      rw [eq,rk,map_mul,map_ofNat,mul_pow (C y),← map_pow]
      have r := congrArg (fun X : Poly => X^2) rs
      rw [mul_pow (C (c^2)),← map_pow,← pow_mul,show (2:ℕ)*2 = 4 by decide] at r
      rw [map_mul C (c^2) (q^2)]
      linear_combination quad a b q*U^2*w + C ((1-4*b)^11)*r
    rw [← natDegree_C_mul (p := quad a b q*(C y*U)^2-C ((1-4*b)^11)*sextic a b q^2)
      (pow_ne_zero 4 cn),id]
    exact (natDegree_C_mul_le _ _).trans vv
  subst b
  refine ⟨C (c*q/2)*(X+C a),?_⟩
  apply mul_left_cancel₀ (by norm_num : (4:Poly) ≠ 0)
  have h : 4*(c*q/2)^2 = c^2*q^2 := by ring
  rw [rk,mul_pow,← map_pow,← mul_assoc (4:Poly),← h, map_mul C 4,map_ofNat]
  unfold quad term
  simp only [map_sub,map_mul,map_pow,map_one,map_zero,map_ofNat]
  ring

/-- Transfer the conclusion back from the centered coordinate over ℚ. -/
theorem forceSquare (nd : N.natDegree = 3) (_ud : U.natDegree = 5)
    (hd : H.natDegree = 6) (kd : K.natDegree = 2) (gap : K = N^2-H)
    (vd : V.natDegree = 4) (eq : V = K*U^2-H*N^2)
    (fac : H = Q*S^2) (sf : Squarefree Q) (dq : Q.natDegree = 2) : ∃ A : Poly, K = A^2 := by
  have hn := ne_zero_of_natDegree_gt (by omega : 0 < H.natDegree)
  have nn := ne_zero_of_natDegree_gt (by omega : 0 < N.natDegree)
  have sn : S ≠ 0 := by intro h; simp [hn,h] at fac
  have ds : S.natDegree = 2 := by
    rw [fac,natDegree_mul sf.ne_zero (pow_ne_zero _ sn),natDegree_pow] at hd; omega
  have lv : V.natDegree < (H*N^2).natDegree := by
    rw [natDegree_mul hn (pow_ne_zero _ nn),natDegree_pow]; omega
  obtain ⟨lc,lu⟩ := leading (by omega : K.natDegree < N.natDegree) lv gap eq
  have h : Q.leadingCoeff*S.leadingCoeff^2 = N.leadingCoeff^2 := by
    rw [fac,leadingCoeff_mul,leadingCoeff_pow] at lc; exact lc
  obtain ⟨t,q,nq,hq⟩ := center dq sf
  obtain ⟨a,b,hs⟩ := centeredSquare ds nq t
  let W := X+C t
  have w : W.natDegree = 1 := natDegree_X_add_C _
  have p : H.comp W = C (N.leadingCoeff^2)*(X^2+C q)*shape a b q^2 := by
    unfold W
    rw [fac,mul_comp,pow_comp,hq,hs,← h,map_mul,map_pow]; ring
  have n : (N.comp W).natDegree = 3 := by rw [natDegree_comp,nd,w]
  have k : (K.comp W).natDegree = 2 := by rw [natDegree_comp,kd,w]
  have g : K.comp W = (N.comp W)^2-H.comp W := by rw [gap,sub_comp,pow_comp]
  have cw : W.leadingCoeff = 1 := leadingCoeff_X_add_C _
  have u : (K.comp W).leadingCoeff*(U.comp W).leadingCoeff^2 = N.leadingCoeff^4 := by
    rw [leadingCoeff_comp (by omega),leadingCoeff_comp (by omega),cw,one_pow,one_pow,
      mul_one,mul_one,lu]
  have d : (K.comp W*(U.comp W)^2-H.comp W*(N.comp W)^2).natDegree ≤ 4 := by
    have r := congrArg (fun Z : Poly => Z.comp W) eq
    simp only [sub_comp,mul_comp,pow_comp] at r
    rw [← r,natDegree_comp,vd,w]
  obtain ⟨A,ea⟩ := centeredGap (leadingCoeff_ne_zero.mpr nn) nq p n k g u d
  refine ⟨A.comp (X-C t),?_⟩
  have r := congrArg (fun Z : Poly => Z.comp (X-C t)) ea
  unfold W at r
  simpa only [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,pow_comp] using r

/-- No reciprocal-square telescope with the formerly open (3,5,3,6) data. -/
theorem noThreeFive (e : Telescope [N,U] R P G 1) (p : P ≠ 0)
    (co : IsCoprime R P) (n : N.natDegree = 3) (u : U.natDegree = 5)
    (g : G.natDegree = 3) (f : P.natDegree = 6) : False := by
  obtain ⟨_,ub,H,K,V,hn,kn,vn,h,k,v,gap,eq,pull,eh,_⟩ := lowerFace e p co
    (by omega) (by omega) (by rw [g,n,u]; decide) (by omega)
  have nn := ne_zero_of_natDegree_gt (by omega : 0 < N.natDegree)
  have un := ne_zero_of_natDegree_gt (by omega : 0 < U.natDegree)
  obtain ⟨Q,S,sf,fac⟩ := splitOdd hn
  have q := oddBudget eh hn ⟨1,0,by ring⟩ nn un g sf fac
  have sn : S ≠ 0 := by intro he; simp [he,hn] at fac
  have d := congrArg natDegree fac
  rw [natDegree_mul sf.ne_zero (pow_ne_zero _ sn),natDegree_pow] at d
  have small : K.natDegree < N.natDegree := by omega
  have nz : Q.natDegree ≠ 0 := fun z => noScalarSquare (by omega) kn small gap fac z
  obtain ⟨A,ha⟩ := forceSquare n u (by omega) (by omega) gap (by omega) eq fac sf (by omega)
  exact noSquareGap g (by omega) un hn kn vn h k v small ub gap eq pull ha

end
end SqThreeFive
#print axioms SqThreeFive.expandTwo
#print axioms SqThreeFive.center
#print axioms SqThreeFive.centeredSquare
#print axioms SqThreeFive.shapeId
#print axioms SqThreeFive.quadData
#print axioms SqThreeFive.recover
#print axioms SqThreeFive.scalar
#print axioms SqThreeFive.centeredGap
#print axioms SqThreeFive.forceSquare
#print axioms SqThreeFive.noThreeFive
