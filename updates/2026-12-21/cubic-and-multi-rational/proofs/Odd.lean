import Residue
import Positive

/-!
# Odd denominator at most two below the maximum
The odd pole forces multiplier one. The second fixed point forces
multiplier five and a square-class obstruction over the Gaussian field.
-/
namespace SqOdd
open Polynomial SqBlock SqCubic SqFixed SqBackward
noncomputable section
variable {N U G P Q R S V L W : Poly} {x y a v : ℚ}

theorem parity (q : Q.natDegree = 1) (qx : Q.eval x = 0) (p : Q*S^2 ≠ 0) :
    Odd ((Q*S^2).rootMultiplicity x) := by
  have ns : S ≠ 0 := by intro h; simp [h] at p
  have hq : Q.rootMultiplicity x = 1 := by
    obtain ⟨b,c,bn,h⟩ := lin q
    rw [h] at qx ⊢
    simp [bn] at qx
    have z : x = c := sub_eq_zero.mp qx
    rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr bn) (X_sub_C_ne_zero c)),
      rootMultiplicity_eq_zero (by simp [IsRoot,bn]), rootMultiplicity_X_sub_C, if_pos z]
  rw [rootMultiplicity_mul p,hq,pow_two,rootMultiplicity_mul (mul_ne_zero ns ns)]
  exact ⟨S.rootMultiplicity x, by omega⟩

local instance : Fact (∀ r : ℚ, r ^ 2 ≠ -1 + 0 * r) := ⟨fun r => by nlinarith⟩

/-- A second fixed point with derivative five and a Gaussian preimage. -/
theorem normalForm (e : Telescope [N,U] R (Q*S^2) G 1)
    (n : N ≠ 0) (u : U ≠ 0) (vn : V ≠ 0) (p : Q*S^2 ≠ 0) (co : IsCoprime R (Q*S^2))
    (ep : V * (Q*S^2).comp G = Q*S^2*(N*U)^2)
    (er : V * R.comp G = R*(N*U)^2-Q*S^2*(N^2+U^2))
    (dq : Q.natDegree = 1) (an : a ≠ 0) (pull : Q.comp G = C a*Q*L^2)
    (dl : L.natDegree = 1) (vw : C a*V = W^2) (dw : W.natDegree ≤ 2) :
    ∃ y : ℚ, ∃ Y : Poly, Y ≠ 0 ∧ Y.natDegree ≤ 2 ∧ V = Y^2 ∧ Y.eval y = 0 ∧
      G.eval y = y ∧ (∀ t : ℚ, G.eval t = y → t = y) ∧
      (derivative G).eval y = 5 ∧ Q.eval y ≠ 0 ∧
      (∃ H : Poly, Q.comp G = Q*H^2) ∧
      ∃ z : Gauss, z ≠ algebraMap ℚ Gauss y ∧ aeval z G = algebraMap ℚ Gauss y := by
  obtain ⟨l,x,ln,hq⟩ := lin dq
  obtain ⟨b,c,bn,hl⟩ := lin dl
  have wn : W ≠ 0 := fun h => mul_ne_zero (C_ne_zero.mpr an) vn (by simp [vw,h])
  have form : G-C x = C a*(X-C x)*L^2 := by
    rw [hq,mul_comp,C_comp,sub_comp,X_comp,C_comp] at pull
    apply mul_left_cancel₀ (C_ne_zero.mpr ln)
    linear_combination pull
  have gx : G.eval x = x := by
    have h := congrArg (eval x) form
    simpa using sub_eq_zero.mp (by simpa using h : G.eval x - x = 0)
  have od := parity (x := x) dq (by simp [hq]) p
  have dx : (derivative G).eval x = 1 := by
    apply od.pow_injective
    change (derivative G).eval x ^ (Q*S^2).rootMultiplicity x = (1:ℚ)^(Q*S^2).rootMultiplicity x
    rw [one_pow]
    by_contra h
    obtain ⟨w,j,_,_,_,_,_,order,_⟩ := SqContact.contact p co n u ep er gx
      (SqContact.fixedPole e n u gx) an wn vw h
    obtain ⟨k,hk⟩ := od
    omega
  have ax : a*(b*(x-c))^2 = 1 := by
    have h := congrArg (fun T : Poly => (derivative T).eval x) form
    simpa [derivative_mul,hl,dx] using h.symm
  let r := x-c
  have rn : r ≠ 0 := by
    intro e
    change a*(b*r)^2 = 1 at ax
    simp [e] at ax
  have mon : (G-C x) * C r^2 = (X-C x)*(X-C c)^2 := by
    have s : C a * (C b*C r)^2 = 1 := by rw [← map_mul,← map_pow,← map_mul,ax,C_1]
    rw [form,hl]
    linear_combination (X-C x)*(X-C c)^2*s
  let y := c-r
  have rx : x = c+r := by unfold r; ring
  have gy : G.eval y = y := by
    have h := congrArg (eval y) mon
    simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_C] at h
    apply mul_right_cancel₀ (pow_ne_zero 2 rn)
    unfold y at h ⊢
    linear_combination h
  have dy : (derivative G).eval y = 5 := by
    have h := congrArg (fun T : Poly => (derivative T).eval y) mon
    simp [derivative_mul,derivative_pow] at h
    apply mul_right_cancel₀ (pow_ne_zero 2 rn)
    unfold y at h
    linear_combination h + 2*r*rx
  have vy : V.eval y = 0 := by
    by_contra nz
    rcases (neutralAt (W := 1) p co (ep.trans (by rw [one_mul]))
      (er.trans (one_mul _).symm) gy nz).2 with h|h <;> linarith
  have uniq (t : ℚ) (ht : G.eval t = y) : t = y := by
    have h := congrArg (eval t) mon
    simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_C,ht] at h
    have pos : 0 < (t-x)^2+r^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero rn)
    apply sub_eq_zero.mp
    refine (mul_eq_zero.mp (show (t-y)*((t-x)^2+r^2)=0 from ?_)).resolve_right pos.ne'
    unfold y at h ⊢
    rw [rx] at h ⊢
    linear_combination -h
  have qy : Q.eval y ≠ 0 := by
    have ne : y-x ≠ 0 := by unfold y; intro h; apply rn; linarith
    simp [hq,ln,ne]
  let Y := C (b*r)*W
  have hv : V = Y^2 := by
    unfold Y
    rw [mul_pow,← vw,← mul_assoc,← map_pow,← map_mul,mul_comm ((b*r)^2),ax,C_1,one_mul]
  have yn : Y ≠ 0 := fun h => vn (by simp [hv,h])
  have yd : Y.natDegree ≤ 2 := by unfold Y; rw [natDegree_C_mul (mul_ne_zero bn rn)]; exact dw
  rw [hv,eval_pow] at vy
  refine ⟨y,Y,yn,yd,hv,(pow_eq_zero_iff (by decide : 2 ≠ 0)).mp vy,gy,uniq,dy,qy,?_,?_⟩
  · have sc : a = ((b*r)⁻¹)^2 := by
      rw [inv_pow,← one_div,eq_div_iff (pow_ne_zero 2 (mul_ne_zero bn rn))]; exact ax
    exact ⟨C ((b*r)⁻¹)*L,by rw [pull,mul_pow,← map_pow,← sc]; ring⟩
  let i : Gauss := ⟨0,1⟩
  have ii : i^2 = -1 := by
    rw [pow_two]
    apply QuadraticAlgebra.ext <;> norm_num [i] <;> rfl
  let f := algebraMap ℚ Gauss
  have fr := f.injective.ne rn
  rw [map_zero] at fr
  refine ⟨f x + f r*i,?_,?_⟩
  · change _ ≠ f (c-r)
    rw [map_sub f c r]
    intro e
    rw [rx,map_add] at e
    have j : i = -2 := by apply mul_left_cancel₀ fr; linear_combination e
    rw [j] at ii
    have h : f ((-2)^2) = f (-1) := by rw [map_pow,map_neg,map_ofNat,map_neg,map_one]; exact ii
    exact (by norm_num : (-2:ℚ)^2 ≠ -1) (f.injective h)
  · let z := f x + f r*i
    have h := congrArg (aeval z) mon
    simp only [map_mul,map_pow,map_sub,aeval_X,aeval_C] at h
    change (aeval z G - f x)*f r^2 = (z-f x)*(z-f c)^2 at h
    change aeval z G = f (c-r)
    rw [map_sub f c r]
    apply mul_right_cancel₀ (pow_ne_zero 2 fr)
    unfold z at h ⊢
    rw [rx,map_add] at h ⊢
    linear_combination h + (f r)^3*(i+2)*ii


/-- Tracking -QR avoids local expansions at nonrational poles. -/
theorem fieldStep {K : Type} [Field K] {q s r n u h w t : K}
    (wn : w ≠ 0) (ep : q*s^2*(n*u)^2 = 0)
    (er : w^2*t = r*(n*u)^2-q*s^2*(n^2+u^2))
    (bad : ∀ z : K, z^2 ≠ -(q*h^2)*t) :
    q*s^2 = 0 ∧ ∀ z : K, z^2 ≠ -q*r := by
  have nu : n*u ≠ 0 := by
    intro hn
    apply bad (q*h*s*(n+u)/w)
    rw [div_pow, div_eq_iff (pow_ne_zero _ wn)]
    rw [hn] at er
    linear_combination q*h^2*er + 2*q^2*h^2*s^2*hn
  have p := (mul_eq_zero.mp ep).resolve_right (pow_ne_zero _ nu)
  refine ⟨p,fun z hz => ?_⟩
  apply bad (z*h*(n*u)/w)
  rw [div_pow, div_eq_iff (pow_ne_zero _ wn)]
  rw [p] at er
  linear_combination q*h^2*er + h^2*(n*u)^2*hz

theorem regular {Y : Poly} (yn : Y ≠ 0) (yd : Y.natDegree ≤ 2) (yy : Y.eval y = 0)
    (K : Type) [Field K] [Algebra ℚ K] (z : K) (ne : ∀ t : ℚ, z ≠ algebraMap ℚ K t) :
    aeval z Y ≠ 0 := by
  obtain ⟨M,m⟩ := dvd_iff_isRoot.mpr (show Y.IsRoot y from yy)
  have mn : M ≠ 0 := fun h => yn (by rw [m,h,mul_zero])
  rw [m,natDegree_mul (X_sub_C_ne_zero y) mn,natDegree_X_sub_C] at yd
  have nz {b : ℚ} (bn : b ≠ 0) : aeval z (C b) ≠ 0 := by
    rw [aeval_C,← map_zero (algebraMap ℚ K)]
    exact (algebraMap ℚ K).injective.ne bn
  rw [m,map_mul,map_sub,aeval_X,aeval_C]
  refine mul_ne_zero (sub_ne_zero.mpr (ne _)) ?_
  by_cases zero : M.natDegree = 0
  · have eq := eq_C_of_natDegree_eq_zero zero
    rw [eq]
    exact nz (fun h => mn (by rw [eq,h,C_0]))
  obtain ⟨b,t,bn,mt⟩ := lin (by omega : M.natDegree = 1)
  rw [mt,map_mul,map_sub,aeval_X]
  have et : aeval z (C t) = algebraMap ℚ K t := aeval_C _ _
  rw [et]
  exact mul_ne_zero (nz bn) (sub_ne_zero.mpr (ne _))

theorem propagate {H Y : Poly} (yn : Y ≠ 0) (yd : Y.natDegree ≤ 2) (yy : Y.eval y = 0)
    (hv : V = Y^2)
    (ph : Q.comp G = Q*H^2)
    (ep : V * (Q*S^2).comp G = Q*S^2*(N*U)^2)
    (er : V * R.comp G = R*(N*U)^2-Q*S^2*(N^2+U^2))
    (K : Type) [Field K] [Algebra ℚ K] (z : K) (ne : ∀ t : ℚ, z ≠ algebraMap ℚ K t)
    (pz : aeval (aeval z G) (Q*S^2) = 0)
    (tz : ∀ w : K, w^2 ≠ aeval (aeval z G) (-Q*R)) :
    aeval z (Q*S^2) = 0 ∧ ∀ w : K, w^2 ≠ aeval z (-Q*R) := by
  have wn := regular yn yd yy K z ne
  have p := congrArg (aeval z) ep
  rw [map_mul,aeval_comp,pz,mul_zero] at p
  have r := congrArg (aeval z) er
  have q := congrArg (aeval z) ph
  rw [aeval_comp,map_mul,map_pow] at q
  rw [hv] at r
  simp only [map_mul,map_pow,map_add,map_sub,map_neg,aeval_comp,q] at p r tz ⊢
  exact fieldStep wn p.symm r tz

/-- The odd-degree exclusion extends through the second degree below maximality. -/
theorem noOddTop (e : Telescope [N,U] R P G 1) (p : P ≠ 0)
    (co : IsCoprime R P) (n : N ≠ 0) (u : U ≠ 0) (g : G.natDegree = 3)
    (top : N.natDegree + U.natDegree ≤ P.natDegree + 2) (od : Odd P.natDegree) :
    False := by
  obtain ⟨V,v,d,ep,er⟩ := cancel e p co n u g
  obtain ⟨Q,S,sq,fac⟩ := splitOdd p
  subst P
  obtain ⟨dq,a,L,W,an,pull,dl,vw,dw⟩ := extract sq p co v g ep er od (by omega)
    (fun _ _ dq dj cd h => SqPositive.same e p co n u g rfl dq dj cd h)
  obtain ⟨y,Y,yn,yd,hv,yy,gy,uniq,dy,qy,⟨H,ph⟩,seed⟩ :=
    normalForm e n u v p co ep er dq an pull dl vw dw
  have py := SqContact.fixedPole e n u gy
  subst V
  exact obstruction (T := -Q*R) g p gy seed uniq py
    (SqResidue.base p co n u ep er gy py dy qy yn yd) (propagate yn yd yy rfl ph ep er)

/-- No restrictions on the output degrees beyond nonvanishing. -/
theorem noOddAdjacent (e : Telescope [N,U] R P G 1) (p : P ≠ 0)
    (co : IsCoprime R P) (n : N ≠ 0) (u : U ≠ 0) (g : G.natDegree = 3)
    (adj : P.natDegree + 1 = N.natDegree + U.natDegree) (od : Odd P.natDegree) :
    False := by
  exact noOddTop e p co n u g (by omega) od

/-- The same square conclusion on both top faces, without a parity assumption. -/
theorem topSquare (e : Telescope [N,U] R P G 1) (p : P ≠ 0)
    (co : IsCoprime R P) (n : N ≠ 0) (u : U ≠ 0) (g : G.natDegree = 3)
    (top : N.natDegree + U.natDegree ≤ P.natDegree + 1) :
    ∃ a : ℚ, ∃ S : Poly, P = C a*S^2 := by
  obtain ⟨V,_,d,_⟩ := cancel e p co n u g
  by_cases f : P.natDegree = N.natDegree + U.natDegree
  · exact maximalSquare e p co n u g f
  have adj : P.natDegree + 1 = N.natDegree + U.natDegree := by omega
  rcases Nat.even_or_odd P.natDegree with ev|od
  · exact SqAdjacent.adjacentSquare e p co n u g adj ev
  exact (noOddAdjacent e p co n u g adj od).elim

end
end SqOdd
#print axioms SqOdd.parity
#print axioms SqOdd.normalForm
#print axioms SqOdd.fieldStep
#print axioms SqOdd.regular
#print axioms SqOdd.propagate
#print axioms SqOdd.noOddTop
#print axioms SqOdd.noOddAdjacent
#print axioms SqOdd.topSquare
