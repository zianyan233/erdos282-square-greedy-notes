import Local
import Odd

/-! Ruling out the exceptional flip by descent over ℚ(√-3). -/
namespace SqExceptional
open Polynomial SqBlock SqDynamics SqBackward
noncomputable section
variable {G N U R P S : Poly} {v b d : ℚ}

def FlipAt (G : Poly) (v b : ℚ) : Prop :=
  b ≠ 0 ∧ G = C v-(X-C v)+C b*(X-C v)^2-C b^2*(X-C v)^3

/-- The inflection point is rational. Its displacement determines the center. -/
theorem rational (dg : G.natDegree = 3) {x k : ℝ}
    (ex : Exceptional (G.map (algebraMap ℚ ℝ)) x k) :
    ∃ v b : ℚ, x = (v:ℝ) ∧ k = (b:ℝ) ∧ FlipAt G v b := by
  let i := algebraMap ℚ ℝ
  obtain ⟨kn,e⟩ := ex
  have h : G.map i = C x-(X-C x)+C k*(X-C x)^2-C k^2*(X-C x)^3 := by
    apply Polynomial.funext
    intro t
    simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C]
    simpa [i] using e (t-x)
  have deg : (derivative (derivative G)).natDegree = 1 := by
    rw [natDegree_derivative,natDegree_derivative,dg]
  obtain ⟨a,t,an,hg⟩ := SqFixed.lin deg
  let u := x+1/(3*k)
  have zero : (derivative (derivative (G.map i))).eval u = 0 := by
    rw [h]
    simp [derivative_mul,derivative_pow,u]
    field_simp
    ring
  rw [derivative_map,derivative_map,hg,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_mul,eval_C,eval_sub,eval_X,eval_C] at zero
  have na : i a ≠ 0 := by rw [← map_zero i]; exact i.injective.ne an
  have ut : u = (t:ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left na)
  have et : (G.map i).eval u = ((G.eval t:ℚ):ℝ) := by
    rw [ut,eval_map]
    exact eval₂_at_apply i t
  let v := t + (9/16:ℚ)*(G.eval t-t)
  have xv : x = (v:ℝ) := by
    unfold v
    push_cast
    rw [← et,← ut]
    unfold u
    change x = x+1/(3*k)+9/16*((G.map (algebraMap ℚ ℝ)).eval (x+1/(3*k))-(x+1/(3*k)))
    rw [e]
    field_simp
    ring
  let b := 1/(3*(t-v))
  have kb : k = (b:ℝ) := by
    unfold b
    push_cast
    rw [← ut,← xv]
    unfold u
    field_simp
    ring
  refine ⟨v,b,xv,kb,fun hn => kn (by rw [kb,hn,Rat.cast_zero]),?_⟩
  apply Polynomial.map_injective i i.injective
  rw [h,xv,kb]
  simp only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_X]
  rfl

abbrev Eis := QuadraticAlgebra ℚ (-3) 0

local instance : Fact (∀ r : ℚ, r ^ 2 ≠ -3 + 0 * r) := ⟨fun r => by nlinarith⟩

theorem seed (fl : FlipAt G v b) :
    ∃ z : Eis, z ≠ algebraMap ℚ Eis v ∧ aeval z G = algebraMap ℚ Eis v := by
  let j : Eis := ⟨0,1⟩
  have jj : j^2 = -3 := by
    rw [pow_two]
    apply QuadraticAlgebra.ext <;> norm_num [j] <;> rfl
  let i := algebraMap ℚ Eis
  have bn : i b ≠ 0 := by rw [← map_zero i]; exact i.injective.ne fl.1
  let t := (1+j)/(2*i b)
  have e : 1-i b*t+(i b*t)^2 = 0 := by
    have h : i b*t = (1+j)/2 := by unfold t; field_simp
    rw [h]
    linear_combination jj/4
  refine ⟨i v+t,fun h => ?_,?_⟩
  · have z : t = 0 := add_left_cancel (show i v+t = i v+0 by rw [add_zero]; exact h)
    simp [z] at e
  rw [fl.2]
  simp only [map_sub,map_add,map_mul,map_pow,aeval_X,aeval_C]
  change i v-(i v+t-i v)+i b*(i v+t-i v)^2-i b^2*(i v+t-i v)^3 = i v
  linear_combination -t*e

theorem nonsquare {u r n m : ℚ} (bn : b ≠ 0) (un : u ≠ 0) (dn : d ≠ 0)
    (pos : 0 < n^2+m^2)
    (h : 8*b^4*r*(n*m)^2 = d*u^2*(n^2+m^2)) :
    ∀ z : Eis, z^2 ≠ algebraMap ℚ Eis (-d*r) := by
  have nm : n*m ≠ 0 := by
    intro s
    rw [s] at h
    exact mul_ne_zero (mul_ne_zero dn (pow_ne_zero 2 un)) pos.ne' (by simpa using h.symm)
  have dr : 0 < d*r := by
    have p : 8*b^4*(n*m)^2*(d*r) = d^2*u^2*(n^2+m^2) := by linear_combination d*h
    exact pos_of_mul_pos_right (a := 8*b^4*(n*m)^2) (by rw [p]; positivity) (by positivity)
  intro z e
  rw [pow_two] at e
  have a := congrArg QuadraticAlgebra.re e
  have c := congrArg QuadraticAlgebra.im e
  change z.re*z.re + -3*z.im*z.im = -d*r at a
  change z.re*z.im+z.im*z.re + 0*z.im*z.im = 0 at c
  have im : z.im ≠ 0 := by intro he; rw [he] at a; nlinarith
  have re : z.re = 0 := (mul_eq_zero.mp (show z.re*z.im = 0 by linarith)).resolve_right im
  rw [re] at a
  have t : 3*z.im^2 = d*r := by linarith
  let w := b^2*(n*m)*z.im
  have wn : w ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ bn) nm) im
  apply SqResidue.twoSquares (m := 2) (Or.inl rfl) (a := d*u*n/w) (b := d*u*m/w)
  rw [div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero _ wn)]
  unfold w
  linear_combination -d*h - 8*b^4*(n*m)^2*t


theorem backwardStep {d w : ℚ} (wn : w ≠ 0)
    (ep : C w^2*(C d*S^2).comp G = C d*S^2*(N*U)^2)
    (er : C w^2*R.comp G = R*(N*U)^2-C d*S^2*(N^2+U^2))
    (K : Type) [Field K] [Algebra ℚ K] (z : K) (_ : ∀ a : ℚ, z ≠ algebraMap ℚ K a)
    (pz : aeval (aeval z G) (C d*S^2) = 0)
    (tz : ∀ t : K, t^2 ≠ aeval (aeval z G) (-C d*R)) :
    aeval z (C d*S^2) = 0 ∧ ∀ t : K, t^2 ≠ aeval z (-C d*R) := by
  have nz : algebraMap ℚ K w ≠ 0 := by
    rw [← map_zero (algebraMap ℚ K)]
    exact (algebraMap ℚ K).injective.ne wn
  have p := congrArg (aeval z) ep
  rw [map_mul,aeval_comp,pz,mul_zero] at p
  have t := congrArg (aeval z) er
  simp only [map_mul,map_pow,map_add,map_sub,map_neg,aeval_C,aeval_comp] at p t tz ⊢
  exact SqOdd.fieldStep (h := 1) nz p.symm t (by simpa only [one_pow,mul_one] using tz)

theorem impossible (g : G.natDegree = 3) (fl : FlipAt G v b) (p : C d*S^2 ≠ 0)
    (ord : S.rootMultiplicity v = 2)
    (nw : (N*U).eval v ≠ 0)
    (ep : C ((N*U).eval v)^2*(C d*S^2).comp G = C d*S^2*(N*U)^2)
    (er : C ((N*U).eval v)^2*R.comp G = R*(N*U)^2-C d*S^2*(N^2+U^2))
    (h : ∀ Y : Poly, S = (X-C v)^2*Y →
        8*b^4*R.eval v*(N*U).eval v^2 = d*Y.eval v^2*(N.eval v^2+U.eval v^2)) : False := by
  have sn : S ≠ 0 := fun e => p (by simp [e])
  have dn : d ≠ 0 := fun e => p (by simp [e])
  obtain ⟨Y,hy,nd⟩ := S.exists_eq_pow_rootMultiplicity_mul_and_not_dvd sn v
  rw [ord] at hy
  have un : Y.eval v ≠ 0 := fun e => nd (dvd_iff_isRoot.mpr e)
  have py : (C d*S^2).eval v = 0 := by simp [hy]
  have fix : G.eval v = v := by simp [fl.2]
  have uniq (t : ℚ) (ht : G.eval t = v) : t = v := by
    rw [fl.2,eval_sub,eval_add,eval_sub,eval_mul,eval_mul,eval_pow,eval_pow,eval_pow,
      eval_sub,eval_X,eval_C,eval_C] at ht
    have pos : 0 < 1-b*(t-v)+(b*(t-v))^2 := by nlinarith [sq_nonneg (2*b*(t-v)-1)]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (t-v)*(1-b*(t-v)+(b*(t-v))^2) = 0 by
      linear_combination -ht)).resolve_right pos.ne')
  refine obstruction (T := -C d*R) g p fix (seed fl) uniq py ?_ (backwardStep nw ep er)
  rw [eval_mul,eval_neg,eval_C]
  have ev := h Y hy
  rw [eval_mul] at ev nw
  exact nonsquare fl.1 un dn
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero_iff.mp nw).1) (sq_nonneg _)) ev

/-- Every maximal cubic two-output telescope has degree 2 modulo 4. -/
theorem maximalMod (e : Telescope [N,U] R P G 1) (p : P ≠ 0)
    (co : IsCoprime R P) (n : N ≠ 0) (u : U ≠ 0) (dg : G.natDegree = 3)
    (f : P.natDegree = N.natDegree + U.natDegree) : P.natDegree % 4 = 2 := by
  obtain ⟨a,_,ep,er⟩ := maximal e p co n u dg f
  obtain ⟨d,S,fac⟩ := maximalSquare e p co n u dg f
  have sn : S ≠ 0 := fun z => p (by simp [fac,z])
  have dn : d ≠ 0 := fun z => p (by simp [fac,z])
  have deg : P.natDegree = 2*S.natDegree := by rw [fac,natDegree_C_mul dn,natDegree_pow]
  rcases Nat.even_or_odd S.natDegree with ev|⟨i,hi⟩
  case inr => omega
  exfalso
  let i := algebraMap ℚ ℝ
  have l := congrArg (Polynomial.map i) ep
  have t := congrArg (Polynomial.map i) er
  have z := congrArg (Polynomial.map i) fac
  simp only [Polynomial.map_comp,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_add,
    Polynomial.map_pow,Polynomial.map_C] at l t z
  have cr : IsCoprime (R.map i) (P.map i) := co.map (mapRingHom i)
  obtain ⟨x,k,ex,ord,_,nw,ax,lead⟩ := SqLocal.necessary (Polynomial.map_ne_zero p) cr
    (by rw [natDegree_map,dg]) l t z (by rw [natDegree_map]; exact ev)
  obtain ⟨v,b,xv,kb,fl⟩ := rational dg ex
  subst x k
  have evr (W : Poly) : (W.map i).eval (v:ℝ) = i (W.eval v) := by
    rw [eval_map]; exact eval₂_at_apply i v
  have ord' : S.rootMultiplicity v = 2 := (eq_rootMultiplicity_map i.injective _).trans ord
  rw [← Polynomial.map_mul,evr] at nw ax
  have nn : (N*U).eval v ≠ 0 := fun h => nw (by rw [h,map_zero])
  have ca : C ((N*U).eval v)^2 * C a = (1 : Poly) := by
    rw [← map_pow,← map_mul,show (N*U).eval v^2*a = 1 by
      apply i.injective
      rw [map_mul,map_pow,map_one,mul_comm,ax],C_1]
  subst P
  apply impossible dg fl p ord' nn
  · rw [ep,← mul_assoc,← mul_assoc,ca,one_mul]
  · rw [er,← mul_assoc,ca,one_mul]
  intro Y hy
  have yr : S.map i = (X-C (v:ℝ))^2*Y.map i := by
    rw [hy,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    rfl
  have val := lead (Y.map i) yr
  rw [← Polynomial.map_mul,evr,evr,evr,evr,evr] at val
  apply i.injective
  simp only [map_mul,map_add,map_pow,map_ofNat]
  exact val

end
end SqExceptional
#print axioms SqExceptional.rational
#print axioms SqExceptional.seed
#print axioms SqExceptional.nonsquare
#print axioms SqExceptional.backwardStep
#print axioms SqExceptional.impossible
#print axioms SqExceptional.maximalMod
