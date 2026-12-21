import Adjacent
import Orbit

/-! A real cubic with neutral fixed points and no repelling two-cycle is injective. -/
namespace SqRealCubic
open Polynomial Filter
noncomputable section

variable {G P : ℝ[X]} {x : ℝ}

theorem oddRoot (od : Odd P.natDegree) : ∃ x : ℝ, P.eval x = 0 := by
  have pos : 0 < P.natDegree := by obtain ⟨k,h⟩ := od; omega
  let Q := P.comp (-X)
  have q : Q.leadingCoeff = -P.leadingCoeff := by
    unfold Q
    rw [leadingCoeff_comp (by simp),leadingCoeff_neg,leadingCoeff_X,od.neg_one_pow,mul_neg_one]
  have dp := natDegree_pos_iff_degree_pos.mp pos
  have dq : 0 < Q.degree := by
    apply natDegree_pos_iff_degree_pos.mp
    unfold Q; simpa [natDegree_comp] using pos
  have link (t : ℝ) : Q.eval t = P.eval (-t) := by simp [Q]
  rcases le_total 0 P.leadingCoeff with l|l
  · obtain ⟨a,ha⟩ := ((P.tendsto_atTop_of_leadingCoeff_nonneg dp l).eventually
      (eventually_ge_atTop 0)).exists
    obtain ⟨b,hb⟩ := ((Q.tendsto_atBot_of_leadingCoeff_nonpos dq (by rw [q]; linarith)).eventually
      (eventually_le_atBot 0)).exists
    exact intermediate_value_univ (-b) a P.continuous ⟨(link b) ▸ hb,ha⟩
  · obtain ⟨a,ha⟩ := ((P.tendsto_atBot_of_leadingCoeff_nonpos dp l).eventually
      (eventually_le_atBot 0)).exists
    obtain ⟨b,hb⟩ := ((Q.tendsto_atTop_of_leadingCoeff_nonneg dq (by rw [q]; linarith)).eventually
      (eventually_ge_atTop 0)).exists
    exact intermediate_value_univ a (-b) P.continuous ⟨ha,(link b) ▸ hb⟩

/-- Center the cubic at a real fixed point. -/
theorem center (dg : G.natDegree = 3) (fix : G.eval x = x) :
    ∃ b c : ℝ, c ≠ 0 ∧
      (∀ t : ℝ, G.eval (x+t) = x+(derivative G).eval x*t+b*t^2+c*t^3) ∧
      ∀ t : ℝ, (derivative G).eval (x+t) = (derivative G).eval x+2*b*t+3*c*t^2 := by
  let T := G.comp (X+C x)
  have d : T.natDegree = 3 := by unfold T; rw [natDegree_comp,natDegree_X_add_C,dg]
  let a := T.coeff 1
  let b := T.coeff 2
  let c := T.coeff 3
  have c0 : c ≠ 0 := by
    unfold c; rw [← d,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < T.natDegree))
  have e : T = C (T.coeff 0)+C a*X+C b*X^2+C c*X^3 := by
    conv_lhs => rw [T.as_sum_range_C_mul_X_pow,d]
    simp [Finset.sum_range_succ,a,b,c]
  have s (t : ℝ) : G.eval (x+t) = T.coeff 0 + a*t+b*t^2+c*t^3 := by
    have h := congrArg (eval t) e
    simp only [eval_add,eval_mul,eval_pow,eval_C,eval_X] at h
    rw [← h]
    unfold T; rw [eval_comp,eval_add,eval_X,eval_C,add_comm]
  have v (t : ℝ) : (derivative G).eval (x+t) = a+2*b*t+3*c*t^2 := by
    have h := congrArg (fun V : ℝ[X] => (derivative V).eval t) e
    change (derivative (G.comp (X+C x))).eval t = _ at h
    simp [derivative_comp,derivative_mul,derivative_pow] at h
    rw [add_comm x t]
    linear_combination h
  have s0 : T.coeff 0 = x := by simpa [fix] using (s 0).symm
  have a0 : (derivative G).eval x = a := by simpa using v 0
  exact ⟨b,c,c0,by simpa only [s0,← a0] using s,by simpa only [← a0] using v⟩

def Neutral (G : ℝ[X]) : Prop :=
  (∀ x : ℝ, G.eval x = x → (derivative G).eval x = 1 ∨ (derivative G).eval x = -1) ∧
  ∀ x y : ℝ, G.eval x = y → G.eval y = x →
    (derivative G).eval y * (derivative G).eval x ≤ 1

theorem quadratic {a b c : ℝ} (an : a ≠ 0) (pos : 0 ≤ b^2-4*a*c) :
    ∃ x : ℝ, a*x^2+b*x+c = 0 := by
  let s := Real.sqrt (b^2-4*a*c)
  have h : s^2 = b^2-4*a*c := Real.sq_sqrt pos
  refine ⟨(s-b)/(2*a),?_⟩
  field_simp
  linear_combination h

theorem flipNormal {b c : ℝ} (neg : c < 0) :
    ∃ k r : ℝ, k ≠ 0 ∧ 0 ≤ r ∧ c = -k^2 ∧ b = r*k := by
  have sq := Real.sq_sqrt (show 0 ≤ -c by linarith)
  have sp : 0 < Real.sqrt (-c) := Real.sqrt_pos.mpr (by linarith)
  rcases le_total 0 b with l|l
  · exact ⟨_,b/Real.sqrt (-c),sp.ne',by positivity,by linarith,(div_mul_cancel₀ _ sp.ne').symm⟩
  · exact ⟨_,b / (-Real.sqrt (-c)),neg_ne_zero.mpr sp.ne',
      div_nonneg_of_nonpos (by linarith) (by linarith),by rw [neg_sq]; linarith,
      (div_mul_cancel₀ _ (neg_ne_zero.mpr sp.ne')).symm⟩

def Flip (G : ℝ[X]) (x : ℝ) : Prop :=
  ∃ k r : ℝ, k ≠ 0 ∧ 0 ≤ r ∧ r ≤ 1 ∧
    ∀ t : ℝ, G.eval (x+t) = x + -1*t+r*k*t^2+ -k^2*t^3

theorem flipData (dg : G.natDegree = 3) (neu : Neutral G)
    (fix : G.eval x = x) (dx : (derivative G).eval x = -1) : Flip G x := by
  obtain ⟨b,c,cn,s,v⟩ := center dg fix
  simp only [dx] at s v
  have neg : c < 0 := by
    by_contra! bad
    obtain ⟨t,ht⟩ := quadratic (b := b) (c := -2) cn (by nlinarith)
    have f : G.eval (x+t) = x+t := by rw [s]; linear_combination t*ht
    have high : 1 < (derivative G).eval (x+t) := by
      rw [v]; linarith [mul_nonneg bad (sq_nonneg t)]
    rcases neu.1 _ f with l|l <;> linarith
  obtain ⟨k,r,kn,rp,ec,eb⟩ := flipNormal (b := b) neg
  subst b c
  have le : r ≤ 1 := by
    by_contra! hi
    obtain ⟨t,ht⟩ := quadratic (by norm_num : (1:ℝ) ≠ 0) (b := -(r-1)) (c := -(r-1))
      (by nlinarith)
    let u := r-1-t
    have w (z : ℝ) : k*(G.eval (x+z/k)-x) = -z+r*z^2-z^3 := by
      rw [s]; field_simp; ring
    have d (z : ℝ) : (derivative G).eval (x+z/k) = -1+2*r*z-3*z^2 := by
      rw [v]; field_simp; ring
    have w1 : G.eval (x+t/k) = x+u/k := by
      have h : k*(G.eval (x+t/k)-x) = u := by
        rw [w]; unfold u; linear_combination (1-t)*ht
      have e := (eq_div_iff kn).mpr ((mul_comm _ _).trans h)
      linarith
    have w2 : G.eval (x+u/k) = x+t/k := by
      have h : k*(G.eval (x+u/k)-x) = t := by
        rw [w]; unfold u; linear_combination (-r+t+2)*ht
      have e := (eq_div_iff kn).mpr ((mul_comm _ _).trans h)
      linarith
    have bd := neu.2 _ _ w1 w2
    rw [d,d] at bd
    have mult : (-1+2*r*u-3*u^2)*(-1+2*r*t-3*t^2) = 1+2*(r-1)^2*(r+3) := by
      unfold u
      linear_combination (2*r^2+3*r+9*t^2+t*(9-9*r)-3)*ht
    have hr : 0 < r-1 := by linarith
    linarith [show 0 < 2*(r-1)^2*(r+3) by positivity]
  exact ⟨k,r,kn,rp,le,s⟩

theorem flipInjective (fl : Flip G x) : Function.Injective G.eval := by
  obtain ⟨k,r,_,rp,le,s⟩ := fl
  intro y z eq
  let t := y-x
  let u := z-x
  have a : G.eval (x+t) = G.eval (x+u) := by simpa [t,u] using eq
  rw [s,s] at a
  have fac : (t-u)*(1-r*k*(t+u)+k^2*(t^2+t*u+u^2)) = 0 := by linear_combination -a
  have hp : 0 < 1-r*k*(t+u)+k^2*(t^2+t*u+u^2) := by
    nlinarith [sq_nonneg (3*k*(t+u)-2*r),sq_nonneg (k*(t-u)),mul_nonneg rp (sub_nonneg.mpr le)]
  have e := (mul_eq_zero.mp fac).resolve_right hp.ne'
  unfold t u at e
  linarith

theorem normal (dg : G.natDegree = 3) (neu : Neutral G) :
    ∃ x : ℝ, G.eval x = x ∧
      ((∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, G.eval (x+t) = x+1*t+0*t^2+c*t^3) ∨ Flip G x) := by
  have d : (G-X).natDegree = 3 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X]; omega),dg]
  obtain ⟨x,hx⟩ := oddRoot (P := G-X) (by rw [d]; decide)
  rw [eval_sub,eval_X,sub_eq_zero] at hx
  rcases neu.1 x hx with dx|dx
  · obtain ⟨b,c,cn,s,v⟩ := center dg hx
    simp only [dx] at s v
    by_cases bn : b = 0
    · subst b
      have cp : 0 < c := by
        by_contra! bad
        obtain ⟨t,ht⟩ := quadratic cn (b := 0) (c := 2) (by nlinarith)
        have f1 : G.eval (x+t) = x+ -t := by rw [s]; linear_combination t*ht
        have f2 : G.eval (x+ -t) = x+t := by rw [s]; linear_combination -t*ht
        have b1 := neu.2 _ _ f1 f2
        rw [v,v,neg_sq] at b1
        nlinarith [show c*t^2 = -2 by linarith]
      exact ⟨x,hx,Or.inl ⟨c,cp,s⟩⟩
    let t := -b/c
    have tn : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr bn) cn
    have h : c*t = -b := mul_div_cancel₀ _ cn
    have f : G.eval (x+t) = x+t := by rw [s]; linear_combination t^2*h
    rcases neu.1 _ f with h1|h1
    · rw [v] at h1
      exact (mul_ne_zero bn tn (by linear_combination 3*t*h - h1)).elim
    exact ⟨x+t,f,Or.inr (flipData dg neu f h1)⟩
  exact ⟨x,hx,Or.inr (flipData dg neu hx dx)⟩

theorem injective (dg : G.natDegree = 3) (neu : Neutral G) : Function.Injective G.eval := by
  obtain ⟨x,_,⟨c,cp,s⟩|fl⟩ := normal dg neu
  · intro y z e
    have eq : G.eval (x+(y-x)) = G.eval (x+(z-x)) := by simpa using e
    rw [s,s] at eq
    have fac : (y-z)*(1+c*((y-x)^2+(y-x)*(z-x)+(z-x)^2)) = 0 := by linear_combination eq
    have lo : 0 ≤ (y-x)^2+(y-x)*(z-x)+(z-x)^2 := by
      nlinarith [sq_nonneg (y+z-2*x),sq_nonneg (y-z)]
    exact sub_eq_zero.mp ((mul_eq_zero.mp fac).resolve_right (by positivity))
  exact flipInjective fl

end
end SqRealCubic
#print axioms SqRealCubic.oddRoot
#print axioms SqRealCubic.center
#print axioms SqRealCubic.quadratic
#print axioms SqRealCubic.flipNormal
#print axioms SqRealCubic.flipData
#print axioms SqRealCubic.flipInjective
#print axioms SqRealCubic.normal
#print axioms SqRealCubic.injective
