import MaximalReal

/-! Displacement of the second iterate and the order at the unique real pole. -/
namespace SqDynamics
open Polynomial SqRealCubic
noncomputable section
variable {G P R L K S T : ℝ[X]} {x : ℝ} {k : ℕ}

def Exceptional (G : ℝ[X]) (x b : ℝ) : Prop :=
  b ≠ 0 ∧ ∀ t : ℝ, G.eval (x+t) = x-t+b*t^2-b^2*t^3

def Displacement (G : ℝ[X]) (x : ℝ) (k : ℕ) (T : ℝ[X]) : Prop :=
  (∀ y : ℝ, 0 < T.eval y) ∧ G.comp G-X = (X-C x)^k*T ∧
  (k = 3 ∨ k = 5 ∧ ∃ b : ℝ, Exceptional G x b ∧ T.eval x = 4*b^4)

theorem equality (f : ∀ t : ℝ, G.eval (G.eval (x+t)) - (x+t) = t^k*T.eval (x+t)) :
    G.comp G-X = (X-C x)^k*T := by
  apply Polynomial.funext
  intro y
  rw [eval_sub,eval_comp,eval_X,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
  simpa using (f (y-x))

theorem displacement (dg : G.natDegree = 3) (neu : Neutral G) :
    ∃ x : ℝ, G.eval x = x ∧ ∃ k T, Displacement G x k T := by
  obtain ⟨x,fix,form⟩ := normal dg neu
  refine ⟨x,fix,?_⟩
  rcases form with ⟨c,cp,s⟩|⟨b,r,bn,rp,le,s⟩
  · let T := C c*(1+(1+C c*(X-C x)^2)^3)
    refine ⟨3,T,?_,equality ?_,Or.inl rfl⟩
    · intro y
      simp only [T,eval_mul,eval_C,eval_add,eval_pow,eval_one]
      positivity
    intro t
    have w (t : ℝ) : G.eval (x+t) = x+(t+c*t^3) := by rw [s]; ring
    rw [w,w]
    simp only [T,eval_mul,eval_C,eval_add,eval_pow,eval_one,eval_sub,eval_X]
    ring
  let Z := C b*(X-C x)
  let A := Z^2-C r*Z+2
  let B := Z^2-C (r+1)*Z+C (r+1)
  let E := Z^2-C (r-1)*Z+C (1-r)
  have ap (y : ℝ) : 0 < A.eval y := by
    simp only [A,eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_ofNat]
    nlinarith [sq_nonneg (2*Z.eval y-r)]
  have bp (y : ℝ) : 0 < B.eval y := by
    simp only [B,eval_add,eval_sub,eval_mul,eval_C,eval_pow]
    nlinarith [sq_nonneg (2*Z.eval y-(r+1))]
  have w (t : ℝ) : G.eval (x+t) = x+(-t+r*b*t^2-b^2*t^3) := by rw [s]; ring
  have eq (t : ℝ) : G.eval (G.eval (x+t))-(x+t) =
      t^3*(b^2*A.eval (x+t)*B.eval (x+t)*E.eval (x+t)) := by
    rw [w,w]
    simp only [A,B,E,Z,eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_X,eval_ofNat,add_sub_cancel_left]
    ring
  rcases le.lt_or_eq with lt|eqr
  · refine ⟨3,C (b^2)*A*B*E,?_,equality ?_,Or.inl rfl⟩
    · intro y
      rw [eval_mul,eval_mul,eval_mul,eval_C]
      have ep : 0 < E.eval y := by
        simp only [E,eval_add,eval_sub,eval_mul,eval_C,eval_pow]
        nlinarith [sq_nonneg (2*Z.eval y-(r-1))]
      exact mul_pos (mul_pos (mul_pos (sq_pos_of_ne_zero bn) (ap _)) (bp _)) ep
    intro t
    rw [eval_mul,eval_mul,eval_mul,eval_C]
    exact eq t
  subst r
  refine ⟨5,C (b^4)*A*B,?_,equality ?_,Or.inr ⟨rfl,b,⟨bn,?_⟩,?_⟩⟩
  · intro y
    rw [eval_mul,eval_mul,eval_C]
    exact mul_pos (mul_pos (by positivity) (ap _)) (bp _)
  · intro t
    rw [eq,eval_mul,eval_mul,eval_C]
    have e : E.eval (x+t) = (b*t)^2 := by simp [E,Z]
    rw [e]; ring
  · intro t
    rw [w]; ring
  · simp [A,B,Z]; ring

theorem unique (p : P ≠ 0) (ep : P.comp G = P*L)
    (dis : Displacement G x k T) {y : ℝ} (py : P.eval y = 0) : y = x := by
  let s := {z : ℝ | P.IsRoot z}
  have fs : s.Finite := finite_setOfPred_isRoot p
  have ns : fs.toFinset.Nonempty := ⟨y,fs.mem_toFinset.mpr py⟩
  have reach (z : ℝ) (hz : z ∈ s) : G.eval (G.eval z) ∈ s := by
    change P.eval (G.eval (G.eval z)) = 0
    rw [← eval_comp,ep,eval_mul,← eval_comp,ep,eval_mul,show P.eval z = 0 from hz,zero_mul,zero_mul]
  have eq (z : ℝ) : G.eval (G.eval z)-z = (z-x)^k*T.eval z := by
    simpa only [eval_sub,eval_comp,eval_X,eval_mul,eval_C,eval_pow] using congrArg (eval z) dis.2.1
  rcases lt_trichotomy y x with lt|e|gt
  · let z := fs.toFinset.min' ns
    have hz : z ∈ s := fs.mem_toFinset.mp (Finset.min'_mem _ _)
    have hmin (t) (h : t ∈ s) : z ≤ t := Finset.min'_le _ _ (fs.mem_toFinset.mpr h)
    have zx : z < x := lt_of_le_of_lt (hmin y py) lt
    have lo : 0 ≤ G.eval (G.eval z)-z := sub_nonneg.mpr (hmin _ (reach z hz))
    rw [eq] at lo
    have od : Odd k := by rcases dis.2.2 with h|⟨h,_⟩ <;> rw [h] <;> decide
    exact (lo.not_gt (mul_neg_of_neg_of_pos (od.pow_neg (sub_neg.mpr zx)) (dis.1 _))).elim
  · exact e
  let z := fs.toFinset.max' ns
  have hz : z ∈ s := fs.mem_toFinset.mp (Finset.max'_mem _ _)
  have hmax (t) (h : t ∈ s) : t ≤ z := Finset.le_max' _ _ (fs.mem_toFinset.mpr h)
  have zx : x < z := lt_of_lt_of_le gt (show y ≤ z from hmax _ py)
  have hi : G.eval (G.eval z)-z ≤ 0 := sub_nonpos.mpr (hmax _ (reach z hz))
  rw [eq] at hi
  exact (hi.not_gt (mul_pos (pow_pos (sub_pos.mpr zx) _) (dis.1 _))).elim

end
end SqDynamics
#print axioms SqDynamics.equality
#print axioms SqDynamics.displacement
#print axioms SqDynamics.unique
