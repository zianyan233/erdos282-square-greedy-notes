import Fixed

/-! Fixed-point identities allowing two degrees of cancellation in the square root. -/
namespace SqContact
open Polynomial SqBlock SqCubic
noncomputable section
variable {P R G V W N U A B : Poly} {x : ℚ}

theorem lead {m n : ℕ} (a : A.eval x ≠ 0) (b : B.eval x ≠ 0)
    (e : (X-C x)^m*A = (X-C x)^n*B) : m = n ∧ A.eval x = B.eval x := by
  have ord (k : ℕ) (T : Poly) (h : T.eval x ≠ 0) :
      ((X-C x)^k*T).rootMultiplicity x = k := by
    have t : T ≠ 0 := fun z => h (by simp [z])
    rw [mul_comm,rootMultiplicity_mul_X_sub_C_pow t,rootMultiplicity_eq_zero h,zero_add]
  have h := congrArg (rootMultiplicity x) e
  rw [ord _ _ a,ord _ _ b] at h
  subst n
  exact ⟨rfl,congrArg (eval x) (mul_left_cancel₀ (pow_ne_zero _ (X_sub_C_ne_zero x)) e)⟩

theorem strip (n : N ≠ 0) (u : U ≠ 0) (x : ℚ) :
    ∃ j : ℕ, ∃ A B : Poly, N = (X-C x)^j*A ∧ U = (X-C x)^j*B ∧
      0 < A.eval x^2 + B.eval x^2 := by
  let j := min (N.rootMultiplicity x) (U.rootMultiplicity x)
  obtain ⟨A,ha⟩ := (pow_dvd_pow (X-C x) (show j ≤ N.rootMultiplicity x from min_le_left _ _)).trans
    (pow_rootMultiplicity_dvd N x)
  obtain ⟨B,hb⟩ := (pow_dvd_pow (X-C x) (show j ≤ U.rootMultiplicity x from min_le_right _ _)).trans
    (pow_rootMultiplicity_dvd U x)
  refine ⟨j,A,B,ha,hb,?_⟩
  have an := (mul_ne_zero_iff.mp (ha ▸ n : (X-C x)^j*A ≠ 0)).2
  have bn := (mul_ne_zero_iff.mp (hb ▸ u : (X-C x)^j*B ≠ 0)).2
  have l : N.rootMultiplicity x = A.rootMultiplicity x + j := by
    conv_lhs => rw [ha,mul_comm,rootMultiplicity_mul_X_sub_C_pow an]
  have r : U.rootMultiplicity x = B.rootMultiplicity x + j := by
    conv_lhs => rw [hb,mul_comm,rootMultiplicity_mul_X_sub_C_pow bn]
  by_contra! h
  have a : A.eval x = 0 := by nlinarith [sq_nonneg (B.eval x)]
  have b : B.eval x = 0 := by nlinarith [sq_nonneg (A.eval x)]
  have ap := (rootMultiplicity_pos an).mpr (show A.IsRoot x from a)
  have bp := (rootMultiplicity_pos bn).mpr (show B.IsRoot x from b)
  have : j = min (N.rootMultiplicity x) (U.rootMultiplicity x) := rfl
  omega

theorem fixedPole (e : Telescope [N,U] R P G 1)
    (n : N ≠ 0) (u : U ≠ 0) (fix : G.eval x = x) : P.eval x = 0 := by
  obtain ⟨j,A,B,ha,hb,ab⟩ := strip n u x
  let D := X-C x
  have t : (R*P.comp G-R.comp G*P)*(D^j*A*B)^2 =
      P*P.comp G*(A^2+B^2) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero j (X_sub_C_ne_zero x)))
    simp only [Telescope,Clears,one_pow,C_1,one_mul,ha,hb] at e
    unfold D
    linear_combination e
  have h := congrArg (eval x) t
  simp only [eval_mul,eval_pow,eval_add,eval_sub,eval_comp,fix] at h
  by_contra z
  have pos := mul_pos (mul_self_pos.mpr z) ab
  nlinarith

/-- Local order comparison at a pole of non-neutral multiplier.
The right side is the leading value after stripping both outputs. -/
theorem contact (p : P ≠ 0) (co : IsCoprime R P) (n : N ≠ 0) (u : U ≠ 0)
    (ep : V * P.comp G = P*(N*U)^2)
    (er : V * R.comp G = R*(N*U)^2-P*(N^2+U^2))
    (fix : G.eval x = x) (px : P.eval x = 0)
    {a : ℚ} (an : a ≠ 0) (wn : W ≠ 0) (vw : C a*V = W^2)
    (repel : (derivative G).eval x ^ P.rootMultiplicity x ≠ 1) :
    let m := P.rootMultiplicity x
    ∃ w j : ℕ, ∃ Z : Poly, ∃ s A B : ℚ, w ≤ W.natDegree ∧ 2*w = m+2*j ∧
      P = (X-C x)^m*Z ∧ Z.eval x ≠ 0 ∧ s ≠ 0 ∧ 0 < A^2+B^2 ∧
      s^2*((derivative G).eval x ^ m - 1)*R.eval x = a*Z.eval x*(A^2+B^2) := by
  let m := P.rootMultiplicity x
  let w := W.rootMultiplicity x
  have rx : R.eval x ≠ 0 := by
    obtain ⟨L,M,h⟩ := co
    intro r
    have z := congrArg (eval x) h
    simp [px,r] at z
  obtain ⟨Z,hz,nd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p x
  obtain ⟨Y,hy,ny⟩ := W.exists_eq_pow_rootMultiplicity_mul_and_not_dvd wn x
  have zx : Z.eval x ≠ 0 := fun e => nd (dvd_iff_isRoot.mpr e)
  have yx : Y.eval x ≠ 0 := fun e => ny (dvd_iff_isRoot.mpr e)
  change P = (X-C x)^m*Z at hz
  change W = (X-C x)^w*Y at hy
  have wd : w ≤ W.natDegree := by
    have l := natDegree_le_of_dvd (show (X-C x)^w ∣ W from ⟨Y,hy⟩) wn
    rwa [natDegree_pow,natDegree_X_sub_C,mul_one] at l
  obtain ⟨D,hd⟩ := (show X-C x ∣ G-C x from dvd_iff_isRoot.mpr (by simp [IsRoot,fix]))
  have de : (derivative G).eval x = D.eval x := by
    have h := congrArg (fun B : Poly => (derivative B).eval x) hd
    simpa [derivative_mul] using h
  have peel : V * D^m * Z.comp G = Z*(N*U)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero m (X_sub_C_ne_zero x))
    rw [hz,mul_comp,pow_comp,sub_comp,X_comp,C_comp,hd,mul_pow] at ep
    linear_combination ep
  obtain ⟨j,A,B,ha,hb,ab⟩ := strip n u x
  let T := D^m * Z.comp G * R - R.comp G * Z
  have id : W^2 * T = C a * P * Z * (N^2+U^2) := by
    unfold T
    rw [← vw]
    linear_combination C a*R*peel - C a*Z*er
  have t : (X-C x)^(2*w)*(Y^2*T) = (X-C x)^(m+2*j)*(C a*Z^2*(A^2+B^2)) := by
    rw [hy,hz,ha,hb] at id
    rw [Nat.mul_comm 2 w,pow_mul,pow_add,Nat.mul_comm 2 j,pow_mul]
    linear_combination id
  have te : T.eval x = ((derivative G).eval x ^ m - 1)*Z.eval x*R.eval x := by
    unfold T
    rw [eval_sub,eval_mul,eval_mul,eval_mul,eval_comp,eval_comp,eval_pow,fix,de]
    ring
  have nz : (Y^2*T).eval x ≠ 0 := by
    rw [eval_mul,eval_pow,te]
    exact mul_ne_zero (pow_ne_zero _ yx) (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr repel) zx) rx)
  have ne : (C a*Z^2*(A^2+B^2)).eval x ≠ 0 := by
    rw [eval_mul,eval_mul,eval_C,eval_pow,eval_add,eval_pow,eval_pow]
    exact mul_ne_zero (mul_ne_zero an (pow_ne_zero _ zx)) ab.ne'
  obtain ⟨o,eq⟩ := lead nz ne t
  simp only [eval_mul,eval_pow,te,eval_add,eval_C] at eq
  refine ⟨w,j,Z,Y.eval x,A.eval x,B.eval x,wd,o,hz,zx,yx,ab,?_⟩
  apply mul_left_cancel₀ zx
  linear_combination eq

end
end SqContact
#print axioms SqContact.lead
#print axioms SqContact.strip
#print axioms SqContact.fixedPole
#print axioms SqContact.contact
