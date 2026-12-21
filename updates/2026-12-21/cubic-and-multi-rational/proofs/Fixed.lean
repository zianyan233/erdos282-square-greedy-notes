import Adjacent
import Orbit

/-! Local calculations at rational fixed points with two degrees of cancellation. -/
namespace SqFixed
open Polynomial SqBlock SqCubic
noncomputable section

variable {G P R N U V Q S : Poly} {x y v : ℚ}

/-- Extract the linear odd part and both square factors. -/
theorem extract (sq : Squarefree Q) (p : Q*S^2 ≠ 0) (co : IsCoprime R (Q*S^2))
    (v : V ≠ 0) (g : G.natDegree = 3)
    (ep : V * (Q*S^2).comp G = Q*S^2*(N*U)^2)
    (er : V * R.comp G = R*(N*U)^2-Q*S^2*(N^2+U^2))
    (od : Odd (Q*S^2).natDegree) (dv : V.natDegree ≤ 4)
    (same : ∀ J L : Poly, Q.natDegree = 1 → J.natDegree = 1 → IsCoprime J Q →
      Q.comp G = J*L^2 → False) :
    Q.natDegree = 1 ∧ ∃ a : ℚ, ∃ L W : Poly, a ≠ 0 ∧
      Q.comp G = C a*Q*L^2 ∧ L.natDegree = 1 ∧ C a * V = W^2 ∧ W.natDegree ≤ 2 := by
  have sn : S ≠ 0 := by intro h; simp [h] at p
  have bd := (SqCubic.pullback sq p co v g ep er).1
  rw [natDegree_mul sq.ne_zero (pow_ne_zero _ sn),natDegree_pow] at od
  obtain ⟨k,hk⟩ := od
  have dq : Q.natDegree = 1 := by omega
  obtain ⟨J,L,sj,eJ⟩ := splitOdd (compNZ g sq.ne_zero)
  have ln : L ≠ 0 := by
    intro h
    exact compNZ g sq.ne_zero (by rw [eJ,h]; ring)
  have h : J*V*(L*S.comp G)^2 = Q*(S*(N*U))^2 := by
    rw [mul_comp,pow_comp,eJ] at ep
    linear_combination ep
  have nz := mul_ne_zero ln (compNZ g sn)
  obtain ⟨W,hw⟩ := divideSquare sq nz (show (L*S.comp G)^2 ∣ Q*(S*(N*U))^2 by
    rw [← h]; exact dvd_mul_left _ _)
  have par : J*V = Q*W^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 nz)
    rw [h,hw]; ring
  obtain ⟨bl,_⟩ := tripleCost sj sq co ep er v par
  have dj := congrArg natDegree eJ
  rw [natDegree_comp,g,natDegree_mul sj.ne_zero (pow_ne_zero _ ln),natDegree_pow] at dj
  have je : J.natDegree = 1 := by omega
  have jq : IsCoprime J Q → False := fun cd => same J L dq je cd eJ
  obtain ⟨B,hb⟩ := ((irreducible_of_degree_eq_one (p := Q)
    (by rw [degree_eq_natDegree sq.ne_zero,dq,Nat.cast_one])).isCoprime_or_dvd J).resolve_left
    (fun e => jq e.symm)
  have bn : B ≠ 0 := fun z => sj.ne_zero (by rw [hb,z,mul_zero])
  have dj' := congrArg natDegree hb
  rw [natDegree_mul sq.ne_zero bn] at dj'
  let a := B.coeff 0
  have ha : J = C a*Q := by
    rw [hb,mul_comm,eq_C_of_natDegree_eq_zero (by omega : B.natDegree = 0)]
  have an : a ≠ 0 := fun e => sj.ne_zero (by rw [ha,e,C_0,zero_mul])
  have ew : C a * V = W^2 := by
    apply mul_left_cancel₀ sq.ne_zero
    rw [← par,ha]; ring
  have dw := congrArg natDegree ew
  rw [natDegree_C_mul an,natDegree_pow] at dw
  exact ⟨dq,a,L,W,an,by rw [eJ,ha],by omega,ew,by omega⟩

theorem lin {L : Poly} (d : L.natDegree = 1) :
    ∃ b c : ℚ, b ≠ 0 ∧ L = C b * (X - C c) := by
  let b := L.coeff 1
  have bn : b ≠ 0 := by
    unfold b
    rw [← d,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < L.natDegree))
  refine ⟨b,-L.coeff 0 / b,bn,?_⟩
  rw [mul_sub,← map_mul,mul_div_cancel₀ _ bn,map_neg,sub_neg_eq_add]
  exact eq_X_add_C_of_natDegree_le_one d.le

end
end SqFixed
#print axioms SqFixed.extract
#print axioms SqFixed.lin
