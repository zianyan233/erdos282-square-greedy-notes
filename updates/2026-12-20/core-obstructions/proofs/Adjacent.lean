import Boundary

/-!
# Even denominator degree one below maximality

A quadratic odd part would spend the two degrees of cancellation at
its center. In the quadratic algebra the second iterate then fixes the
poles with multiplier 81. The pole order identity makes this impossible.
-/

namespace SqAdjacent
open Polynomial SqBlock SqCubic AdjoinRoot
noncomputable section
variable {G P R Q V D N U : Poly}

theorem survive (pull : Q.comp G = Q * D) {A B : Poly}
    (e : mk Q A = mk Q B) : mk Q (A.comp G) = mk Q (B.comp G) := by
  obtain ⟨Y,h⟩ := mk_eq_mk.mp e
  apply mk_eq_mk.mpr
  rw [← sub_comp,h,mul_comp,pull,mul_assoc]
  exact dvd_mul_right _ _

theorem compose (e : mk Q G = mk Q X) (A : Poly) :
    mk Q (A.comp G) = mk Q A := by
  induction A using Polynomial.induction_on' with
  | add A B h t => rw [add_comp,map_add,map_add,h,t]
  | monomial i c => rw [← C_mul_X_pow_eq_monomial,mul_comp,pow_comp,C_comp,X_comp,
      map_mul,map_mul,map_pow,map_pow,e]

theorem invertible (co : IsCoprime R Q) : IsUnit (mk Q R) := by
  obtain ⟨A,B,h⟩ := co
  apply isUnit_of_dvd_one
  have v := congrArg (mk Q) h
  rw [map_add,map_mul,map_mul,mk_self,mul_zero,add_zero,map_one] at v
  rw [← v]
  exact dvd_mul_left _ _

theorem exactOrder (q : 0 < Q.natDegree) {P : Poly} (p : P ≠ 0) :
    ∃ m : ℕ, ∃ T : Poly, P = Q^m*T ∧ ¬ Q ∣ T := by
  by_cases h : Q ∣ P
  · obtain ⟨T,ht⟩ := h
    have z := mul_ne_zero_iff.mp (ht ▸ p : Q*T ≠ 0)
    have lt : T.natDegree < P.natDegree := by rw [ht,natDegree_mul z.1 z.2]; omega
    obtain ⟨m,Y,hy,ny⟩ := exactOrder q z.2
    exact ⟨m+1,Y,by rw [ht,hy,pow_succ]; ring,ny⟩
  exact ⟨0,P,by rw [pow_zero,one_mul],h⟩
termination_by P.natDegree

/-- The pole order cannot be preserved when the second iterate
fixes the quadratic algebra with normal multiplier 81. -/
theorem noCycle (p : P ≠ 0) (co : IsCoprime R P) (q : 0 < Q.natDegree)
    (qp : Q ∣ P) (vq : IsCoprime V Q)
    (ep : V*P.comp G = P*(N*U)^2)
    (er : V*R.comp G = R*(N*U)^2-P*(N^2+U^2))
    (pull : Q.comp G = Q * D)
    (nine : mk Q D = 9) (twice : mk Q (G.comp G) = mk Q X) : False := by
  obtain ⟨m,T,pt,nt⟩ := exactOrder q p
  have mp : m ≠ 0 := by rintro rfl; simp only [pow_zero,one_mul] at pt; exact nt (pt ▸ qp)
  have peel : V * D^m * T.comp G = T*(N*U)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero m (ne_zero_of_natDegree_gt q))
    rw [pt,mul_comp,pow_comp,pull,mul_pow] at ep
    linear_combination ep
  let r := mk Q
  have vu : IsUnit (r V) := invertible vq
  have qg : Q ∣ P.comp G := by
    obtain ⟨Z,h⟩ := qp
    rw [h,mul_comp,pull,mul_assoc]
    exact dvd_mul_right _ _
  have cg : IsCoprime (R.comp G) (P.comp G) := co.map (compRingHom G)
  have ru : IsUnit (r (R.comp G)) := invertible (cg.of_isCoprime_of_dvd_right qg)
  have first : r (D^m * T.comp G * R) = r (T * R.comp G) := by
    have h := congrArg r peel
    have j := congrArg r er
    have zero : r P = 0 := mk_eq_zero.mpr qp
    simp only [map_mul,map_sub,map_pow,zero,zero_mul,sub_zero] at h j ⊢
    apply vu.mul_left_cancel
    linear_combination r R*h - r T*j
  have second := survive pull first
  have gd : r (D.comp G) = 9 := by
    have eq : r D = r (C 9) := by rw [map_ofNat,map_ofNat]; exact nine
    have h := survive pull eq
    rw [C_comp,map_ofNat,map_ofNat] at h
    exact h
  change r ((D^m * T.comp G * R).comp G) = r ((T * R.comp G).comp G) at second
  have t : r (T.comp (G.comp G)) = r T := compose twice _
  have rr : r (R.comp (G.comp G)) = r R := compose twice _
  have d : r D = 9 := nine
  simp only [mul_comp,pow_comp,comp_assoc,map_mul,map_pow,t,rr,d,gd] at first second
  have eq : (9^m*9^m-1:AdjoinRoot Q)*r T = 0 := by
    apply ru.mul_right_cancel
    linear_combination 9^m*second + first
  have h : (1:ℚ) < 9^m := one_lt_pow₀ (by norm_num) mp
  have nz : (9:ℚ)^m*9^m-1 ≠ 0 := by nlinarith
  have inv := (isUnit_iff_ne_zero.mpr nz).map (r.comp C)
  simp only [map_sub,map_one,map_pow,map_ofNat,map_mul] at inv
  apply nt
  apply mk_eq_zero.mp
  exact inv.mul_left_cancel (eq.trans (mul_zero _).symm)


/-- The differential identities show that the two roots form an
invariant set. Work over the quadratic algebra, split or nonsplit. -/
theorem centerData {Q H : Poly} {a : ℚ} (dg : G.natDegree = 3)
    (sf : Squarefree Q) (dq : Q.natDegree = 2)
    (hq : Q.comp G = C a * Q * H ^ 2) (dh : H.natDegree = Q.natDegree)
    (div : H ∣ derivative G) :
    ∃ x : ℚ, G.eval x = x ∧ Q.eval x ≠ 0 ∧ ((derivative G).eval x) ^ 2 = 9 ∧
      ∃ D : Poly, Q.comp G = Q*D ∧ mk Q D = 9 ∧ mk Q (G.comp G) = mk Q X := by
  obtain ⟨⟨x,fix,xc,nine⟩,de,e₁,u,v,un,lin,q₂,e₃⟩ := quadraticRelations dg sf dq hq dh div
  let D := C (1/9)*(derivative G)^2
  have pull : Q.comp G = Q*D := by
    have sc : (9:Poly)*C (1/9) = 1 := by
      rw [← map_ofNat C 9,← map_mul]; norm_num
    unfold D
    linear_combination -(C (1/9))*de - Q.comp G*sc
  refine ⟨x,fix,xc,nine,D,pull,?_⟩
  let r := mk Q
  have z : r Q = 0 := mk_self
  have zg : r (Q.comp G) = 0 := by rw [pull,map_mul,z,zero_mul]
  have same (A B : Poly) (h : derivative (A-B*Q) = 0) :
      r (A.comp G) = r A := by
    have f := eq_C_of_derivative_eq_zero h
    have e := congrArg (fun T : Poly => r (T.comp G)) f
    simp only [sub_comp,mul_comp,C_comp,map_sub,map_mul,zg,mul_zero,sub_zero] at e
    have a := congrArg r f
    rw [map_sub,map_mul,z,mul_zero,sub_zero] at a
    exact e.trans a.symm
  have qsq : r ((derivative Q).comp G)^2 = r (derivative Q)^2 := by
    have h := same ((derivative Q)^2) (2*C u) (by
      simp only [derivative_sub,derivative_sq,derivative_mul,derivative_ofNat,
        derivative_C,q₂,map_ofNat]
      ring)
    rw [pow_comp,map_pow,map_pow] at h
    exact h
  have sep := (separable_def Q).mp (PerfectField.separable_iff_squarefree.mpr sf)
  have uq : IsUnit (r (derivative Q)) := invertible sep.symm
  have e := congrArg r e₁
  simp only [map_add,map_mul,map_ofNat,z,mul_zero,zero_add] at e
  have g2 : r (derivative G)^2 = 81 := by
    apply (uq.pow 2).mul_right_cancel
    rw [← mul_pow,e,mul_pow,qsq]
    ring
  have d : r D = 9 := by
    have h : (9:Poly)*D = (derivative G)^2 := by
      apply mul_right_cancel₀ sf.ne_zero
      rw [de,pull]; ring
    have m := congrArg r h
    rw [map_mul,map_pow,map_ofNat,g2] at m
    apply (show IsUnit (9:AdjoinRoot Q) from by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr
        (by norm_num : (9:ℚ) ≠ 0)).map (r.comp C)).mul_left_cancel
    rw [m]; ring
  refine ⟨d,?_⟩
  have iu : IsUnit (r (C u)) := (isUnit_iff_ne_zero.mpr un).map (r.comp C)
  have gfix : r ((derivative G).comp G) = r (derivative G) := by
    have h := same (C u * derivative G) (derivative (derivative (derivative G))) (by
      have d₄ : derivative (derivative (derivative (derivative G))) = 0 :=
        derivative_of_natDegree_zero (by simp only [natDegree_derivative,dg])
      rw [derivative_sub,derivative_mul,derivative_C,derivative_mul,d₄]
      linear_combination -e₃)
    rw [mul_comp,C_comp,map_mul,map_mul] at h
    exact iu.mul_left_cancel h
  have ee := congrArg (fun W : Poly => r (W.comp G)) e₁
  simp only [add_comp,mul_comp,ofNat_comp,map_add,map_mul,map_natCast,zg,
    mul_zero,zero_add,gfix,comp_assoc] at ee
  have fixq : r ((derivative Q).comp (G.comp G)) = r (derivative Q) := by
    apply (show IsUnit (81:AdjoinRoot Q) from by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr
        (by norm_num : (81:ℚ) ≠ 0)).map (r.comp C)).mul_left_cancel
    linear_combination -9*ee - r (derivative G)*e + r (derivative Q)*g2
  rw [lin,add_comp,mul_comp,C_comp,C_comp,X_comp,map_add,map_add,map_mul,map_mul] at fixq
  exact iu.mul_left_cancel (add_right_cancel fixq)


/-- A repelling rational fixed point consumes a zero of V. -/
theorem hit {x : ℚ} (p : P ≠ 0) (co : IsCoprime R P)
    (ep : V * P.comp G = P * (N * U)^2)
    (er : V * R.comp G = R * (N*U)^2-P*(N^2+U^2))
    (fix : G.eval x = x) (repel : ((derivative G).eval x)^2 = 9) :
    V.eval x = 0 := by
  by_contra vn
  have e : V * P.comp G = 1 * P * (N*U)^2 := by rw [one_mul,ep]
  have r : V * R.comp G = 1 * (R*(N*U)^2-P*(N^2+U^2)) := by rw [one_mul,er]
  rcases (neutralAt p co e r fix vn).2 with h|h <;> rw [h] at repel <;> norm_num at repel

variable {S L : Poly}

/-- The fixed point and the odd poles together require more than
two degrees of cancellation. -/
theorem oddPair {a : ℚ} (p : Q*S^2 ≠ 0) (co : IsCoprime R (Q*S^2))
    (ep : V * (Q*S^2).comp G = Q*S^2*(N*U)^2)
    (er : V * R.comp G = R*(N*U)^2-Q*S^2*(N^2+U^2))
    (v : V.natDegree = 2) (g : G.natDegree = 3) (sq : Squarefree Q)
    (dq : Q.natDegree = 2) (h : Q.comp G = C a*Q*L^2)
    (l : L.natDegree = Q.natDegree) (div : L ∣ derivative G) : False := by
  obtain ⟨x,fix,non,rep,D,pull,d,tw⟩ := centerData g sq dq h l div
  have vx := hit p co ep er fix rep
  have aq : IsCoprime (X-C x) Q := ((irreducible_X_sub_C x).isCoprime_or_dvd Q).resolve_right
    (fun e => non (dvd_iff_isRoot.mp e))
  have vw := doubleCost (irreducible_X_sub_C x).squarefree aq co ep er
    (dvd_iff_isRoot.mpr vx)
  obtain ⟨Z,z⟩ := vw
  have nz := mul_ne_zero_iff.mp (z ▸ ne_zero_of_natDegree_gt
    (show 0 < V.natDegree by omega) : (X-C x)^2*Z ≠ 0)
  have vd := congrArg natDegree z
  rw [natDegree_mul nz.1 nz.2,natDegree_pow,natDegree_X_sub_C] at vd
  have uz : IsUnit Z := Polynomial.isUnit_iff.mpr ⟨Z.coeff 0, by
    apply isUnit_iff_ne_zero.mpr
    intro he
    have hz := eq_C_of_natDegree_eq_zero (show Z.natDegree = 0 by omega)
    exact nz.2 (by rw [hz,he,C_0]), (eq_C_of_natDegree_eq_zero (by omega)).symm⟩
  have vq : IsCoprime V Q := by
    rw [z]
    apply (aq.pow_left).mul_left
    obtain ⟨B,hb⟩ := (uz.dvd : Z ∣ 1)
    exact ⟨B,0,by rw [zero_mul,add_zero,mul_comm]; exact hb.symm⟩
  exact noCycle p co (by omega) (dvd_mul_right _ _) vq ep er pull d tw


/-- With only two degrees of cancellation, even pole degree forces
the whole denominator to be a scalar times a square. -/
theorem adjacentSquare (e : Telescope [N,U] R P G 1) (p : P ≠ 0)
    (co : IsCoprime R P) (n : N ≠ 0) (u : U ≠ 0) (g : G.natDegree = 3)
    (adj : P.natDegree + 1 = N.natDegree + U.natDegree) (even : Even P.natDegree) :
    ∃ a : ℚ, ∃ S : Poly, P = C a * S^2 := by
  obtain ⟨V,v,d,ep,er⟩ := cancel e p co n u g
  have dv : V.natDegree = 2 := by omega
  obtain ⟨Q,S,sq,fac⟩ := splitOdd p
  subst P
  have sn : S ≠ 0 := by intro h; simp [h] at p
  obtain ⟨budget,pair⟩ := SqCubic.pullback sq p co v g ep er
  obtain ⟨j,even⟩ := even
  rw [natDegree_mul sq.ne_zero (pow_ne_zero _ sn),natDegree_pow] at even
  have zero : Q.natDegree = 0 := by
    by_contra ne
    have dq : Q.natDegree = 2 := by omega
    obtain ⟨a,L,h,l,div⟩ := pair dv dq
    exact oddPair p co ep er dv g sq dq h l div
  exact ⟨_,S,congrArg (fun W : Poly => W*S^2) (eq_C_of_natDegree_eq_zero zero)⟩

/-- The whole output pair (2,3), in all transition and denominator
degrees compatible with greedy spacing. -/
theorem noTwoThree (e : Telescope [N,U] R P G 1) (p : P ≠ 0)
    (co : IsCoprime R P) (n : N.natDegree = 2) (u : U.natDegree = 3)
    (last : 3*U.natDegree ≤ 2*G.natDegree*N.natDegree) : False := by
  have first : 3*N.natDegree ≤ 2*U.natDegree := by omega
  have np : 0 < N.natDegree := by omega
  obtain ⟨g,_,lo,hi,parity,_⟩ := two e p co np first last
  have f : P.natDegree = 4 := by
    by_contra ne
    obtain ⟨j,hj⟩ := parity (by omega)
    omega
  obtain ⟨a,S,h⟩ := adjacentSquare e p co (ne_zero_of_natDegree_gt np)
    (ne_zero_of_natDegree_gt (by omega : 0 < U.natDegree)) g (by omega) ⟨2,by omega⟩
  exact SqBoundary.noSquareDenominator e p co np first last (by omega) h (natDegree_C _)

end
end SqAdjacent
#print axioms SqAdjacent.survive
#print axioms SqAdjacent.compose
#print axioms SqAdjacent.invertible
#print axioms SqAdjacent.exactOrder
#print axioms SqAdjacent.noCycle
#print axioms SqAdjacent.centerData
#print axioms SqAdjacent.hit
#print axioms SqAdjacent.oddPair
#print axioms SqAdjacent.adjacentSquare
#print axioms SqAdjacent.noTwoThree
