import Dynamics

/-! Displacement of an iterate determines the order and leading coefficient. -/
namespace SqLocal
open Polynomial SqDynamics SqRealCubic
noncomputable section

variable {P R S G D K Z T : ℝ[X]} {x : ℝ} {m j : ℕ}

theorem factor (W D : ℝ[X]) : ∃ A, W.comp D-W = (D-X)*A := by
  have e := sub_dvd_eval_sub D X (W.map C)
  rw [eval_map,eval_map] at e
  change D-X ∣ W.comp D-W.comp X at e
  rwa [comp_X] at e

theorem lead (z : Z.eval x ≠ 0) (r : R.eval x ≠ 0) (kn : K.eval x ≠ 0)
    (fac : P = (X-C x)^m*Z) (mp : 0 < m)
    (e : R*P.comp D-R.comp D*P = P^2*K)
    (jp : 0 < j) (f : D-X = (X-C x)^(j+1)*T) (tn : T.eval x ≠ 0) :
    m = j ∧ m * T.eval x * R.eval x = Z.eval x*K.eval x := by
  let B := X-C x
  let L := 1+B^j*T
  have dc : D-C x = B*L := by
    unfold L B
    rw [pow_succ] at f
    linear_combination f
  have h : R*L^m*Z.comp D-R.comp D*Z = B^m*(Z^2*K) := by
    apply mul_left_cancel₀ (pow_ne_zero m (X_sub_C_ne_zero x))
    rw [fac,mul_comp,pow_comp,sub_comp,X_comp,C_comp,dc,mul_pow] at e
    unfold B at *
    linear_combination e
  obtain ⟨A,ha⟩ := factor Z D
  obtain ⟨C',hc⟩ := factor R D
  let M := ∑ i ∈ Finset.range m, L^i
  have gm : L^m - 1 = B^j*T*M := by
    rw [← mul_geom_sum]
    change (L-1)*M = _
    rw [show L-1=B^j*T by unfold L; ring]
  let W := R*T*M*Z.comp D+B*T*(R*A-C'*Z)
  have w : B^j*W = B^m*(Z^2*K) := by
    change Z.comp D-Z = (D-X)*A at ha
    change D-X = B^(j+1)*T at f
    rw [f,pow_succ] at ha hc
    unfold W
    linear_combination h - R*Z.comp D*gm - R*ha + Z*hc
  have bx : B.eval x = 0 := by simp [B]
  have dx : D.eval x = x := by
    have t := congrArg (eval x) dc
    simpa [bx] using sub_eq_zero.mp (by simpa [bx] using t : D.eval x - x = 0)
  have lm : L.eval x = 1 := by simp [L,bx,zero_pow jp.ne']
  have mm : M.eval x = m := by simp [M,eval_finsetSum,lm]
  have wx : W.eval x = R.eval x*T.eval x*m*Z.eval x := by
    simp only [W,eval_add,eval_mul,eval_comp,mm,dx,bx,zero_mul,add_zero]
  have wn : W.eval x ≠ 0 := by rw [wx]; positivity
  have zk : (Z^2*K).eval x ≠ 0 := by rw [eval_mul,eval_pow]; exact mul_ne_zero (pow_ne_zero _ z) kn
  have ord (V : ℝ[X]) (vn : V.eval x ≠ 0) (i : ℕ) : (B^i*V).rootMultiplicity x = i := by
    have v : V ≠ 0 := fun q => vn (by simp [q])
    unfold B
    rw [mul_comm,rootMultiplicity_mul_X_sub_C_pow v,rootMultiplicity_eq_zero vn,zero_add]
  have o := congrArg (rootMultiplicity x) w
  rw [ord _ wn,ord _ zk] at o
  refine ⟨o.symm,?_⟩
  subst j
  have a := congrArg (eval x) (mul_left_cancel₀ (pow_ne_zero m (X_sub_C_ne_zero x)) w)
  rw [wx,eval_mul,eval_pow] at a
  apply mul_right_cancel₀ z
  linear_combination a


theorem necessary (p : P ≠ 0) (co : IsCoprime R P) (dg : G.natDegree = 3)
    {a d : ℝ} {N U : ℝ[X]}
    (ep : P.comp G = C a*P*(N*U)^2)
    (er : R.comp G = C a*(R*(N*U)^2-P*(N^2+U^2)))
    (fac : P = C d*S^2) (ev : Even S.natDegree) :
    ∃ x b : ℝ, Exceptional G x b ∧ S.rootMultiplicity x = 2 ∧
      G.eval x = x ∧ (N*U).eval x ≠ 0 ∧ a*(N*U).eval x^2 = 1 ∧
      ∀ Y : ℝ[X], S = (X-C x)^2*Y →
        8*b^4*R.eval x*(N*U).eval x^2 = d*Y.eval x^2*(N.eval x^2+U.eval x^2) := by
  obtain ⟨_,real,_,_,neu⟩ := SqMaximalReal.realOutputs p co dg ep er
  obtain ⟨x,fix,k,T,dis⟩ := displacement dg neu
  let L := C a*(N*U)^2
  let J := C a*(N^2+U^2)
  have pp : P.comp G = P*L := by rw [ep]; unfold L; ring
  have rr : R.comp G = R*L-P*J := by rw [er]; unfold L J; ring
  have nu := real x
  have nx : (N*U).eval x ≠ 0 := by rw [eval_mul]; exact mul_ne_zero nu.1 nu.2
  have ss : 0 < N.eval x^2+U.eval x^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero nu.1) (sq_nonneg _)
  have an : a ≠ 0 := by
    intro e
    have h := congrArg (eval x) ep
    have t := congrArg (eval x) er
    obtain ⟨A,B,l⟩ := co
    have u := congrArg (eval x) l
    simp [fix,e] at h t
    simp [h,t] at u
  have jx : J.eval x ≠ 0 := by
    unfold J
    rw [eval_mul,eval_C,eval_add,eval_pow,eval_pow]
    exact mul_ne_zero an ss.ne'
  have lx : L.eval x = 1 := by
    have nz (t : ℝ) (_ : L.eval t = 1) : J.eval t ≠ 0 := by
      unfold J
      rw [eval_mul,eval_C,eval_add,eval_pow,eval_pow]
      exact mul_ne_zero an (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (real t).1) (sq_nonneg _)).ne'
    exact (SqMaximalReal.neutralPoint p co pp rr nz fix).1
  have px : P.eval x = 0 := by
    have t := congrArg (eval x) rr
    rw [eval_comp,fix,eval_sub,eval_mul,lx,mul_one,eval_mul] at t
    exact (mul_eq_zero.mp (by linarith : P.eval x * J.eval x = 0)).resolve_right jx
  have rx : R.eval x ≠ 0 := by
    intro h
    obtain ⟨A,B,l⟩ := co
    have u := congrArg (eval x) l
    simp [h,px] at u
  let K := J*L.comp G+L*J.comp G
  have eq : R*P.comp (G.comp G)-R.comp (G.comp G)*P = P^2*K := by
    rw [← comp_assoc,← comp_assoc,rr,pp,sub_comp,mul_comp P L,mul_comp R L,mul_comp P J,pp,rr]
    unfold K
    ring
  have kx : K.eval x = 2*J.eval x := by
    simp [K,fix,lx,two_mul]
  have kn : K.eval x ≠ 0 := by rw [kx]; exact mul_ne_zero two_ne_zero jx
  have dn : d ≠ 0 := fun z => p (by simp [fac,z])
  have sn : S ≠ 0 := fun z => p (by simp [fac,z])
  have sx : S.eval x = 0 := by simpa [fac,dn] using px
  let m := S.rootMultiplicity x
  have mp : 0 < m := (rootMultiplicity_pos sn).mpr (show S.IsRoot x from sx)
  obtain ⟨W,hw,nd⟩ := S.exists_eq_pow_rootMultiplicity_mul_and_not_dvd sn x
  change S = (X-C x)^m*W at hw
  have wx : W.eval x ≠ 0 := fun e => nd (dvd_iff_isRoot.mpr e)
  have wn : W ≠ 0 := fun z => wx (by simp [z])
  have me : Even m := by
    rcases Nat.even_or_odd W.natDegree with ⟨k,hk⟩|od
    · obtain ⟨j,hj⟩ := ev
      rw [hw,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero x)) wn,natDegree_pow,natDegree_X_sub_C] at hj
      exact ⟨j-k,by omega⟩
    obtain ⟨t,ht⟩ := oddRoot od
    have t0 : P.eval t = 0 := by simp [fac,hw,ht]
    exact (wx ((unique p pp dis t0) ▸ ht)).elim
  have z : (C d*W^2).eval x ≠ 0 := by simp [dn,wx]
  have rep : P = (X-C x)^(2*m)*(C d*W^2) := by
    rw [fac,hw,Nat.mul_comm 2 m,pow_mul]; ring
  have kpos : 2 ≤ k := by rcases dis.2.2 with l|⟨l,_⟩ <;> omega
  have de : G.comp G-X = (X-C x)^(k-1+1)*T := by rw [Nat.sub_add_cancel (by omega)]; exact dis.2.1
  obtain ⟨mm,rel⟩ := lead z rx kn rep (by omega) eq (by omega) de (dis.1 _).ne'
  obtain ⟨j,hj⟩ := me
  rcases dis.2.2 with k3|⟨k5,b,ex,tx⟩
  · omega
  have m2 : m = 2 := by omega
  have ax : a*(N*U).eval x^2 = 1 := by simpa only [L,eval_mul,eval_pow,eval_C] using lx
  refine ⟨x,b,ex,m2,fix,nx,ax,fun Y hy => ?_⟩
  have yw : Y = W := by
    rw [m2] at hw
    exact mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero x)) (hy.symm.trans hw)
  rw [yw]
  rw [m2,tx,kx,eval_mul,eval_C,eval_pow] at rel
  unfold J at rel
  rw [eval_mul,eval_C,eval_add,eval_pow,eval_pow] at rel
  norm_num at rel
  linear_combination ((N*U).eval x)^2/2*rel + d*W.eval x^2*(N.eval x^2+U.eval x^2)*ax

end
end SqLocal
#print axioms SqLocal.factor
#print axioms SqLocal.lead
#print axioms SqLocal.necessary
