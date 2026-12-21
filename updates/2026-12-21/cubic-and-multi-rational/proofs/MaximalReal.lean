import RealCubic

/-! Real poles on the maximal face. -/
namespace SqMaximalReal
open Polynomial SqRealCubic
noncomputable section

variable {G R P L K N U : ℝ[X]} {a : ℝ}

theorem neutralPoint (p : P ≠ 0) (co : IsCoprime R P)
    (ep : P.comp G = P*L) (er : R.comp G = R*L-P*K)
    (pos : ∀ x : ℝ, L.eval x = 1 → K.eval x ≠ 0)
    {x : ℝ} (fix : G.eval x = x) :
    L.eval x = 1 ∧ ((derivative G).eval x = 1 ∨ (derivative G).eval x = -1) := by
  have hp := congrArg (eval x) ep
  have hr := congrArg (eval x) er
  simp only [eval_comp,fix,eval_mul,eval_sub] at hp hr
  have px : P.eval x = 0 := by
    by_contra h
    have z : L.eval x = 1 := mul_left_cancel₀ h (hp.symm.trans (mul_one _).symm)
    rw [z,mul_one] at hr
    exact mul_ne_zero h (pos x z) (by linear_combination hr)
  have rx : R.eval x ≠ 0 := by
    obtain ⟨A,B,h⟩ := co
    intro e
    have z := congrArg (eval x) h
    simp [px,e] at z
  rw [px,zero_mul,sub_zero] at hr
  have lx : L.eval x = 1 := mul_left_cancel₀ rx (hr.symm.trans (mul_one _).symm)
  obtain ⟨D,hd⟩ := (show X-C x ∣ G-C x from dvd_iff_isRoot.mpr (by simp [IsRoot,fix]))
  obtain ⟨Z,hz,nd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p x
  have zx : Z.eval x ≠ 0 := fun e => nd (dvd_iff_isRoot.mpr e)
  let m := P.rootMultiplicity x
  have mp : m ≠ 0 := ((rootMultiplicity_pos p).mpr (show P.IsRoot x from px)).ne'
  have peel : D^m * Z.comp G = Z*L := by
    apply mul_left_cancel₀ (pow_ne_zero m (X_sub_C_ne_zero x))
    change P = (X-C x)^m*Z at hz
    rw [hz,mul_comp,pow_comp,sub_comp,X_comp,C_comp,hd,mul_pow] at ep
    linear_combination ep
  have t := congrArg (eval x) peel
  simp only [eval_mul,eval_comp,eval_pow,fix,lx] at t
  have e : D.eval x ^ m = 1 := by apply mul_right_cancel₀ zx; linear_combination t
  have h := congrArg (fun W : ℝ[X] => (derivative W).eval x) hd
  simp [derivative_mul] at h
  rw [h]
  exact ⟨lx,((pow_eq_one_iff_of_ne_zero mp).mp e).imp_right And.left⟩

theorem neutral (p : P ≠ 0) (co : IsCoprime R P)
    (ep : P.comp G = P*L) (er : R.comp G = R*L-P*K)
    (pos : ∀ x : ℝ, L.eval x ≠ 0 → 0 < K.eval x)
    (nonneg : ∀ x : ℝ, 0 ≤ L.eval x) : Neutral G := by
  refine ⟨fun x fix => (neutralPoint p co ep er
    (fun t e => (pos t (e.symm ▸ one_ne_zero)).ne') fix).2,?_⟩
  intro x y xy yx
  have pp : P.comp (G.comp G) = P*(L*L.comp G) := by rw [← comp_assoc,ep,mul_comp,ep,mul_assoc]
  have rr : R.comp (G.comp G) = R*(L*L.comp G)-P*(K*L.comp G+L*K.comp G) := by
    rw [← comp_assoc,er,sub_comp,mul_comp,mul_comp,er,ep]; ring
  have h (z : ℝ) (e : (L*L.comp G).eval z = 1) :
      (K*L.comp G+L*K.comp G).eval z ≠ 0 := by
    rw [eval_mul,eval_comp] at e
    have b := mul_ne_zero_iff.mp (show L.eval z * L.eval (G.eval z) ≠ 0 by rw [e]; exact one_ne_zero)
    rw [eval_add,eval_mul,eval_mul,eval_comp,eval_comp]
    exact (add_pos (mul_pos (pos _ b.1) ((nonneg _).lt_of_ne b.2.symm))
      (mul_pos ((nonneg _).lt_of_ne b.1.symm) (pos _ b.2))).ne'
  have z := (neutralPoint p co pp rr h (x := x) (by rw [eval_comp,xy,yx])).2
  rw [derivative_comp,eval_mul,eval_comp,xy] at z
  rcases z with l|l <;> linarith

/-- A finite forward invariant pole set has no extra real preimages. -/
theorem nonzero (p : P ≠ 0) (co : IsCoprime R P)
    (ep : P.comp G = P*L) (er : R.comp G = R*L-P*K)
    (inj : Function.Injective G.eval) (x : ℝ) : L.eval x ≠ 0 := by
  let S := {x | P.IsRoot x}
  have _ : Finite S := (finite_setOfPred_isRoot p).to_subtype
  have link (t : ℝ) : P.eval (G.eval t) = P.eval t * L.eval t := by
    rw [← eval_comp,ep,eval_mul]
  let f (t : S) : S := ⟨G.eval t.val,by
    change P.eval (G.eval t.val) = 0
    rw [link,show P.eval t.val = 0 from t.property,zero_mul]⟩
  have fi : Function.Injective f := fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h))
  intro h
  have z : P.eval (G.eval x) = 0 := by rw [link,h,mul_zero]
  obtain ⟨u,hu⟩ := (Finite.surjective_of_injective fi) ⟨G.eval x,z⟩
  have e : u.val = x := inj (congrArg Subtype.val hu)
  have px : P.eval x = 0 := e ▸ (show P.eval u.val = 0 from u.property)
  have rx : R.eval (G.eval x) = 0 := by rw [← eval_comp,er]; simp [h,px]
  obtain ⟨A,B,c⟩ := co
  have v := congrArg (eval (G.eval x)) c
  simp [rx,z] at v

theorem realOutputs (p : P ≠ 0) (co : IsCoprime R P) (dg : G.natDegree = 3)
    (ep : P.comp G = C a*P*(N*U)^2)
    (er : R.comp G = C a*(R*(N*U)^2-P*(N^2+U^2))) :
    Function.Injective G.eval ∧ (∀ x : ℝ, N.eval x ≠ 0 ∧ U.eval x ≠ 0) ∧
    Even N.natDegree ∧ Even U.natDegree ∧ Neutral G := by
  let L := C a*(N*U)^2
  let K := C a*(N^2+U^2)
  have pl : P.comp G = P*L := by rw [ep]; unfold L; ring
  have rl : R.comp G = R*L-P*K := by rw [er]; unfold L K; ring
  have link (t : ℝ) (z : L.eval t ≠ 0) :
      a ≠ 0 ∧ 0 < N.eval t^2+U.eval t^2 := by
    unfold L at z
    rw [eval_mul,eval_C,eval_pow,eval_mul] at z
    obtain ⟨an,n⟩ := mul_ne_zero_iff.mp z
    have hn : N.eval t ≠ 0 := fun h => n (by simp [h])
    exact ⟨an,add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) (sq_nonneg _)⟩
  have d : (G-X).natDegree = 3 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X]; omega),dg]
  obtain ⟨x,fix⟩ := oddRoot (P := G-X) (by rw [d]; decide)
  rw [eval_sub,eval_X,sub_eq_zero] at fix
  have pos (t : ℝ) (e : L.eval t = 1) : K.eval t ≠ 0 := by
    obtain ⟨an,h⟩ := link t (by rw [e]; exact one_ne_zero)
    unfold K
    rw [eval_mul,eval_C,eval_add,eval_pow,eval_pow]
    exact mul_ne_zero an h.ne'
  have l := (neutralPoint p co pl rl pos fix).1
  unfold L at l
  rw [eval_mul,eval_C,eval_pow] at l
  have ap : 0 < a := pos_of_mul_pos_left (l.symm ▸ one_pos) (sq_nonneg _)
  have neu : Neutral G := by
    apply neutral p co pl rl
    · intro t h
      unfold K
      rw [eval_mul,eval_C,eval_add,eval_pow,eval_pow]
      exact mul_pos ap (link t h).2
    intro t
    unfold L; rw [eval_mul,eval_C,eval_pow]; positivity
  have inj := SqRealCubic.injective dg neu
  have real (t : ℝ) : N.eval t ≠ 0 ∧ U.eval t ≠ 0 := by
    have h := nonzero p co pl rl inj t
    unfold L at h
    rw [eval_mul,eval_C,eval_pow,eval_mul] at h
    exact ⟨fun z => h (by simp [z]),fun z => h (by simp [z])⟩
  refine ⟨inj,real,?_,?_,neu⟩
  · rcases Nat.even_or_odd N.natDegree with even|od
    · exact even
    obtain ⟨t,h⟩ := oddRoot od
    exact ((real t).1 h).elim
  · rcases Nat.even_or_odd U.natDegree with even|od
    · exact even
    obtain ⟨t,h⟩ := oddRoot od
    exact ((real t).2 h).elim

open SqBlock

/-- Every maximal telescope has two even output degrees and no real
output zeros. This includes arbitrary coefficients and no spacing test. -/
theorem maximalEven {N U R P G : SqBlock.Poly}
    (e : Telescope [N,U] R P G 1) (p : P ≠ 0) (co : IsCoprime R P)
    (n : N ≠ 0) (u : U ≠ 0) (dg : G.natDegree = 3)
    (f : P.natDegree = N.natDegree + U.natDegree) :
    Even N.natDegree ∧ Even U.natDegree ∧
    (∀ x : ℝ, aeval x N ≠ 0 ∧ aeval x U ≠ 0) ∧
    Function.Injective (fun x : ℝ => aeval x G) := by
  obtain ⟨a,_,ep,er⟩ := maximal e p co n u dg f
  let i := algebraMap ℚ ℝ
  have h := congrArg (Polynomial.map i) ep
  have t := congrArg (Polynomial.map i) er
  simp only [Polynomial.map_comp,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_add,
    Polynomial.map_pow,Polynomial.map_C] at h t
  have cr : IsCoprime (R.map i) (P.map i) := co.map (mapRingHom i)
  obtain ⟨inj,real,en,eu,_⟩ := realOutputs (Polynomial.map_ne_zero p) cr
    (by rw [natDegree_map,dg]) h t
  rw [natDegree_map] at en eu
  refine ⟨en,eu,fun x => ?_,fun x y j => inj ?_⟩
  · simpa only [i,eval_map_algebraMap] using real x
  simpa only [i,eval_map_algebraMap] using j

end
end SqMaximalReal
#print axioms SqMaximalReal.neutralPoint
#print axioms SqMaximalReal.neutral
#print axioms SqMaximalReal.nonzero
#print axioms SqMaximalReal.realOutputs
#print axioms SqMaximalReal.maximalEven
