import Multi

/-! Height comparison identifies output degrees in the new coordinate. -/
namespace SqRates
open Polynomial SqHeight SqHeights SqProjective SqCharts SqOrbit
noncomputable section

def Rate (x y : ℕ → ℚ) (d : ℕ) : Prop :=
  ∃ u v : ℚ, 0 < u ∧ 0 < v ∧ ∀ i, ht (y i) ≤ u * ht (x i)^d ∧
    ht (x i)^d ≤ v * ht (y i)

variable {x y z : ℕ → ℚ} {a b : ℕ} {A B : Poly}

theorem ofRep (r : Represents A B x y) : Rate x y (deg A B) := bounds r

theorem Rate.comp (p : Rate x y a) (q : Rate y z b) : Rate x z (a*b) := by
  obtain ⟨s,t,sp,tp,h⟩ := p
  obtain ⟨u,v,up,vp,k⟩ := q
  refine ⟨u*s^b,t^b*v,by positivity,by positivity,fun i => ?_⟩
  rw [pow_mul]
  constructor
  · apply (k i).1.trans
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (htPos _).le (h i).1 _) up.le
  · apply (pow_le_pow_left₀ (pow_nonneg (htPos _).le _) (h i).2 b).trans
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (k i).2 (by positivity)

theorem Rate.power (p : Rate x y a) (k : ℕ) : Rate x (fun i => y i ^k) (a*k) := by
  obtain ⟨u,v,up,vp,h⟩ := p
  refine ⟨u^k,v^k,by positivity,by positivity,fun i => ?_⟩
  rw [htPow,pow_mul,← mul_pow,← mul_pow]
  exact ⟨pow_le_pow_left₀ (htPos _).le (h i).1 _,pow_le_pow_left₀
    (pow_nonneg (htPos _).le _) (h i).2 _⟩

theorem Rate.le (inj : Function.Injective x) (p : Rate x y a) (q : Rate x z b)
    {c : ℚ} (cp : 0 < c) (ineq : ∀ i, ht (y i) ≤ c * ht (z i)) : a ≤ b := by
  by_contra! h
  obtain ⟨_,t,_,tp,f⟩ := p
  obtain ⟨u,_,up,_,g⟩ := q
  have bound (i : ℕ) : ht (x i) ≤ t*(c*u) := by
    apply le_of_mul_le_mul_right _ (pow_pos (htPos (x i)) b)
    rw [mul_comm (ht (x i)),← pow_succ]
    apply (pow_le_pow_right₀ (htOne _) h).trans
    apply (f i).2.trans
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ineq i).trans
      (mul_le_mul_of_nonneg_left (g i).1 cp.le)) tp.le
  exact Set.infinite_range_of_injective inj (finiteHeights bound)

theorem Rate.unique (inj : Function.Injective x) (p : Rate x y a) (q : Rate x y b) : a = b :=
  le_antisymm (p.le inj q one_pos (by simp)) (q.le inj p one_pos (by simp))

theorem chartRate (c : Chart x z) : Rate x z 1 := by
  rcases c with rfl|⟨t,avoid,eq⟩
  · exact ⟨1,1,one_pos,one_pos,by simp⟩
  have r : Represents 1 (X-C t) x z := by
    refine ⟨isCoprime_one_left,fun i => ?_⟩
    rw [eval_one,eval_sub,eval_X,eval_C,eq,inv_mul_cancel₀ (sub_ne_zero.mpr (avoid i))]
  simpa [deg] using ofRep r

theorem polyRep (eq : ∀ i, A.eval (x i) = y i) : Represents A 1 x y :=
  ⟨isCoprime_one_right,fun i => by rw [eq,eval_one,mul_one]⟩

theorem polyRate (eq : ∀ i, A.eval (x i) = y i) : Rate x y A.natDegree := by
  simpa [deg] using ofRep (polyRep eq)

/-- The projective degree is unchanged under passage to the polynomial chart. -/
theorem sameDegree (c : Chart x z) (inj : Function.Injective x)
    (r : Represents A B x y) {M : Poly} (eq : ∀ i, M.eval (z i) = y i) :
    M.natDegree = deg A B := by
  have t := (chartRate c).comp (polyRate eq)
  rw [one_mul] at t
  exact t.unique inj (ofRep r)

/-- Pull back any represented quantity through the inverse chart and
reduce the resulting pair. This applies in particular to F. -/
theorem changeTail (c : Chart x z) (r : Represents A B x y) :
    ∃ R P : Poly, Represents R P z y := by
  rcases c with rfl|⟨a,avoid,eq⟩
  · exact ⟨A,B,r⟩
  let d := deg A B
  let u (i : ℕ) := (x i-a)^d
  have nz (i : ℕ) : u i ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (avoid _))
  have lift (M : Poly) (m : M.natDegree ≤ d) : ∃ L : Poly,
      ∀ i, L.eval (z i) = M.eval (x i)/u i := by
    obtain ⟨L,h⟩ := invert a avoid m (one_ne_zero : (1:ℚ) ≠ 0)
      (y := fun i => M.eval (x i)/u i) (by
        intro i; rw [one_mul]
        exact (div_mul_cancel₀ _ (nz i)).symm)
    exact ⟨L,fun i => by rw [eq]; exact h i⟩
  obtain ⟨J,j⟩ := lift A (le_max_left _ _)
  obtain ⟨L,l⟩ := lift B (le_max_right _ _)
  have ln (i : ℕ) : L.eval (z i) ≠ 0 := by rw [l]; exact div_ne_zero (regular r _) (nz _)
  obtain ⟨P,R,V,rel,vp,vr⟩ := UniqueFactorizationMonoid.exists_reduced_factors _
    (show L ≠ 0 from fun e => ln 0 (by simp [e])) J
  refine ⟨R,P,rel.symm.isCoprime,fun i => ?_⟩
  have vn : V.eval (z i) ≠ 0 := fun e => ln i (by rw [← vp,eval_mul,e,zero_mul])
  apply mul_left_cancel₀ vn
  rw [mul_left_comm (V.eval _),← eval_mul,← eval_mul,vr,vp,j,l,r.2,mul_div_assoc]

theorem phaseSpacing {n : ℕ → ℕ} {r : ℕ → ℚ} (g : Greedy n r) (inj : Function.Injective x)
    (j : ℕ → ℕ) (p : Rate x (fun i => (n (j i):ℚ)) a)
    (q : Rate x (fun i => (n (j i+1):ℚ)) b) : 3*a ≤ 2*b := by
  rw [mul_comm 3,mul_comm 2]
  apply (p.power 3).le inj (q.power 2) (by norm_num : (0:ℚ) < 8)
  intro i
  simp only [htPow,htNat (g.pos _)]
  exact (spacing g.np g.rp g.cut g.step (j i)).2.le

end
end SqRates
#print axioms SqRates.ofRep
#print axioms SqRates.Rate.comp
#print axioms SqRates.Rate.power
#print axioms SqRates.Rate.le
#print axioms SqRates.Rate.unique
#print axioms SqRates.chartRate
#print axioms SqRates.polyRep
#print axioms SqRates.polyRate
#print axioms SqRates.sameDegree
#print axioms SqRates.changeTail
#print axioms SqRates.phaseSpacing
