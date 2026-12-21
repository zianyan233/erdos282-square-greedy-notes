import Pull
import Adjacent

/-!
# Rational orbits with arbitrarily many integral outputs
The chart applies simultaneously to every integral output, without
specifying the size or the order of the block.
-/
namespace SqCharts
open Polynomial SqHeight SqOrbit SqProjective SqPull
noncomputable section

variable {x y z : ℕ → ℚ} {A B P Q G H : Poly} {a : ℚ} {d : ℕ}

def On (z y : ℕ → ℚ) : Prop := ∃ P : Poly, ∀ i, P.eval (z i) = y i

def Chart (x z : ℕ → ℚ) : Prop :=
  z = x ∨ ∃ a : ℚ, (∀ i, x i ≠ a) ∧ ∀ i, z i = (x i-a)⁻¹

def PolynomialModel (x : ℕ → ℚ) : Prop :=
  ∃ z : ℕ → ℚ, Chart x z ∧ Function.Injective z ∧ On z (fun i => z (i+1)) ∧
    ∀ (A B : Poly) (n : ℕ → ℤ), Represents A B x (fun i => (n i:ℚ)) →
      On z (fun i => (n i:ℚ))

theorem constant (r : ∀ i, A.eval (x i) = y i * B.eval (x i))
    (nz : ∀ i, B.eval (x i) ≠ 0) (b : B.natDegree = 0) : On x y := by
  have bc := eq_C_of_natDegree_eq_zero b
  have bn : B.coeff 0 ≠ 0 := by
    have h := nz 0
    conv at h => lhs; rw [bc,eval_C]
    exact h
  refine ⟨C (B.coeff 0)⁻¹ * A,fun i => ?_⟩
  rw [eval_mul,eval_C,r]
  have e : B.eval (x i) = B.coeff 0 := by conv_lhs => rw [bc,eval_C]
  rw [e,mul_left_comm,inv_mul_cancel₀ bn,mul_one]

theorem polynomialAtInfinity (inj : Function.Injective x)
    (trans : Represents G H x (fun i => x (i+1))) (s : BoundedForm x P d)
    (lt : P.natDegree < d) : H.natDegree = 0 ∧ PolynomialModel x := by
  have one : BoundedForm x 1 1 := by
    have h : BoundedForm x (1*P) (1+(d-1)) := by rw [one_mul,show 1+(d-1) = d by omega]; exact s
    exact h.factor (by simp) (by omega)
  have l : PullbackData 1 1 G H H 0 := by
    refine ⟨by simp [deg],?_,?_,?_⟩
    · intro K _ _ t u _; simp
    · intro K _ _ t hz; simp [hz,coeff_one]
    · simp; ring
  have bh : H.natDegree = 0 := infinity inj s lt (pullSmall trans one l)
  refine ⟨bh,x,Or.inl rfl,inj,constant trans.2 (regular trans) bh,?_⟩
  intro A B n out
  exact constant out.2 (regular out) (infinity inj s lt (smallOutput n out))

/-- Reflect the shifted numerator in the full projective degree. -/
theorem invert (a : ℚ) (avoid : ∀ i, x i ≠ a) (ha : A.natDegree ≤ d)
    {c : ℚ} (cn : c ≠ 0)
    (eq : ∀ i, A.eval (x i) = y i * (c*(x i-a)^d)) :
    On (fun i => (x i-a)⁻¹) y := by
  let M := A.comp (X+C a)
  have m : M.natDegree ≤ d := by unfold M; rw [natDegree_comp,natDegree_X_add_C,mul_one]; exact ha
  refine ⟨C c⁻¹ * reflect d M,fun i => ?_⟩
  have h := sub_ne_zero.mpr (avoid i)
  let _ := invertibleOfNonzero h
  have w := eval₂_reflect_mul_pow (RingHom.id ℚ) (x i-a) d M m
  rw [invOf_eq_inv] at w
  change (reflect d M).eval (x i-a)⁻¹ * (x i-a)^d = M.eval (x i-a) at w
  have k : M.eval (x i-a) = A.eval (x i) := by
    unfold M; rw [eval_comp,eval_add,eval_X,eval_C,sub_add_cancel]
  rw [k,eq] at w
  rw [eval_mul,eval_C]
  apply mul_right_cancel₀ (pow_ne_zero d h)
  rw [mul_assoc,w,mul_left_comm,← mul_assoc (c⁻¹),inv_mul_cancel₀ cn,one_mul]

/-- An arbitrary finite rational pole determines a single chart for
the transition and every output. -/
theorem polynomialAtFinite (inj : Function.Injective x)
    (trans : Represents G H x (fun i => x (i+1))) (s : BoundedForm x P d)
    (z : P.eval a = 0) :
    (∃ c : ℚ, c ≠ 0 ∧ G-C a*H = C c*(X-C a)^(deg G H)) ∧ PolynomialModel x := by
  have avoid (i : ℕ) : x i ≠ a := by intro h; exact s.regular i (by rw [h,z])
  obtain ⟨L,hl⟩ := dvd_iff_isRoot.mpr (show P.IsRoot a from z)
  have p := s.nz
  have b := s.degree
  rw [hl] at p b s
  rw [natDegree_mul (mul_ne_zero_iff.mp p).1 (mul_ne_zero_iff.mp p).2,natDegree_X_sub_C] at b
  have sm : BoundedForm x (X-C a) 1 := by
    have w : BoundedForm x ((X-C a)*L) (1+(d-1)) := by rw [show 1+(d-1) = d by omega]; exact s
    exact w.factor (by simp) (by omega)
  have l : PullbackData (X-C a) 1 G H (G-C a*H) H := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [one_mul]
      exact (natDegree_sub_le _ _).trans (max_le_max le_rfl (natDegree_C_mul_le _ _))
    · intro K _ _ t u e
      simp [e]
      ring
    · intro K _ _ t hz
      simp [hz]
    · simp [wronskian,derivative_mul]
      ring
  obtain ⟨c,cn,hc⟩ := invariant inj trans sm l
  let t (i : ℕ) := (x i-a)⁻¹
  have it : Function.Injective t := by
    intro i j e
    have h : x i-a = x j-a := inv_injective e
    exact inj (sub_left_inj.mp h)
  refine ⟨⟨c,cn,hc⟩,t,Or.inr ⟨a,avoid,fun _ => rfl⟩,it,?_,?_⟩
  · apply invert a avoid (le_max_right G.natDegree H.natDegree) cn
    intro i
    have j := congrArg (eval (x i)) hc
    simp only [eval_sub,eval_C,eval_mul,eval_pow,eval_X,trans.2] at j
    have ne := sub_ne_zero.mpr (avoid (i+1))
    change H.eval (x i) = (x (i+1)-a)⁻¹*_
    rw [← j,← sub_mul,inv_mul_cancel_left₀ ne]
  intro A B n out
  obtain ⟨u,un,hu⟩ := linear inj sm (a := a) (by simp) (smallOutput n out)
  apply invert a avoid (le_max_left A.natDegree B.natDegree) un
  intro i
  conv_lhs => rw [out.2,hu,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C]

theorem quadPower (inj : Function.Injective x)
    (ir : Irreducible Q) (q : Q.natDegree = 2) (sm : BoundedForm x Q Q.natDegree)
    (s : BoundedForm x B d) :
    ∃ k : ℕ, ∃ c : ℚ, c ≠ 0 ∧ d = 2*k ∧ B = C c*Q^k := by
  obtain ⟨c,cn,he⟩ := SqProjective.compare inj s sm
  rw [q] at he
  obtain ⟨m,T,ht,nt⟩ := SqAdjacent.exactOrder (by omega : 0 < Q.natDegree) s.nz
  have nz := mul_ne_zero_iff.mp (ht ▸ s.nz : Q^m*T ≠ 0)
  have dl := s.degree
  rw [ht,natDegree_mul nz.1 nz.2,natDegree_pow,q] at dl
  have du : d ≤ m*2 := by
    by_contra! h
    have v : Q^(m*2) * T^2 = Q^(m*2)*(C c * Q^(d-m*2)) := by
      rw [ht,mul_pow,← pow_mul] at he
      rw [he,mul_left_comm,← pow_add,Nat.add_sub_of_le h.le]
    have j := mul_left_cancel₀ (pow_ne_zero (m*2) ir.ne_zero) v
    apply nt
    apply ir.prime.dvd_of_dvd_pow (n := 2)
    rw [j]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have t := eq_C_of_natDegree_eq_zero (by omega : T.natDegree = 0)
  have tn : T.coeff 0 ≠ 0 := fun e => nz.2 (by rw [t,e,C_0])
  exact ⟨m,T.coeff 0,tn,by omega,ht.trans (by conv_lhs => rw [t,mul_comm])⟩

/-- The exceptional pair is one quadratic Galois orbit. -/
def PairModel (x : ℕ → ℚ) (G H : Poly) : Prop :=
  ∃ Q : Poly, Irreducible Q ∧ Q.natDegree = 2 ∧ BoundedForm x Q 2 ∧
    Q^(deg G H-1) ∣ wronskian H G ∧
    (∃ c : ℚ, c ≠ 0 ∧ ∀ (K : Type) [Field K] [Algebra ℚ K] (t y : K),
      aeval t G = y * aeval t H →
      aeval t H^2 * aeval y Q = algebraMap ℚ K c * aeval t Q ^ deg G H) ∧
    ∀ (A B : Poly) (n : ℕ → ℤ), Represents A B x (fun i => (n i:ℚ)) →
      ∃ k : ℕ, ∃ c : ℚ, c ≠ 0 ∧ deg A B = 2*k ∧ B = C c * Q^k

/-- One nonconstant integral output suffices for the dichotomy.
No greedy or telescope hypothesis is needed here. -/
theorem dichotomy (inj : Function.Injective x)
    (trans : Represents G H x (fun i => x (i+1))) (dg : 2 ≤ deg G H)
    (sm : BoundedForm x P d) (dp : 0 < d) : PolynomialModel x ∨ PairModel x G H := by
  rcases lt_or_eq_of_le sm.degree with lt|eq
  · exact Or.inl (polynomialAtInfinity inj trans sm lt).2
  have non : ¬ IsUnit P := by
    intro u
    have := natDegree_eq_zero_of_isUnit u
    omega
  obtain ⟨Q,ir,T,fac⟩ := WfDvdMonoid.exists_irreducible_factor non sm.nz
  have nz := mul_ne_zero_iff.mp (fac ▸ sm.nz : Q*T ≠ 0)
  have sf : BoundedForm x Q Q.natDegree := by
    have h : BoundedForm x (Q*T) (Q.natDegree+T.natDegree) := by
      rw [← natDegree_mul nz.1 nz.2,← fac,eq]; exact sm
    exact h.factor le_rfl le_rfl
  obtain ⟨w,le⟩ := ramification inj trans dg ir sf
  have pos : Q.natDegree ≠ 0 := fun h => ir.not_isUnit (isUnit_iff_degree_eq_zero.mpr
    (by rw [degree_eq_natDegree ir.ne_zero,h,Nat.cast_zero]))
  by_cases l : Q.natDegree = 1
  · have n : Q.coeff 1 ≠ 0 := by
      rw [← l,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr ir.ne_zero
    have z : Q.eval (-Q.coeff 0 / Q.coeff 1) = 0 := by
      conv_lhs => arg 2; rw [eq_X_add_C_of_natDegree_le_one l.le]
      rw [eval_add,eval_mul,eval_C,eval_C,eval_X,mul_div_cancel₀ _ n,neg_add_cancel]
    exact Or.inl (polynomialAtFinite inj trans sf z).2
  have q : Q.natDegree = 2 := by omega
  have sq : BoundedForm x Q 2 := q ▸ sf
  refine Or.inr ⟨Q,ir,q,sq,w,?_,fun A B n out => quadPower inj ir q sf (smallOutput n out)⟩
  obtain ⟨F,T,lift⟩ := liftExists G H sq.degree
  obtain ⟨c,cn,e⟩ := invariant inj trans sq lift
  refine ⟨c,cn,fun K _ _ t u j => ?_⟩
  rw [← (lift.finite K t u j).1,e,map_mul,aeval_C,map_pow]

end
end SqCharts
#print axioms SqCharts.constant
#print axioms SqCharts.polynomialAtInfinity
#print axioms SqCharts.invert
#print axioms SqCharts.polynomialAtFinite
#print axioms SqCharts.quadPower
#print axioms SqCharts.dichotomy
