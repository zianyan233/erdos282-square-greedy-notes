import Multi

/-! Real splitting and explicit power-map conjugacy in the quadratic case. -/
namespace SqSplit
open Polynomial SqHeight SqProjective SqCharts
noncomputable section
variable {Q G H : Poly} {x : ℕ → ℚ}

theorem positiveDiscriminant (inj : Function.Injective x) (ir : Irreducible Q)
    (dq : Q.natDegree = 2) (sm : BoundedForm x Q 2) {a b c : ℚ} (an : a ≠ 0)
    (form : ∀ t : ℚ, Q.eval t = a*t^2+b*t+c) : 0 < b^2-4*a*c := by
  by_contra! bad
  have pos : 0 < 4*a*c-b^2 := by
    have ne : b^2 ≠ 4*a*c := by
      intro h
      apply ir.not_isRoot_of_natDegree_ne_one (by omega) (x := -b/(2*a))
      rw [IsRoot,form]
      field_simp
      linear_combination -h
    exact sub_pos.mpr (lt_of_le_of_ne (by linarith) ne)
  obtain ⟨B,hB,bound⟩ := sm.bound
  have s : BoundedForm x 1 2 := by
    refine ⟨by simp,by simp,4*|a| * B/(4*a*c-b^2),by positivity,fun i => ?_⟩
    have ht := mul_le_mul_of_nonneg_left (bound i) (show 0 ≤ 4*|a| by positivity)
    have hi : 4*a*value Q 2 (x i) ≤ 4*|a| * B :=
      (le_abs_self _).trans (by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℚ) < 4)]; exact ht)
    unfold value at hi ⊢
    rw [eval_one,mul_one,abs_of_nonneg (sq_nonneg _),le_div_iff₀ pos]
    rw [form] at hi
    linear_combination hi + sq_nonneg (((x i).den:ℚ)*(2*a*x i+b))
  have := SqProjective.infinity inj s (by simp) sm
  omega

/-- The exceptional quadratic has two distinct real roots. -/
theorem split (inj : Function.Injective x) (ir : Irreducible Q) (dq : Q.natDegree = 2)
    (sm : BoundedForm x Q 2) :
    ∃ a b k : ℝ, a ≠ b ∧ k ≠ 0 ∧ ∀ t : ℝ, aeval t Q = k*(t-a)*(t-b) := by
  let A := Q.coeff 2
  let B := Q.coeff 1
  let D := Q.coeff 0
  have an : A ≠ 0 := by unfold A; rw [← dq,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr ir.ne_zero
  have form : Q = C D + C B*X + C A*X^2 := by
    conv_lhs => rw [Q.as_sum_range_C_mul_X_pow,dq]
    simp [Finset.sum_range_succ,A,B,D]
  have pos := positiveDiscriminant (b := B) (c := D) inj ir dq sm an (by
    intro t
    conv_lhs => rw [form,eval_add,eval_add,eval_mul,eval_mul,eval_pow,eval_X,eval_C,eval_C,eval_C]
    ring)
  let f := algebraMap ℚ ℝ
  have ar : f A ≠ 0 := by rw [← map_zero f]; exact f.injective.ne an
  have pr : 0 < (f B)^2-4*f A*f D := by
    change 0 < (B:ℝ)^2-4*A*D
    exact_mod_cast pos
  let s := Real.sqrt ((f B)^2-4*f A*f D)
  have sp : 0 < s := Real.sqrt_pos.mpr pr
  have sq : s^2 = (f B)^2-4*f A*f D := Real.sq_sqrt pr.le
  refine ⟨(-f B+s)/(2*f A),(-f B-s)/(2*f A),f A,?_,ar,fun t => ?_⟩
  · intro h
    have := (div_left_inj' (by positivity : 2*f A ≠ 0)).mp h
    linarith
  conv_lhs => rw [form,map_add,map_add,map_mul,map_mul,map_pow,aeval_X,aeval_C,aeval_C,aeval_C]
  change f D + f B*t + f A*t^2 = _
  field_simp
  linear_combination sq

/-- A polynomial of degree at most d taking the whole fiber at a must
be a scalar multiple of the corresponding linear power. -/
theorem fiber {M N : ℝ[X]} {a b c : ℝ} {d : ℕ} (cn : c ≠ 0)
    (de : M.natDegree ≤ d)
    (eq : M*N = C c*((X-C a)*(X-C b))^d) (hn : N.eval a ≠ 0) :
    ∃ r s : ℝ, r ≠ 0 ∧ s ≠ 0 ∧ M = C r*(X-C a)^d ∧ N = C s*(X-C b)^d := by
  have nn : M ≠ 0 := by
    intro h
    have nz := mul_ne_zero (C_ne_zero.mpr cn)
      (pow_ne_zero d (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)))
    exact nz (by rw [← eq,h,zero_mul])
  have p : (X-C a)^d ∣ M*N := by
    rw [eq,mul_pow]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨T,hT⟩ := (prime_X_sub_C a).pow_dvd_of_dvd_mul_right d (mt dvd_iff_isRoot.mp hn) p
  have tn : T ≠ 0 := fun e => nn (by rw [hT,e,mul_zero])
  rw [hT,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) tn,natDegree_pow,
    natDegree_X_sub_C,mul_one] at de
  have te := eq_C_of_natDegree_eq_zero (by omega : T.natDegree = 0)
  have rn : T.coeff 0 ≠ 0 := fun h => tn (by rw [te,h,C_0])
  have m : M = C (T.coeff 0)*(X-C a)^d := by rw [hT,mul_comm]; exact congrArg (fun V => V*(X-C a)^d) te
  refine ⟨T.coeff 0,c/T.coeff 0,rn,div_ne_zero cn rn,m,?_⟩
  apply mul_left_cancel₀ nn
  rw [eq,mul_pow,m]
  have t : C (T.coeff 0) * C (c/T.coeff 0) = C c := by rw [← map_mul,mul_div_cancel₀ _ rn]
  linear_combination -(X-C a)^d*(X-C b)^d*t

/-- The coordinate (t-a)/(t-b) makes the transition a scalar times
a power or reciprocal power. The polynomial identities include infinity. -/
def PowerPair (G H : Poly) (a b : ℝ) : Prop :=
  let f := algebraMap ℚ ℝ
  (∃ r s : ℝ, r ≠ 0 ∧ s ≠ 0 ∧
    G.map f-C a*H.map f = C r*(X-C a)^deg G H ∧
    G.map f-C b*H.map f = C s*(X-C b)^deg G H) ∨
  ∃ r s : ℝ, r ≠ 0 ∧ s ≠ 0 ∧
    G.map f-C a*H.map f = C r*(X-C b)^deg G H ∧
    G.map f-C b*H.map f = C s*(X-C a)^deg G H

theorem power (inj : Function.Injective x) (trans : Represents G H x (fun i => x (i+1)))
    {a b k : ℝ} (ab : a ≠ b) (kn : k ≠ 0)
    (q : ∀ t : ℝ, aeval t Q = k*(t-a)*(t-b))
    {c : ℚ} (cn : c ≠ 0)
    (inv : ∀ t y : ℝ, aeval t G = y * aeval t H →
      aeval t H^2 * aeval y Q = algebraMap ℚ ℝ c * aeval t Q ^ deg G H) :
    PowerPair G H a b := by
  let f := algebraMap ℚ ℝ
  let M (r : ℝ) := G.map f-C r*H.map f
  let w := f c*k^deg G H/k
  have wn : w ≠ 0 := div_ne_zero (mul_ne_zero (by rw [← map_zero f]; exact f.injective.ne cn)
    (pow_ne_zero _ kn)) kn
  have eq : M a * M b = C w*((X-C a)*(X-C b))^deg G H := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (f.injective.comp inj)).mono
    rintro _ ⟨i,rfl⟩
    let t := f (x i)
    let y := f (x (i+1))
    have link : aeval t G = y * aeval t H := by
      have e : ∀ P : Poly, aeval t P = f (P.eval (x i)) := fun _ => eval₂_at_apply f (x i)
      rw [e,e,trans.2,map_mul]
    have j := inv t y link
    rw [q,q,mul_assoc k (t-a),mul_pow] at j
    change (M a*M b).eval t = (C w*((X-C a)*(X-C b))^deg G H).eval t
    unfold M f
    simp only [eval_mul,eval_sub,eval_C,eval_pow,eval_X,eval_map_algebraMap,link]
    apply mul_left_cancel₀ kn
    have cw : k*w = f c*k^deg G H := mul_div_cancel₀ _ kn
    change aeval t H^2*(k*(y-a)*(y-b)) = f c*(k^deg G H*((t-a)*(t-b))^deg G H) at j
    linear_combination j - ((t-a)*(t-b))^deg G H*cw
  have de (r : ℝ) : (M r).natDegree ≤ deg G H := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_map]
    exact max_le_max le_rfl ((natDegree_C_mul_le _ _).trans_eq (natDegree_map f))
  by_cases v : (M b).eval a ≠ 0
  · exact Or.inl (fiber wn (de a) eq v)
  push Not at v
  have u : (M a).eval a ≠ 0 := by
    intro h
    unfold M at h v
    simp only [eval_sub,eval_mul,eval_C] at h v
    have ha : (H.map f).eval a = 0 := by
      apply (mul_eq_zero.mp (show (a-b)*(H.map f).eval a = 0 by linear_combination v-h)).resolve_left
      exact sub_ne_zero.mpr ab
    have ga : (G.map f).eval a = 0 := by rw [ha] at h; simpa using h
    have co : IsCoprime (G.map f) (H.map f) := trans.1.map (mapRingHom f)
    obtain ⟨A,B,e⟩ := co
    have j := congrArg (eval a) e
    simp [ga,ha] at j
  rw [mul_comm (M a)] at eq
  obtain ⟨r,s,rn,sn,l,t⟩ := fiber wn (de b) eq u
  exact Or.inr ⟨s,r,sn,rn,t,l⟩

def RealPair (x : ℕ → ℚ) (G H : Poly) : Prop :=
  ∃ Q : Poly, Irreducible Q ∧ Q.natDegree = 2 ∧ BoundedForm x Q 2 ∧
    Q^(deg G H-1) ∣ wronskian H G ∧
    (∃ a b k : ℝ, a ≠ b ∧ k ≠ 0 ∧ (∀ t : ℝ, aeval t Q = k*(t-a)*(t-b)) ∧ PowerPair G H a b) ∧
    ∀ (A B : Poly) (n : ℕ → ℤ), Represents A B x (fun i => (n i:ℚ)) →
      ∃ m : ℕ, ∃ c : ℚ, c ≠ 0 ∧ deg A B = 2*m ∧ B = C c * Q^m

theorem realPair (inj : Function.Injective x) (trans : Represents G H x (fun i => x (i+1)))
    (pair : PairModel x G H) : RealPair x G H := by
  obtain ⟨Q,ir,dq,sm,w,⟨c,cn,inv⟩,all⟩ := pair
  obtain ⟨a,b,k,ab,kn,q⟩ := split inj ir dq sm
  exact ⟨Q,ir,dq,sm,w,⟨a,b,k,ab,kn,q,power inj trans ab kn q cn (inv ℝ)⟩,all⟩

/-- All block lengths, allowing finite poles and repeated output poles. -/
theorem telescope {n : ℕ → ℕ} {r f : ℕ → ℚ} {h : ℕ} {R P : Poly}
    (g : SqHeights.Greedy n r) (hp : 0 < h)
    (trans : Represents G H x (fun i => x (i+1))) (out : SqMulti.Emits x n h)
    (tail : Represents R P x f)
    (tel : ∀ i, f i - f (i+1) = ∑ j ∈ Finset.range h, 1/(n (h*i+j):ℚ)^2) :
    3^h ≤ deg G H * 2^h ∧ deg G H < 2^h ∧ (PolynomialModel x ∨ RealPair x G H) := by
  obtain ⟨lo,hi,m⟩ := SqMulti.telescope g hp trans out tail tel
  obtain ⟨A,B,rep⟩ := out 0 hp
  exact ⟨lo,hi,m.imp_right (realPair (SqOrbit.injective rep (SqMulti.phase g hp 0)) trans)⟩

end
end SqSplit
#print axioms SqSplit.positiveDiscriminant
#print axioms SqSplit.split
#print axioms SqSplit.fiber
#print axioms SqSplit.power
#print axioms SqSplit.realPair
#print axioms SqSplit.telescope
