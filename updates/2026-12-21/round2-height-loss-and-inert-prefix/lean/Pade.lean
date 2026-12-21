import Sources

/-! A homogeneous Padé relation using a bounded denominator form as modulus. -/
namespace SqPade
open Polynomial SqHeight SqOrbit SqProjective Filter
noncomputable section

abbrev Box (m : ℕ) := ↥(degreeLT ℚ (m+1))

theorem dim (m : ℕ) : Module.finrank ℚ (Box m) = m+1 := by
  rw [(degreeLTEquiv ℚ (m+1)).finrank_eq, Module.finrank_pi, Fintype.card_fin]

theorem small {m : ℕ} (p : Box m) : p.val.natDegree ≤ m := by
  by_cases nz : p.val = 0
  · simp [nz]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt nz).mpr
    (mem_degreeLT.mp p.property))

theorem boxMem {M : Poly} {m : ℕ} (h : M.natDegree ≤ m) :
    M ∈ degreeLT ℚ (m+1) := by
  by_cases nz : M = 0
  · simp [nz]
  exact mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt nz).mp (Nat.lt_succ_of_le h))

/-- There are two more unknowns than constraints. The weights, including
any missing terms at infinity, matter here. -/
theorem relation {m l : ℕ} {U V W : Poly}
    (u : U.natDegree ≤ m+l) (v : V.natDegree ≤ m+l)
    (w : W.natDegree ≤ m+m) (wn : W ≠ 0) :
    ∃ P Q Z : Poly, P.natDegree ≤ m ∧ Q.natDegree ≤ m ∧ Z.natDegree ≤ l ∧
      (P ≠ 0 ∨ Q ≠ 0) ∧ P*U + Q*V = W*Z := by
  let T : (Box m × Box m × Box l) →ₗ[ℚ] Box (m+m+l) :=
    { toFun := fun p => ⟨p.1.val*U + p.2.1.val*V - W*p.2.2.val, by
        apply boxMem
        apply (natDegree_sub_le _ _).trans
        refine max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_)
          (natDegree_mul_le.trans ?_))) (natDegree_mul_le.trans ?_)
        · have := small p.1; omega
        · have := small p.2.1; omega
        · have := small p.2.2; omega⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
        ring
      map_smul' := by
        intro c a
        apply Subtype.ext
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply,
          Polynomial.smul_eq_C_mul]
        ring }
  have fd (j : ℕ) : FiniteDimensional ℚ (Box j) :=
    FiniteDimensional.of_injective (degreeLTEquiv ℚ (j+1)).toLinearMap
      (degreeLTEquiv ℚ (j+1)).injective
  let :=  fd m
  let :=  fd l
  let :=  fd (m+m+l)
  have dl : Module.finrank ℚ (Box (m+m+l)) < Module.finrank ℚ (Box m × Box m × Box l) := by
    rw [Module.finrank_prod,Module.finrank_prod,dim,dim,dim]
    omega
  obtain ⟨p,hp,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T) dl)
  have eq := congrArg Subtype.val (LinearMap.mem_ker.mp hp)
  change p.1.val*U + p.2.1.val*V - W*p.2.2.val = 0 at eq
  refine ⟨_,_,_,small p.1,small p.2.1,small p.2.2,?_,sub_eq_zero.mp eq⟩
  by_contra! bad
  have z := (mul_eq_zero.mp (show W*p.2.2.val = 0 by
    rw [← sub_eq_zero.mp eq,bad.1,bad.2]; ring)).resolve_left wn
  exact ne (Prod.ext (Subtype.ext bad.1) (Prod.ext (Subtype.ext bad.2) (Subtype.ext z)))

theorem mulValue (P Q : Poly) (a b : ℕ) (t : ℚ) :
    value (P*Q) (a+b) t = value P a t * value Q b t := by
  unfold value
  rw [eval_mul, pow_add]; ring

theorem gridLower {P : Poly} {d : ℕ} (p : P.natDegree ≤ d) :
    ∃ c : ℚ, 0 < c ∧ ∀ t : ℚ, P.eval t ≠ 0 → 1 ≤ c * |value P d t| := by
  obtain ⟨L,lp,_,_,h⟩ := control p
  refine ⟨L,by positivity,fun t nz => ?_⟩
  obtain ⟨z,hz⟩ := (h t).1
  have ne : z ≠ 0 := by
    intro e
    rw [e,Int.cast_zero] at hz
    have := t.den_pos
    exact absurd hz (by positivity)
  have lo : (1:ℚ) ≤ |(z:ℚ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |z| from Int.add_one_le_of_lt (abs_pos.mpr ne))
  rw [← hz,abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℚ) ≤ L)] at lo
  exact lo

variable {x y : ℕ → ℚ} {m l : ℕ} {A B : Poly}

def Large (x : ℕ → ℚ) (P : Poly) (d : ℕ) : Prop :=
  ∃ c : ℚ, 0 < c ∧ ∀ i, ht (x i)^d ≤ c * |value P d (x i)|

theorem largeOutput {n : ℕ → ℕ} (np : ∀ i, 0 < n i)
    (rep : Represents A B x (fun i => (n i:ℚ))) : Large x A (deg A B) := by
  obtain ⟨c,cp,g⟩ := gridLower (P := B) (le_max_right A.natDegree B.natDegree)
  obtain ⟨_,d,_,dp,h⟩ := bounds rep
  refine ⟨d*c,by positivity,fun i => ?_⟩
  have e : value A (deg A B) (x i) = (n i:ℚ) * value B (deg A B) (x i) := by
    unfold value; rw [rep.2]; ring
  have s := (h i).2
  rw [htNat (np _)] at s
  rw [e,abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℚ) ≤ n i)]
  exact s.trans ((le_mul_of_one_le_right (by positivity : (0:ℚ) ≤ d*n i)
    (g _ (regular rep i))).trans_eq (by ring))

theorem Large.mul (a : Large x A m) (b : Large x B l) : Large x (A*B) (m+l) := by
  obtain ⟨c,cp,k⟩ := a
  obtain ⟨d,dp,h⟩ := b
  refine ⟨c*d,by positivity,fun i => ?_⟩
  rw [pow_add,mulValue,abs_mul]
  have := htPos (x i)
  exact (mul_le_mul (k i) (h i) (by positivity) (by positivity)).trans_eq (by ring)

theorem Large.pow (a : Large x A m) (j : ℕ) : Large x (A^j) (j*m) := by
  obtain ⟨c,cp,k⟩ := a
  refine ⟨c^j,by positivity,fun i => ?_⟩
  unfold value
  rw [Nat.mul_comm j m,pow_mul,eval_pow,pow_mul,← mul_pow,abs_pow,← mul_pow]
  exact pow_le_pow_left₀ (pow_nonneg (htPos _).le _) (k i) _

/-- The homogeneous denominator is kept at full size even if the
denominator of the reduced sum is much smaller. -/
def SumForm (x y : ℕ → ℚ) (d : ℕ) : Prop :=
  ∃ U V : Poly, U.natDegree ≤ d ∧ V.natDegree ≤ d ∧ Large x V d ∧
    ∀ i, U.eval (x i) = y i * V.eval (x i)

theorem SumForm.add {z : ℕ → ℚ} (a : SumForm x y m) (b : SumForm x z l) :
    SumForm x (fun i => y i + z i) (m+l) := by
  obtain ⟨U,V,u,v,t,k⟩ := a
  obtain ⟨R,S,r,s,g,j⟩ := b
  refine ⟨U*S+V*R,V*S,(natDegree_add_le _ _).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add u s)) (natDegree_mul_le.trans (Nat.add_le_add v r))),
    natDegree_mul_le.trans (Nat.add_le_add v s),t.mul g,fun i => ?_⟩
  rw [eval_add,eval_mul,eval_mul,eval_mul,k,j]; ring

theorem unitForm {n : ℕ → ℕ} (np : ∀ i, 0 < n i)
    (rep : Represents A B x (fun i => (n i:ℚ))) :
    SumForm x (fun i => 1/(n i:ℚ)^2) (2*deg A B) := by
  refine ⟨B^2,A^2,?_,?_,(largeOutput np rep).pow 2,fun i => ?_⟩
  · rw [natDegree_pow]; exact Nat.mul_le_mul_left _ (le_max_right _ _)
  · rw [natDegree_pow]; exact Nat.mul_le_mul_left _ (le_max_left _ _)
  rw [eval_pow,eval_pow,rep.2]
  have := np i
  field_simp

end
end SqPade
