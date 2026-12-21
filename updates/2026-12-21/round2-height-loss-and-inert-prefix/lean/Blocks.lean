import Four

/-! Actual rational tails at every phase of a rationally generated root word. -/
namespace SqBlocks
open Polynomial SqHeight SqOrbit SqProjective SqPull SqRecover SqFour Filter
noncomputable section

def Form (x y : ℕ → ℚ) : Prop := ∃ A B : Poly, Represents A B x y

variable {x y z r : ℕ → ℚ} {n : ℕ → ℕ} {G H : Poly} {h : ℕ}

theorem reduce {A B : Poly} (bn : ∀ i, B.eval (x i) ≠ 0)
    (eq : ∀ i, A.eval (x i) = y i*B.eval (x i)) : Form x y := by
  obtain ⟨S,R,T,rel,ps,qr⟩ := UniqueFactorizationMonoid.exists_reduced_factors _
    (show B ≠ 0 from fun e => bn 0 (by simp [e])) A
  refine ⟨R,S,rel.symm.isCoprime,fun i => ?_⟩
  have tn : T.eval (x i) ≠ 0 := fun e => bn i (by rw [← ps,eval_mul,e,zero_mul])
  apply mul_left_cancel₀ tn
  rw [mul_left_comm (T.eval _),← eval_mul,← eval_mul,ps,qr,eq]

theorem Form.comp (s : Form x y) (t : Form y z) : Form x z := by
  obtain ⟨G,H,g⟩ := s
  obtain ⟨A,B,o⟩ := t
  have lift (P : Poly) (p : P.natDegree ≤ deg A B) :
      ∃ J : Poly, ∀ i, J.eval (x i) = H.eval (x i)^deg A B*P.eval (y i) := by
    obtain ⟨J,_,q⟩ := liftExists G H p
    refine ⟨J,fun i => ?_⟩
    simpa only [coe_aeval_eq_eval] using (q.finite ℚ (x i) (y i)
      (by simpa only [coe_aeval_eq_eval] using g.2 i)).1
  obtain ⟨J,a⟩ := lift A (le_max_left _ _)
  obtain ⟨L,b⟩ := lift B (le_max_right _ _)
  apply reduce (A := J) (B := L)
  · intro i
    rw [b]; exact mul_ne_zero (pow_ne_zero _ (regular g _)) (regular o _)
  intro i
  rw [a,b,o.2,mul_left_comm]

theorem Form.addUnit (s : Form x y) (t : Form x z) (nz : ∀ i, z i ≠ 0) :
    Form x (fun i => y i+1/(z i)^2) := by
  obtain ⟨A,B,ab⟩ := s
  obtain ⟨P,Q,pq⟩ := t
  apply reduce (A := A*P^2+B*Q^2) (B := B*P^2)
  · intro i
    rw [eval_mul,eval_pow,pq.2]
    exact mul_ne_zero (regular ab i) (pow_ne_zero _ (mul_ne_zero (nz _) (regular pq _)))
  intro i
  rw [eval_add,eval_mul,eval_mul,eval_pow,eval_pow,eval_mul,eval_pow,pq.2,ab.2]
  field_simp [nz i]

theorem Form.shift (s : Form x (fun i => x (i+1))) (t : Form x y) (k : ℕ) :
    Form x (fun i => y (i+k)) := by
  induction k with
  | zero => exact t
  | succ k ih =>
    have e : (fun i => y (i+k.succ)) = (fun i => y (i+1+k)) :=
      funext fun i => congrArg y (by omega)
    rw [e]
    obtain ⟨A,B,ab⟩ := ih
    exact s.comp ⟨A,B,ab.1,fun i => ab.2 (i+1)⟩

theorem outputs (hp : 0 < h) (tr : Represents G H x (fun i => x (i+1)))
    (out : SqMulti.Emits x n h) (k : ℕ) :
    Form x (fun i => (n (h*i+k):ℚ)) := by
  have t : Form x (fun i => (n (h*i+k%h):ℚ)) := out _ (Nat.mod_lt _ hp)
  have e : (fun i => (n (h*(i+k/h)+k%h):ℚ)) = (fun i => (n (h*i+k):ℚ)) := by
    funext i
    rw [Nat.mul_add,Nat.add_assoc,Nat.div_add_mod]
  rw [← e]
  exact Form.shift ⟨G,H,tr⟩ t _

theorem rewind (g : Run n r) (hp : 0 < h) (tr : Represents G H x (fun i => x (i+1)))
    (out : SqMulti.Emits x n h) (j k : ℕ)
    (later : Form x (fun i => r (h*i+j+k))) : Form x (fun i => r (h*i+j)) := by
  induction k with
  | zero => exact later
  | succ k ih =>
    apply ih
    have a : Form x (fun i => (n (h*i+j+k):ℚ)) := by
      simpa only [Nat.add_assoc] using outputs hp tr out (j+k)
    have t := later.addUnit a (fun i => Nat.cast_ne_zero.mpr (g.np _).ne')
    have e : (fun i => r (h*i+j+k.succ)+1/(n (h*i+j+k):ℚ)^2) =
        (fun i => r (h*i+j+k)) := by
      funext i
      rw [Nat.add_succ,← g.step,sub_add_cancel]
    rwa [e] at t

/-- No formula for the remainders, even on a subsequence, is an input.
The conclusion includes the finitely many early samples lost in reconstruction. -/
theorem automatic (g : Run n r) (hp : 0 < h) (tr : Represents G H x (fun i => x (i+1)))
    (out : SqMulti.Emits x n h) (j : ℕ) : Form x (fun i => r (h*i+j)) := by
  obtain ⟨A,B,first⟩ := outputs hp tr out j
  have inc : StrictMono (fun i => h*i+j) :=
    fun _ _ l => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left l hp) _
  obtain ⟨R,S,⟨cop,ev⟩,_⟩ := recoverFour g inc first
    (fun k _ => by simpa only [Nat.add_assoc,Form] using outputs hp tr out (j+k))
  obtain ⟨k,hk⟩ := eventually_atTop.mp ev
  have id : Form x x := ⟨X,1,isCoprime_one_right,by simp⟩
  have shifted := Form.shift ⟨G,H,tr⟩ id k
  apply rewind g hp tr out j (h*k)
  apply shifted.comp
  refine ⟨R,S,cop,fun i => ?_⟩
  simpa only [Nat.mul_add,show h*i+h*k+j=h*i+j+h*k by omega] using
    hk (i+k) (by omega)

theorem telescope (g : Run n r) (h i : ℕ) :
    r (h*i)-r (h*(i+1)) = ∑ k ∈ Finset.range h, 1/(n (h*i+k):ℚ)^2 := by
  have aux (k : ℕ) : r (h*i)-r (h*i+k) = ∑ j ∈ Finset.range k, 1/(n (h*i+j):ℚ)^2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.add_succ,← g.step,Finset.sum_range_succ,← ih]; ring
  rw [Nat.mul_add,Nat.mul_one,aux]

/-- The full rational-block alternative is now necessary on the output
data alone, even for a parameter approaching quadratic irrational poles. -/
theorem classifyOutputs (g : SqHeights.Greedy n r) (hp : 0 < h)
    (tr : Represents G H x (fun i => x (i+1))) (out : SqMulti.Emits x n h) :
    ∃ R S : Poly, Represents R S x (fun i => r (h*i)) ∧
      3^h ≤ deg G H * 2^h ∧ deg G H < 2^h ∧
      (SqReduction.PolynomialBlock x (fun i => r (h*i)) n h (deg G H) (deg R S) ∨
        SqSplit.RealPair x G H) := by
  obtain ⟨R,S,t⟩ := automatic (ordinary g) hp tr out 0
  exact ⟨R,S,t,SqReduction.classification g hp tr out t (telescope (ordinary g) h)⟩

end
end SqBlocks
