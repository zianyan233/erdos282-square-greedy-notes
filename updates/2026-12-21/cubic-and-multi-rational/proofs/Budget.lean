import Rates

/-! The projective degree budget of a whole block, including the quadratic pair case. -/
namespace SqBudget
open Polynomial SqHeight SqGap SqOrbit SqProjective SqHeights SqRates
noncomputable section

variable {x y r f : ℕ → ℚ} {n : ℕ → ℕ} {a b h : ℕ} {R P G H : Poly}

def Upper (x y : ℕ → ℚ) (d : ℕ) : Prop :=
  ∃ c : ℚ, 0 < c ∧ ∀ i, ht (y i) ≤ c*ht (x i)^d

theorem upper (rate : Rate x y a) : Upper x y a := by
  obtain ⟨c,_,cp,_,bd⟩ := rate
  exact ⟨c,cp,fun i => (bd i).1⟩

theorem lower (inj : Function.Injective x) (rate : Rate x y a) (ub : Upper x y b) :
    a ≤ b := by
  by_contra! h
  obtain ⟨_,v,_,vp,k⟩ := rate
  obtain ⟨u,up,t⟩ := ub
  have bd (i : ℕ) : ht (x i) ≤ v*u := by
    apply le_of_mul_le_mul_right _ (pow_pos (htPos (x i)) b)
    rw [mul_comm (ht (x i)),← pow_succ,mul_assoc]
    exact ((pow_le_pow_right₀ (htOne _) h).trans (k i).2).trans
      (mul_le_mul_of_nonneg_left (t i) vp.le)
  exact Set.infinite_range_of_injective inj (finiteHeights bd)

theorem step (g : Greedy n r) (j : ℕ → ℕ)
    (prev : Upper x (fun i => r (j i)) a)
    (out : Upper x (fun i => (n (j i):ℚ)) b) :
    Upper x (fun i => r (j i+1)) (a+2*b) := by
  obtain ⟨u,up,t⟩ := prev
  obtain ⟨v,vp,s⟩ := out
  refine ⟨2*u*v^2,by positivity,fun i => ?_⟩
  have hn := s i
  rw [htNat (g.pos _)] at hn
  have e := subHeight (g.pos (j i)) (r (j i))
  rw [g.step] at e
  apply e.trans
  calc
    _ ≤ 2*(u*ht (x i)^a)*(v*ht (x i)^b)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (t i) (by norm_num))
        (pow_le_pow_left₀ (by positivity) hn _) (sq_nonneg _) (by have := htPos (x i); positivity)
    _ = _ := by rw [pow_add,Nat.mul_comm 2 b,pow_mul]; ring

theorem shift (g : Greedy n r) (tail : Represents R P x f)
    (tel : ∀ i, f i - f (i+1) = ∑ j ∈ Finset.range h, 1/(n (h*i+j):ℚ)^2) :
    Rate x (fun i => r (h*i)) (deg R P) := by
  have sub (i m : ℕ) : r (h*i+m) = r (h*i) - ∑ j ∈ Finset.range m, 1/(n (h*i+j):ℚ)^2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [← Nat.add_assoc,← g.step,ih,Finset.sum_range_succ]; ring
  let c := r 0-f 0
  have e (i : ℕ) : r (h*i) = f i + c := by
    induction i with
    | zero => simp [c]
    | succ i ih => rw [Nat.mul_add,Nat.mul_one,sub,ih,← tel]; ring
  have lin : Represents (X+C c) 1 f (fun i => r (h*i)) := by
    refine ⟨isCoprime_one_right,fun i => ?_⟩
    simp only [eval_add,eval_X,eval_C,e,eval_one,mul_one]
  have t := (ofRep tail).comp (ofRep lin)
  simpa [deg] using t

theorem nextRate (r : Rate x y a) : Rate (fun i => x (i+1)) (fun i => y (i+1)) a := by
  obtain ⟨u,v,up,vp,e⟩ := r
  exact ⟨u,v,up,vp,fun i => e (i+1)⟩

/-- No restriction on the locations of the poles is needed. -/
theorem block (g : Greedy n r) (hp : 0 < h)
    (trans : Represents G H x (fun i => x (i+1))) (tail : Represents R P x f)
    (tel : ∀ i, f i - f (i+1) = ∑ j ∈ Finset.range h, 1/(n (h*i+j):ℚ)^2)
    {d : ℕ → ℕ} (out : ∀ j < h, Rate x (fun i => (n (h*i+j):ℚ)) (d j))
    (inj : Function.Injective x) :
    2*d 0 ≤ deg R P ∧ deg G H * deg R P ≤ deg R P + 2*∑ j ∈ Finset.range h, d j := by
  have t := shift g tail tel
  have ub (m : ℕ) (hm : m ≤ h) :
      Upper x (fun i => r (h*i+m)) (deg R P+2*∑ j ∈ Finset.range m, d j) := by
    induction m with
    | zero => simpa using upper t
    | succ m ih =>
      rw [Finset.sum_range_succ,Nat.mul_add,← Nat.add_assoc]
      exact step g (fun i => h*i+m) (ih (by omega)) (upper (out m hm))
  constructor
  · rw [mul_comm]
    apply ((out 0 hp).power 2).le inj t (by norm_num : (0:ℚ) < 4)
    intro i
    simp only [Nat.add_zero,htPow,htNat (g.pos _)]
    exact g.root _
  have fin := (ofRep trans).comp (nextRate t)
  simp only [Nat.mul_add,Nat.mul_one] at fin
  exact lower inj fin (ub h le_rfl)

theorem two (g : Greedy n r)
    (trans : Represents G H x (fun i => x (i+1)))
    {A B E J : Poly} (left : Represents A B x (fun i => (n (2*i):ℚ)))
    (right : Represents E J x (fun i => (n (2*i+1):ℚ))) (tail : Represents R P x f)
    (tel : ∀ i, f i - f (i+1) = 1/(n (2*i):ℚ)^2 + 1/(n (2*i+1):ℚ)^2) :
    deg G H = 3 ∧ 3*deg A B ≤ 2*deg E J ∧ deg E J ≤ 2*deg A B ∧
      2*deg A B ≤ deg R P ∧ deg R P ≤ deg A B + deg E J := by
  have eq (i : ℕ) : f i-f (i+1) = ∑ j ∈ Finset.range 2, 1/(n (2*i+j):ℚ)^2 := by
    simp [Finset.sum_range_succ,tel]
  have out : SqMulti.Emits x n 2 := by
    intro j hj
    interval_cases j
    · exact ⟨A,B,left⟩
    exact ⟨E,J,right⟩
  have ix := injective left (SqMulti.phase g (by decide : 0 < 2) 0)
  have dg := (SqMulti.two g trans out tail eq).1
  let d (i : ℕ) := if i = 0 then deg A B else deg E J
  have rates : ∀ j < 2, Rate x (fun i => (n (2*i+j):ℚ)) (d j) := by
    intro j hj
    interval_cases j
    · exact ofRep left
    exact ofRep right
  obtain ⟨lo,hi⟩ := block g (by decide : 0 < 2) trans tail eq rates ix
  change 2*deg A B ≤ deg R P at lo
  rw [dg,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hi
  change 3*deg R P ≤ deg R P + 2*(deg A B+deg E J) at hi
  have first := phaseSpacing g ix (fun i => 2*i) (ofRep left) (ofRep right)
  have next : Rate x (fun i => (n (2*i+1+1):ℚ)) (deg G H*deg A B) := by
    have t := (ofRep trans).comp (nextRate (ofRep left))
    simp only [Nat.mul_add,Nat.mul_one] at t
    exact t
  have last := phaseSpacing g ix (fun i => 2*i+1) (ofRep right) next
  rw [dg] at last
  exact ⟨dg,first,by omega,lo,by omega⟩

end
end SqBudget
#print axioms SqBudget.upper
#print axioms SqBudget.lower
#print axioms SqBudget.step
#print axioms SqBudget.shift
#print axioms SqBudget.nextRate
#print axioms SqBudget.block
#print axioms SqBudget.two
