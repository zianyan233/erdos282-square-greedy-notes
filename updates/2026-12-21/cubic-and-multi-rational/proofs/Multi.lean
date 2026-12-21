import Charts
import Heights
import Quartic

/-! Strict projective degree bounds for multi-output rational greedy orbits. -/
namespace SqMulti
open Polynomial SqHeight SqGap SqOrbit SqProjective SqPull SqHeights SqCharts
noncomputable section

variable {n : ℕ → ℕ} {r x f : ℕ → ℚ} {h : ℕ} {A B G H R P : Poly}

def Emits (x : ℕ → ℚ) (n : ℕ → ℕ) (h : ℕ) : Prop :=
  ∀ j < h, ∃ A B : Poly, Represents A B x (fun i => (n (h*i+j):ℚ))

theorem nonconstant {y : ℕ → ℚ} (out : Represents A B x y) (inc : Function.Injective y) :
    0 < deg A B := by
  by_contra! h
  unfold deg at h
  have a := eq_C_of_natDegree_eq_zero (show A.natDegree = 0 by omega)
  have b := eq_C_of_natDegree_eq_zero (show B.natDegree = 0 by omega)
  have t := out.2 0
  have u := out.2 1
  have l := regular out 0
  rw [a,b,eval_C,eval_C] at t u
  rw [b,eval_C] at l
  exact Nat.zero_ne_one (inc (mul_right_cancel₀ l (t.symm.trans u)))

theorem phase (g : Greedy n r) (hp : 0 < h) (j : ℕ) :
    Function.Injective (fun i => (n (h*i+j):ℚ)) := by
  intro i l e
  have t := g.inc.injective (Nat.cast_injective (R := ℚ) e)
  exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel t)

theorem spread (g : Greedy n r) (m : ℕ) :
    ∃ c : ℚ, 0 < c ∧ ∀ i, (n i:ℚ)^(3^m) ≤ c*(n (i+m):ℚ)^(2^m) := by
  induction m with
  | zero => exact ⟨1,one_pos,fun i => by simp⟩
  | succ m ih =>
    obtain ⟨c,cp,hc⟩ := ih
    refine ⟨c^3*8^(2^m),by positivity,fun i => ?_⟩
    have t := (spacing g.np g.rp g.cut g.step (i+m)).2
    rw [pow_succ 3,pow_succ 2,pow_mul,pow_mul]
    calc
      _ ≤ (c*(n (i+m):ℚ)^(2^m))^3 := pow_le_pow_left₀ (by positivity) (hc i) _
      _ = c^3*((n (i+m):ℚ)^3)^(2^m) := by rw [mul_pow,pow_right_comm _ (2^m)]
      _ ≤ c^3*(8*(n (i+m+1):ℚ)^2)^(2^m) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t.le _) (by positivity)
      _ = _ := by rw [mul_pow,pow_right_comm _ 2 (2^m),mul_assoc, Nat.add_assoc]

theorem lowerDegree (g : Greedy n r) (hp : 0 < h)
    (trans : Represents G H x (fun i => x (i+1))) (out : Emits x n h) :
    3^h ≤ deg G H * 2^h := by
  obtain ⟨A,B,o⟩ := out 0 hp
  obtain ⟨u,_,up,_,est⟩ := along trans o
  obtain ⟨c,cp,hc⟩ := spread g h
  by_contra! small
  obtain ⟨i,hi⟩ := exists_nat_gt (c*u^(2^h))
  have l : i ≤ h*i := Nat.le_mul_of_pos_left i hp
  have t : c*u^(2^h) < (n (h*i):ℚ) :=
    hi.trans_le (by exact_mod_cast l.trans (g.inc.id_le _))
  have e := (est i).1
  simp only [Nat.add_zero,Nat.mul_add,Nat.mul_one,htNat (g.pos _)] at e
  have one : (1:ℚ) ≤ n (h*i) := by exact_mod_cast g.pos _
  let k := deg G H * 2^h
  have b : (n (h*i):ℚ)^k * (n (h*i):ℚ) ≤ c*u^(2^h)*(n (h*i):ℚ)^k := by
    rw [← pow_succ]
    apply (pow_le_pow_right₀ one (show k+1 ≤ 3^h from small)).trans
    apply (hc _).trans
    rw [mul_assoc,pow_mul]
    exact mul_le_mul_of_nonneg_left (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) e _) cp.le
  rw [mul_comm] at b
  exact (not_lt_of_ge b) (mul_lt_mul_of_pos_right t (pow_pos (zero_lt_one.trans_le one) _))

/-- The next phase is rational on the same parameter, including at the seam. -/
theorem successor (hp : 0 < h) (trans : Represents G H x (fun i => x (i+1)))
    (out : Emits x n h) {j : ℕ} (hj : j < h) :
    ∃ J L : Poly, L ≠ 0 ∧ ∀ i, J.eval (x i) = (n (h*i+j+1):ℚ)*L.eval (x i) := by
  by_cases lt : j+1 < h
  · obtain ⟨J,L,o⟩ := out (j+1) lt
    exact ⟨J,L,fun z => regular o 0 (by simp [z]),fun i => o.2 i⟩
  obtain ⟨A,B,o⟩ := out 0 hp
  obtain ⟨J,_,p⟩ := liftExists G H (P := A) (le_max_left A.natDegree B.natDegree)
  obtain ⟨L,_,q⟩ := liftExists G H (P := B) (le_max_right A.natDegree B.natDegree)
  have link (i : ℕ) : L.eval (x i) = H.eval (x i)^deg A B*B.eval (x (i+1)) := by
    simpa only [coe_aeval_eq_eval] using (q.finite ℚ (x i) (x (i+1))
      (by simpa only [coe_aeval_eq_eval] using trans.2 i)).1
  refine ⟨J,L,?_,fun i => ?_⟩
  · intro e
    have t := link 0
    rw [e,eval_zero] at t
    exact mul_ne_zero (pow_ne_zero _ (regular trans 0)) (regular o 1) t.symm
  have hJ := (p.finite ℚ (x i) (x (i+1))
    (by simpa only [coe_aeval_eq_eval] using trans.2 i)).1
  simp only [coe_aeval_eq_eval] at hJ
  simp only [hJ,o.2,link,show h*(i+1)+0 = h*i+j+1 by rw [Nat.mul_add,Nat.mul_one]; omega]
  exact mul_left_comm _ _ _

/-- The projective degree is strictly less than two to the block length.
The equality obstruction uses an adjacent pair of recurrent gaps. -/
theorem strictUpper (g : Greedy n r) (hp : 0 < h)
    (trans : Represents G H x (fun i => x (i+1))) (out : Emits x n h)
    (tail : Represents R P x (fun i => r (h*i))) :
    deg G H < 2^h := by
  by_contra! ge
  obtain ⟨_,C,_,cp,bd⟩ := along trans tail
  obtain ⟨D,dp,hD⟩ := saturate g hp cp (fun i =>
    (pow_le_pow_right₀ (htOne _) ge).trans (bd i).2)
  obtain ⟨pos,fin⟩ := gaps g dp hD
  obtain ⟨j,hj,k,l,le,inf⟩ := recurring hp fin
  obtain ⟨A,B,o⟩ := out j hj
  obtain ⟨J,L,nz,nxt⟩ := successor hp trans out hj
  obtain ⟨i,eq,_⟩ := inf.nonempty
  have kp : 0 < k := eq ▸ pos (h*i+j)
  have ph := phase g hp j
  have drop := SqQuartic.dropGap (r := fun i => r (h*i+j)) (s := fun i => r (h*i+j+1))
    (m := fun i => n (h*i+j+1)) (injective o ph) o (nonconstant o ph) nxt nz
    (fun _ => g.rp _) (fun _ => g.rp _) (fun _ => g.pos _) (fun _ => g.step _) kp inf
  linarith

theorem models (g : Greedy n r) (hp : 0 < h)
    (trans : Represents G H x (fun i => x (i+1))) (out : Emits x n h) :
    PolynomialModel x ∨ PairModel x G H := by
  have d := lowerDegree g hp trans out
  have two : 2 ≤ deg G H := by
    by_contra! ne
    have t := Nat.mul_le_mul_right (2^h) (show deg G H ≤ 1 by omega)
    rw [one_mul] at t
    exact (not_lt_of_ge (d.trans t)) (pow_lt_pow_left₀ (by decide) (by decide) hp.ne')
  obtain ⟨A,B,o⟩ := out 0 hp
  have inc := phase g hp 0
  have s : BoundedForm x B (deg A B) :=
    smallOutput (fun i => (n (h*i+0):ℤ)) ⟨o.1,fun i => by push_cast; exact o.2 i⟩
  exact dichotomy (injective o inc) trans two s (nonconstant o inc)

/-- The tail can be obtained by shifting a telescope by a rational constant. -/
theorem telescope (g : Greedy n r) (hp : 0 < h)
    (trans : Represents G H x (fun i => x (i+1))) (out : Emits x n h)
    (tail : Represents R P x f)
    (tel : ∀ i, f i - f (i+1) = ∑ j ∈ Finset.range h, 1/(n (h*i+j):ℚ)^2) :
    3^h ≤ deg G H * 2^h ∧ deg G H < 2^h ∧ (PolynomialModel x ∨ PairModel x G H) := by
  have sub (i m : ℕ) : r (h*i+m) = r (h*i) - ∑ j ∈ Finset.range m, 1/(n (h*i+j):ℚ)^2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [← Nat.add_assoc,← g.step,ih,Finset.sum_range_succ]; ring
  let c := r 0-f 0
  have shift (i : ℕ) : r (h*i) = f i + c := by
    induction i with
    | zero => simp [c]
    | succ i ih => rw [Nat.mul_add,Nat.mul_one,sub,ih,← tel]; ring
  have t : Represents (R+C c*P) P x (fun i => r (h*i)) := by
    refine ⟨tail.1.add_mul_right_left _,fun i => ?_⟩
    simp only [eval_add,eval_mul,eval_C,tail.2,shift]; ring
  exact ⟨lowerDegree g hp trans out,strictUpper g hp trans out t,models g hp trans out⟩

theorem two (g : Greedy n r) (trans : Represents G H x (fun i => x (i+1)))
    (out : Emits x n 2) (tail : Represents R P x f)
    (tel : ∀ i, f i - f (i+1) = ∑ j ∈ Finset.range 2, 1/(n (2*i+j):ℚ)^2) :
    deg G H = 3 ∧ (PolynomialModel x ∨ PairModel x G H) := by
  obtain ⟨a,b,m⟩ := telescope g (by decide) trans out tail tel
  exact ⟨by unfold deg at a b ⊢; norm_num at a b; omega,m⟩

end
end SqMulti
#print axioms SqMulti.nonconstant
#print axioms SqMulti.phase
#print axioms SqMulti.spread
#print axioms SqMulti.lowerDegree
#print axioms SqMulti.successor
#print axioms SqMulti.strictUpper
#print axioms SqMulti.models
#print axioms SqMulti.telescope
#print axioms SqMulti.two
