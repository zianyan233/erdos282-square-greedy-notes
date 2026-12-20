import Mathlib

/-!
# Elementary rational height estimates for one-variable maps

A second Bézout identity for X^(2d) gives the lower estimate using only
the upper estimate for forms linear in the target coordinates.
-/

namespace SqHeight
open Polynomial
noncomputable section

def ht (x : ℚ) : ℚ := max |(x.num:ℚ)| x.den

theorem denLe (x : ℚ) : (x.den:ℚ) ≤ ht x := le_max_right _ _
theorem numLe (x : ℚ) : |(x.num:ℚ)| ≤ ht x := le_max_left _ _
theorem htOne (x : ℚ) : 1 ≤ ht x :=
  le_trans (by exact_mod_cast x.den_pos : (1:ℚ) ≤ x.den) (denLe x)
theorem htPos (x : ℚ) : 0 < ht x := zero_lt_one.trans_le (htOne x)

theorem htPow (x : ℚ) (k : ℕ) : ht (x^k) = ht x ^ k := by
  unfold ht
  rw [Rat.num_pow, Rat.den_pow, Int.cast_pow, Nat.cast_pow, abs_pow]
  rcases le_total |(x.num:ℚ)| (x.den:ℚ) with l | l
  · rw [max_eq_right l, max_eq_right (pow_le_pow_left₀ (abs_nonneg _) l k)]
  · rw [max_eq_left l, max_eq_left (pow_le_pow_left₀ (by positivity) l k)]

theorem htNat {n : ℕ} (h : 0 < n) : ht (n:ℚ) = n := by
  have p : (1:ℚ) ≤ n := by exact_mod_cast h
  simp [ht, max_eq_left p]

/-- The primitive representative is no larger than any integral pair. -/
theorem pairLe {u v : ℤ} {x : ℚ} (e : (u:ℚ) = x*v) (nv : v ≠ 0) :
    ht x ≤ max |(u:ℚ)| |(v:ℚ)| := by
  have dv : (x.den : ℤ) ∣ v := by
    have eq : Rat.divInt u v = x := by
      rw [Rat.divInt_eq_div, div_eq_iff (by exact_mod_cast nv)]
      exact e
    exact eq ▸ Rat.den_dvd u v
  have a : (x.den:ℚ) ≤ |(v:ℚ)| := by
    have t := Int.le_of_dvd (abs_pos.mpr nv) (show (x.den:ℤ) ∣ |v| by rcases abs_choice v with h | h <;> simp [h, dv])
    exact_mod_cast t
  apply max_le_max _ a
  rw [e, ← Rat.mul_den_eq_num, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg x.den : (0:ℚ) ≤ x.den)]
  exact mul_le_mul_of_nonneg_left a (abs_nonneg _)

abbrev Poly := ℚ[X]

/-- Uniform integral denominator and size control, before reduction. -/
def Controlled (d : ℕ) (P : Poly) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∃ b : ℚ, 0 < b ∧ ∀ x : ℚ,
    (∃ z : ℤ, (L:ℚ)*((x.den:ℚ)^d * P.eval x) = z) ∧
    |(x.den:ℚ)^d * P.eval x| ≤ b * ht x ^ d

variable {A B P Q : Poly} {d : ℕ}

theorem controlAdd (p : Controlled d P) (q : Controlled d Q) : Controlled d (P+Q) := by
  obtain ⟨L,hl,b,hb,h⟩ := p
  obtain ⟨M,hm,c,hc,g⟩ := q
  refine ⟨L*M,by positivity,b+c,by positivity,fun x => ?_⟩
  obtain ⟨⟨i,hi⟩,u⟩ := h x
  obtain ⟨⟨j,hj⟩,v⟩ := g x
  rw [eval_add, mul_add]
  refine ⟨⟨M*i+L*j,?_⟩,?_⟩
  · push_cast
    linear_combination (M:ℚ)*hi + (L:ℚ)*hj
  · rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add u v)

theorem control (p : P.natDegree ≤ d) : Controlled d P := by
  suffices Controlled d (∑ i ∈ Finset.range (P.natDegree+1), C (P.coeff i) * X^i) by
    rwa [← P.as_sum_range_C_mul_X_pow] at this
  apply Finset.sum_induction _ (Controlled d) (fun _ _ => controlAdd)
  · refine ⟨1,by decide,1,one_pos,fun x => ?_⟩
    have := htPos x
    exact ⟨⟨0,by simp⟩, by simp; positivity⟩
  intro i hi
  have l := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans p
  let a := P.coeff i
  refine ⟨a.den,a.den_pos,|a|+1,by positivity,fun x => ?_⟩
  have h : (x.den:ℚ)^d * (C (P.coeff i)*X^i).eval x =
      a * (x.num:ℚ)^i * (x.den:ℚ)^(d-i) := by
    rw [eval_mul, eval_C, eval_pow, eval_X, ← Rat.den_mul_eq_num, mul_pow]
    conv_lhs => rw [← Nat.add_sub_of_le l, pow_add]
    unfold a
    ring
  rw [h]
  refine ⟨⟨a.num * x.num^i * (x.den:ℤ)^(d-i),?_⟩,?_⟩
  · push_cast
    rw [← Rat.den_mul_eq_num a]; ring
  · rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg (Nat.cast_nonneg x.den : (0:ℚ) ≤ x.den)]
    have t := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (numLe x) i)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (denLe x) (d-i)) (by positivity)
      (pow_nonneg (htPos x).le _)
    rw [← pow_add, Nat.add_sub_of_le l] at t
    rw [mul_assoc]
    exact mul_le_mul (by linarith) t (by positivity) (by positivity)

/-- The bound for a pair of expressions linear in the coordinates of y. -/
def lin (P Q : Poly) (x y : ℚ) : ℚ := P.eval x*y + Q.eval x

theorem controlLin (p : P.natDegree ≤ d) (q : Q.natDegree ≤ d) :
    ∃ L : ℕ, 0 < L ∧ ∃ b : ℚ, 0 < b ∧ ∀ x y : ℚ,
      (∃ z : ℤ, (L:ℚ)*((x.den:ℚ)^d * y.den * lin P Q x y) = z) ∧
      |(x.den:ℚ)^d * y.den * lin P Q x y| ≤ b * (ht x ^ d * ht y) := by
  obtain ⟨L,hl,b,hb,h⟩ := control p
  obtain ⟨M,hm,c,hc,g⟩ := control q
  refine ⟨L*M,by positivity,b+c,by positivity,fun x y => ?_⟩
  obtain ⟨⟨i,hi⟩,u⟩ := h x
  obtain ⟨⟨j,hj⟩,v⟩ := g x
  rw [show (x.den:ℚ)^d * y.den * lin P Q x y =
      (x.den:ℚ)^d * P.eval x * y.num + (x.den:ℚ)^d * Q.eval x * y.den by
        unfold lin; rw [← Rat.den_mul_eq_num]; ring]
  refine ⟨⟨M*i*y.num+L*j*y.den,?_⟩,?_⟩
  · push_cast
    linear_combination (M:ℚ)*y.num*hi + (L:ℚ)*y.den*hj
  · apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul _ (y.den:ℚ), abs_of_nonneg (Nat.cast_nonneg y.den : (0:ℚ) ≤ y.den), add_mul,
      ← mul_assoc, ← mul_assoc]
    have := htPos x
    exact add_le_add (mul_le_mul u (numLe y) (abs_nonneg _) (by positivity))
      (mul_le_mul v (denLe y) (by positivity) (by positivity))

theorem linearBound (a : A.natDegree ≤ d) (b : B.natDegree ≤ d)
    (p : P.natDegree ≤ d) (q : Q.natDegree ≤ d) :
    ∃ K : ℚ, 0 < K ∧ ∀ x y z : ℚ, lin P Q x y ≠ 0 →
      lin A B x y = z * lin P Q x y → ht z ≤ K * (ht x ^ d * ht y) := by
  obtain ⟨L,hl,u,hu,h⟩ := controlLin a b
  obtain ⟨M,hm,v,hv,g⟩ := controlLin p q
  refine ⟨(L:ℚ)*M*(u+v),by positivity,fun x y z nz eq => ?_⟩
  obtain ⟨⟨i,hi⟩,i'⟩ := h x y
  obtain ⟨⟨j,hj⟩,j'⟩ := g x y
  have t : ((M*i:ℤ):ℚ) = z*((L*j:ℤ):ℚ) := by
    push_cast
    rw [← hi, ← hj, eq]; ring
  have xd := x.den_pos
  have yd := y.den_pos
  have jn : L*j ≠ (0:ℤ) := by
    have ne : ((L*j:ℤ):ℚ) ≠ 0 := by push_cast; rw [← hj]; positivity
    exact_mod_cast ne
  apply (pairLe t jn).trans
  have xp := htPos x
  have yp := htPos y
  push_cast
  rw [← hi, ← hj, show ∀ a b w : ℚ, a*(b*w)=a*b*w from fun _ _ _ => (mul_assoc ..).symm,
    show (L:ℚ)*(M*((x.den:ℚ)^d*y.den*lin P Q x y)) =
      L*M*((x.den:ℚ)^d*y.den*lin P Q x y) by ring, mul_comm (M:ℚ) (L:ℚ),
    abs_mul, abs_mul ((L:ℚ)*M), abs_of_pos (by positivity : (0:ℚ) < L*M), mul_assoc ((L:ℚ)*M) (u+v)]
  apply max_le <;> apply mul_le_mul_of_nonneg_left _ (by positivity)
  · exact i'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact j'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem upper (a : A.natDegree ≤ d) (b : B.natDegree ≤ d) :
    ∃ K : ℚ, 0 < K ∧ ∀ x y : ℚ, B.eval x ≠ 0 →
      A.eval x = y * B.eval x → ht y ≤ K * ht x ^ d := by
  have zz : (0:Poly).natDegree ≤ d := by simp
  obtain ⟨K,hk,h⟩ := linearBound zz a zz b
  refine ⟨K,hk,fun x y nz eq => ?_⟩
  simpa [lin,ht] using h x 1 y (by simpa [lin]) (by simpa [lin])

theorem spanAux (co : IsCoprime A B) (a : A.natDegree = d)
    (b : B.natDegree ≤ d) (dp : 0 < d) (p : P.natDegree ≤ d+d) :
    ∃ U V : Poly, U.natDegree ≤ d ∧ V.natDegree ≤ d ∧ U*A + V*B = P := by
  obtain ⟨R,S,id⟩ := co
  let V := (P*S) % A
  let U := P*R + (P*S/A)*B
  have e : U*A + V*B = P := by
    unfold U V
    linear_combination P * id + B * EuclideanDomain.mod_add_div (P*S) A
  have v : V.natDegree ≤ d := by
    unfold V
    exact (natDegree_mod_lt _ (by omega : A.natDegree ≠ 0)).le.trans_eq a
  refine ⟨U,V,?_,v,e⟩
  by_cases h : U = 0
  · simp [h]
  have u := natDegree_sub_le P (V*B)
  rw [← eq_sub_of_add_eq e, natDegree_mul h (ne_zero_of_natDegree_gt
    (by omega : 0 < A.natDegree))] at u
  have := natDegree_mul_le (p := V) (q := B)
  omega

theorem span (co : IsCoprime A B) (deg : max A.natDegree B.natDegree = d)
    (dp : 0 < d) (p : P.natDegree ≤ d+d) :
    ∃ U V : Poly, U.natDegree ≤ d ∧ V.natDegree ≤ d ∧ U*A + V*B = P := by
  rcases le_total A.natDegree B.natDegree with h | h
  · obtain ⟨U,V,u,v,e⟩ := spanAux co.symm (by omega) (by omega) dp p
    exact ⟨V,U,v,u,(add_comm _ _).trans e⟩
  exact spanAux co (by omega) (by omega) dp p

theorem lower (co : IsCoprime A B) (deg : max A.natDegree B.natDegree = d) :
    ∃ K : ℚ, 0 < K ∧ ∀ x y : ℚ, A.eval x = y * B.eval x → ht x ^ d ≤ K * ht y := by
  by_cases z : d = 0
  · exact ⟨1,one_pos,fun _ y _ => by simpa [z] using htOne y⟩
  have dp : 0 < d := by omega
  obtain ⟨U,V,u,v,p⟩ := span co deg dp (P := X^(d+d)) (by simp)
  obtain ⟨S,T,s,t,q⟩ := span co deg dp (P := 1) (by simp)
  obtain ⟨K,hk,h⟩ := linearBound u v s t
  refine ⟨K,hk,fun x y eq => ?_⟩
  have ep : lin U V x y * B.eval x = x^(d+d) := by
    have e := congrArg (eval x) p
    simp only [eval_add,eval_mul,eval_pow,eval_X,eq] at e
    unfold lin
    linear_combination e
  have eq' : lin S T x y * B.eval x = 1 := by
    have e := congrArg (eval x) q
    simp only [eval_add,eval_mul,eval_one,eq] at e
    unfold lin
    linear_combination e
  have nz := mul_ne_zero_iff.mp (eq'.symm ▸ one_ne_zero :
    lin S T x y * B.eval x ≠ 0)
  have l := h x y (x^(d+d)) nz.1 (by
    apply mul_right_cancel₀ nz.2
    rw [ep,mul_assoc,eq',mul_one])
  rw [htPow,pow_add, mul_left_comm K] at l
  exact le_of_mul_le_mul_left l (pow_pos (htPos x) d)

/-- Comparability for successive evaluations on a rational orbit. -/
def Represents (A B : Poly) (x y : ℕ → ℚ) : Prop :=
  IsCoprime A B ∧ ∀ i, A.eval (x i) = y i * B.eval (x i)

variable {x y : ℕ → ℚ}

theorem bounds (h : Represents A B x y) :
    ∃ U V : ℚ, 0 < U ∧ 0 < V ∧ ∀ i,
      ht (y i) ≤ U * ht (x i) ^ max A.natDegree B.natDegree ∧
      ht (x i) ^ max A.natDegree B.natDegree ≤ V * ht (y i) := by
  obtain ⟨U,u,hU⟩ := upper (le_max_left A.natDegree B.natDegree)
    (le_max_right A.natDegree B.natDegree) (A := A) (B := B)
  obtain ⟨V,v,hV⟩ := lower h.1 rfl
  refine ⟨U,V,u,v,fun i => ⟨hU _ _ ?_ (h.2 i), hV _ _ (h.2 i)⟩⟩
  intro e
  obtain ⟨R,S,id⟩ := h.1
  have := congrArg (eval (x i)) id
  simp [h.2 i,e] at this

theorem along (g : Represents P Q x (fun i => x (i+1))) (h : Represents A B x y) :
    let D := max P.natDegree Q.natDegree
    ∃ U V : ℚ, 0 < U ∧ 0 < V ∧ ∀ i,
      ht (y (i+1)) ≤ U * ht (y i) ^ D ∧ ht (y i) ^ D ≤ V * ht (y (i+1)) := by
  let D := max P.natDegree Q.natDegree
  let a := max A.natDegree B.natDegree
  obtain ⟨S,T,s,t,j⟩ := bounds g
  obtain ⟨U,V,u,v,k⟩ := bounds h
  refine ⟨U*S^a*V^D,U^D*T^a*V,by positivity,by positivity,fun i => ?_⟩
  have xp := htPos (x i)
  have zp := htPos (x (i+1))
  have yp := htPos (y i)
  have yp' := htPos (y (i+1))
  constructor
  · calc
      ht (y (i+1)) ≤ U * ht (x (i+1)) ^ a := (k _).1
      _ ≤ U * (S * ht (x i)^D)^a := by gcongr; exact (j i).1
      _ = U*S^a*(ht (x i)^a)^D := by rw [mul_pow, ← pow_mul, mul_comm D, pow_mul]; ring
      _ ≤ U*S^a*(V*ht (y i))^D := by gcongr; exact (k i).2
      _ = _ := by rw [mul_pow]; ring
  · calc
      ht (y i)^D ≤ (U*ht (x i)^a)^D := by gcongr; exact (k i).1
      _ = U^D*(ht (x i)^D)^a := by rw [mul_pow, ← pow_mul, mul_comm a, pow_mul]
      _ ≤ U^D*(T*ht (x (i+1)))^a := by gcongr; exact (j i).2
      _ = U^D*T^a*ht (x (i+1))^a := by rw [mul_pow,mul_assoc]
      _ ≤ U^D*T^a*(V*ht (y (i+1))) := by gcongr; exact (k (i+1)).2
      _ = _ := by ring
end
end SqHeight
#print axioms SqHeight.denLe
#print axioms SqHeight.numLe
#print axioms SqHeight.htOne
#print axioms SqHeight.htPos
#print axioms SqHeight.htPow
#print axioms SqHeight.htNat
#print axioms SqHeight.pairLe
#print axioms SqHeight.controlAdd
#print axioms SqHeight.control
#print axioms SqHeight.controlLin
#print axioms SqHeight.linearBound
#print axioms SqHeight.upper
#print axioms SqHeight.spanAux
#print axioms SqHeight.span
#print axioms SqHeight.lower
#print axioms SqHeight.bounds
#print axioms SqHeight.along
