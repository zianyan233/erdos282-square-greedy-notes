import Orbit

/-!
# Integral rational functions on an injective sequence

The weight of a denominator includes its order at infinity. At primitive
input coordinates every integral output has a bounded, nonzero denominator
form. Two such forms are proportional after matching their weights.
-/
namespace SqProjective
open Polynomial SqHeight SqOrbit
noncomputable section

abbrev deg (A B : Poly) : ℕ := max A.natDegree B.natDegree

def value (P : Poly) (d : ℕ) (x : ℚ) : ℚ := (x.den:ℚ)^d * P.eval x

structure BoundedForm (x : ℕ → ℚ) (P : Poly) (d : ℕ) : Prop where
  degree : P.natDegree ≤ d
  regular : ∀ i, P.eval (x i) ≠ 0
  bound : ∃ b : ℚ, 0 < b ∧ ∀ i, |value P d (x i)| ≤ b

variable {x y : ℕ → ℚ} {P Q A B G H : Poly} {d e : ℕ}

/-- Uniform control of the factor lost on passing to primitive target
coordinates. This also handles the transition, which can have poles. -/
theorem scale (r : Represents A B x y) :
    ∃ b : ℚ, 0 < b ∧ ∀ i, |value B (deg A B) (x i)| ≤ b * (y i).den := by
  obtain ⟨_,_,u,hu,h⟩ := control (le_max_left A.natDegree B.natDegree) (P := A)
  obtain ⟨_,_,v,hv,j⟩ := control (le_max_right A.natDegree B.natDegree) (P := B)
  obtain ⟨c,hc,k⟩ := lower r.1 rfl
  refine ⟨(u+v)*c,by positivity,fun i => ?_⟩
  have a : |value B (deg A B) (x i)| * |y i| ≤ u * ht (x i) ^ deg A B := by
    rw [← abs_mul]
    unfold value
    have m := (h (x i)).2
    rw [r.2 i,mul_comm (y i),← mul_assoc] at m
    exact m
  have l : |value B (deg A B) (x i)| ≤ v * ht (x i) ^ deg A B := (j _).2
  have htY : ht (y i) = max |y i| 1 * (y i).den := by
    unfold ht
    rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg _),one_mul,← Rat.mul_den_eq_num,
      abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℚ) ≤ (y i).den)]
  have m : |value B (deg A B) (x i)| * max |y i| 1 ≤
      (u+v)*ht (x i)^deg A B := by
    rw [mul_max_of_nonneg _ _ (abs_nonneg _),mul_one,add_mul]
    have hp := htPos (x i)
    exact max_le (a.trans (le_add_of_nonneg_right (by positivity)))
      (l.trans (le_add_of_nonneg_left (by positivity)))
  have t := m.trans (mul_le_mul_of_nonneg_left (k _ _ (r.2 i)) (add_pos hu hv).le)
  rw [htY] at t
  apply le_of_mul_le_mul_right _ (lt_max_of_lt_right (b := |y i|) (zero_lt_one : (0:ℚ) < 1))
  exact t.trans_eq (by ring)

theorem smallOutput (n : ℕ → ℤ) (out : Represents A B x (fun i => (n i:ℚ))) :
    BoundedForm x B (deg A B) := by
  obtain ⟨b,hb,h⟩ := scale out
  exact ⟨le_max_right _ _,regular out,b,hb,fun i => by simpa using h i⟩

theorem BoundedForm.nz (s : BoundedForm x P d) : P ≠ 0 := by
  intro e
  exact s.regular 0 (by simp [e])

theorem BoundedForm.values (s : BoundedForm x P d) :
    (Set.range fun i => value P d (x i)).Finite := by
  obtain ⟨L,pos,_,_,grid⟩ := control s.degree
  obtain ⟨b,_,bd⟩ := s.bound
  obtain ⟨M,hM⟩ := exists_nat_gt ((L:ℚ)*b)
  have h := (Set.finite_Icc (-(M:ℤ)) (M:ℤ)).image (fun j : ℤ => (j:ℚ)/L)
  apply h.subset
  rintro _ ⟨i,rfl⟩
  obtain ⟨z,hz⟩ := (grid (x i)).1
  change (L:ℚ)*value P d (x i) = z at hz
  have l : |(z:ℚ)| ≤ M := by
    rw [← hz,abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℚ) ≤ L)]
    exact (mul_le_mul_of_nonneg_left (bd i) (Nat.cast_nonneg _)).trans hM.le
  refine ⟨z,⟨by exact_mod_cast (abs_le.mp l).1,by exact_mod_cast (abs_le.mp l).2⟩,?_⟩
  rw [div_eq_iff (by positivity : (L:ℚ) ≠ 0),mul_comm]
  exact hz.symm

theorem BoundedForm.power (s : BoundedForm x P d) (k : ℕ) : BoundedForm x (P^k) (k*d) := by
  obtain ⟨b,hb,h⟩ := s.bound
  refine ⟨by rw [natDegree_pow]; exact Nat.mul_le_mul_left _ s.degree,
    fun i => by rw [eval_pow]; exact pow_ne_zero k (s.regular i),b^k,by positivity,fun i => ?_⟩
  unfold value
  rw [Nat.mul_comm k d,pow_mul,eval_pow,← mul_pow,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) _

/-- All factors of a bounded form are bounded on primitive inputs. -/
theorem BoundedForm.factor (s : BoundedForm x (P*Q) (d+e)) (p : P.natDegree ≤ d)
    (q : Q.natDegree ≤ e) : BoundedForm x P d := by
  obtain ⟨L,pos,_,_,grid⟩ := control q
  obtain ⟨b,hb,bd⟩ := s.bound
  have reg (i : ℕ) : P.eval (x i) ≠ 0 ∧ Q.eval (x i) ≠ 0 := by
    have h := s.regular i
    rwa [eval_mul,mul_ne_zero_iff] at h
  refine ⟨p,fun i => (reg i).1,L*b,by positivity,fun i => ?_⟩
  obtain ⟨z,hz⟩ := (grid (x i)).1
  change (L:ℚ)*value Q e (x i) = z at hz
  have nz : z ≠ 0 := by
    intro bad
    have u := (x i).den_pos
    have qn := (reg i).2
    rw [bad,Int.cast_zero] at hz
    unfold value at hz
    exact absurd hz (by positivity)
  have lo : (1:ℚ) ≤ |(z:ℚ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |z| from Int.add_one_le_of_lt (abs_pos.mpr nz))
  have mul : value (P*Q) (d+e) (x i) = value P d (x i)*value Q e (x i) := by
    unfold value
    rw [eval_mul,pow_add]; ring
  calc
    _ ≤ |(z:ℚ)| * |value P d (x i)| := le_mul_of_one_le_left (abs_nonneg _) lo
    _ = (L:ℚ)*|value (P*Q) (d+e) (x i)| := by
      rw [← hz,abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℚ) ≤ L),mul,abs_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (bd _) (Nat.cast_nonneg _)

/-- A rigidity principle which needs neither dynamics nor height growth. -/
theorem proportional (inj : Function.Injective x) (p : BoundedForm x P d) (q : BoundedForm x Q d) :
    ∃ c : ℚ, c ≠ 0 ∧ P = C c * Q := by
  let f (i : ℕ) := value P d (x i)
  let g (i : ℕ) := value Q d (x i)
  have _ : Finite (Set.range f) := p.values.to_subtype
  have _ : Finite (Set.range g) := q.values.to_subtype
  let h (i : ℕ) : Set.range f × Set.range g := (⟨f i,i,rfl⟩,⟨g i,i,rfl⟩)
  obtain ⟨z,hz⟩ := Finite.exists_infinite_fiber h
  have inf : Set.Infinite (h ⁻¹' {z}) := Set.infinite_coe_iff.mp hz
  obtain ⟨i,hi⟩ := inf.nonempty
  change h i = z at hi
  have a : z.1.val ≠ 0 := by
    rw [← hi]
    change ((x i).den:ℚ) ^ d * P.eval (x i) ≠ (0:ℚ)
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (x i).den_ne_zero)) (p.regular _)
  have b : z.2.val ≠ 0 := by
    rw [← hi]
    change ((x i).den:ℚ) ^ d * Q.eval (x i) ≠ (0:ℚ)
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (x i).den_ne_zero)) (q.regular _)
  refine ⟨z.1.val / z.2.val, div_ne_zero a b,?_⟩
  apply eq_of_infinite_eval_eq
  apply (inf.image inj.injOn).mono
  rintro _ ⟨j,hj,rfl⟩
  change h j = z at hj
  rw [Set.mem_ofPred_eq,eval_mul,eval_C,← hj]
  change P.eval (x j) = f j / g j * Q.eval (x j)
  unfold f g value
  rw [mul_div_mul_left _ _ (pow_ne_zero _ (by exact_mod_cast (x j).den_ne_zero :
    ((x j).den:ℚ) ≠ 0)),div_mul_cancel₀ _ (q.regular _)]

theorem compare (inj : Function.Injective x) (p : BoundedForm x P d) (q : BoundedForm x Q e) :
    ∃ c : ℚ, c ≠ 0 ∧ P^e = C c * Q^d := by
  have a := p.power e
  rw [Nat.mul_comm] at a
  exact proportional inj a (q.power d)

/-- A pole at infinity forces every small form to be constant. -/
theorem infinity (inj : Function.Injective x) (p : BoundedForm x P d) (lt : P.natDegree < d)
    (q : BoundedForm x Q e) : Q.natDegree = 0 := by
  have b : BoundedForm x 1 1 := by
    have h : BoundedForm x (1*P) (1+(d-1)) := by rw [one_mul,show 1+(d-1) = d by omega]; exact p
    exact h.factor (by simp) (by omega)
  obtain ⟨c,hc,h⟩ := compare inj q b
  rw [pow_one,one_pow,mul_one] at h
  rw [h,natDegree_C]

/-- If one output has a rational pole, its linear factor controls every
weighted denominator, including the full multiplicity. -/
theorem linear (inj : Function.Injective x) (p : BoundedForm x P d) {a : ℚ} (z : P.eval a = 0)
    (q : BoundedForm x Q e) :
    ∃ c : ℚ, c ≠ 0 ∧ Q = C c*(X-C a)^e := by
  obtain ⟨T,h⟩ := dvd_iff_isRoot.mpr (show P.IsRoot a from z)
  have pn := p.nz
  have le := p.degree
  rw [h] at pn le p
  rw [natDegree_mul (mul_ne_zero_iff.mp pn).1 (mul_ne_zero_iff.mp pn).2,natDegree_X_sub_C] at le
  have b : BoundedForm x (X-C a) 1 := by
    have w : BoundedForm x ((X-C a)*T) (1+(d-1)) := by rw [show 1+(d-1) = d by omega]; exact p
    exact w.factor (by simp) (by omega)
  simpa only [pow_one] using compare inj q b

end
end SqProjective
#print axioms SqProjective.scale
#print axioms SqProjective.smallOutput
#print axioms SqProjective.BoundedForm.nz
#print axioms SqProjective.BoundedForm.values
#print axioms SqProjective.BoundedForm.power
#print axioms SqProjective.BoundedForm.factor
#print axioms SqProjective.proportional
#print axioms SqProjective.compare
#print axioms SqProjective.infinity
#print axioms SqProjective.linear
