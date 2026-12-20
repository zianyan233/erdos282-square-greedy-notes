import Gap
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.UniqueFactorizationDomain.Finite
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Integral outputs of a rational orbit

One integral output with a pole at infinity confines the parameter to a
fixed rational grid. A reduced rational map taking infinitely many points
of one grid to another must be polynomial. No rate of escape is required.
-/

open Polynomial IsFractionRing
namespace SqOrbit
noncomputable section

def Grid (L : ℤ) (x : ℚ) : Prop := ∃ z : ℤ, (L : ℚ) * x = z

/-- The leading coefficient bounds all input denominators at once. -/
theorem fromOutput {J K : ℤ[X]} (deg : K.natDegree < J.natDegree)
    {x : ℚ} {n : ℤ} (eq : aeval x J = (n : ℚ) * aeval x K) :
    Grid J.leadingCoeff x := by
  have e : aeval x (J - C n * K) = 0 := by
    rw [map_sub, map_mul, aeval_C, eq]
    simp
  have h := den_dvd_of_is_root e
  rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree ((natDegree_C_mul_le n K).trans_lt deg))] at h
  obtain ⟨r, hr⟩ := h
  have id := (num_mul_den_eq_num_iff_eq (A := ℤ) (x := x) (y := x)).mpr rfl
  simp only [eq_intCast] at id
  refine ⟨num ℤ x * r, ?_⟩
  rw [hr, Int.cast_mul, Int.cast_mul]
  linear_combination (r : ℚ) * id

/-- A common denominator for polynomial values on a fixed grid. -/
theorem polyGrid (P : ℚ[X]) {L : ℤ} (hn : L ≠ 0) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ x, Grid L x → Grid d (P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha, pa⟩ := hp
    obtain ⟨b, hb, qb⟩ := hq
    refine ⟨a*b, mul_ne_zero ha hb, fun x hx => ?_⟩
    obtain ⟨i, hi⟩ := pa x hx
    obtain ⟨j, hj⟩ := qb x hx
    refine ⟨b*i+a*j, ?_⟩
    rw [eval_add, Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_mul]
    linear_combination (b : ℚ) * hi + (a : ℚ) * hj
  | monomial n a =>
    refine ⟨(a.den : ℤ) * L^n, mul_ne_zero (by exact_mod_cast a.den_ne_zero)
      (pow_ne_zero n hn), ?_⟩
    rintro x ⟨i, hi⟩
    refine ⟨a.num * i^n, ?_⟩
    rw [← C_mul_X_pow_eq_monomial, eval_mul, eval_pow, eval_X, eval_C, Int.cast_mul,
      Int.cast_natCast, Int.cast_pow, Int.cast_mul, Int.cast_pow, ← hi, mul_pow]
    have h : (a.den : ℚ) * a = a.num := by
      rw [mul_comm, ← eq_div_iff (by exact_mod_cast a.den_ne_zero : (a.den : ℚ) ≠ 0)]
      exact a.num_div_den.symm
    linear_combination (L:ℚ)^n * x^n * h

/-- Bézout bounds the denominator values by divisors of one nonzero integer. -/
theorem grids {A B : ℚ[X]} (red : IsCoprime A B) {x y : ℕ → ℚ}
    (inj : Function.Injective x) {L M : ℤ} (l : L ≠ 0) (m : M ≠ 0)
    (hx : ∀ i, Grid L (x i)) (hy : ∀ i, Grid M (y i))
    (link : ∀ i, A.eval (x i) = y i * B.eval (x i)) :
    B.natDegree = 0 := by
  classical
  obtain ⟨P,Q,id⟩ := red
  obtain ⟨a, ha, hP⟩ := polyGrid P l
  obtain ⟨b, hb, hQ⟩ := polyGrid Q l
  obtain ⟨d, hd, hB⟩ := polyGrid B l
  let D := d*a*b*M
  have dn : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hd ha) hb) m
  have bound (i : ℕ) : ∃ z : ℤ, z ∣ D ∧ (d:ℚ) * B.eval (x i) = z := by
    obtain ⟨z, hz⟩ := hB _ (hx i)
    obtain ⟨p, hp⟩ := hP _ (hx i)
    obtain ⟨q, hq⟩ := hQ _ (hx i)
    obtain ⟨r, hr⟩ := hy i
    have e := congrArg (eval (x i)) id
    rw [eval_add, eval_mul, eval_mul, eval_one, link] at e
    refine ⟨z, ⟨b*p*r+a*M*q, ?_⟩, hz⟩
    apply Int.cast_injective (α := ℚ)
    simp only [D, Int.cast_mul, Int.cast_add, ← hz, ← hp, ← hq, ← hr]
    linear_combination -(d:ℚ) * a * b * M * e
  let _ := UniqueFactorizationMonoid.fintypeSubtypeDvd D dn
  let f : ℕ → {z : ℤ // z ∣ D} := fun i => ⟨(bound i).choose, (bound i).choose_spec.1⟩
  obtain ⟨z, hz⟩ := Finite.exists_infinite_fiber f
  let S := f ⁻¹' {z}
  have inf : Set.Infinite S := Set.infinite_coe_iff.mp hz
  have eq : B = C ((z.val : ℚ) / d) := by
    apply eq_of_infinite_eval_eq
    apply (inf.image inj.injOn).mono
    rintro _ ⟨i, hi, rfl⟩
    change f i = z at hi
    rw [Set.mem_ofPred, eval_C, eq_div_iff (by exact_mod_cast hd : (d : ℚ) ≠ 0), mul_comm, ← hi]
    exact (bound i).choose_spec.2
  rw [eq, natDegree_C]

/-- An injective rational orbit emitting integral roots J/K cannot use a
genuinely rational transition, in any degree or block length. -/
theorem polynomialTransition {J K : ℤ[X]} (deg : K.natDegree < J.natDegree)
    {x : ℕ → ℚ} (inj : Function.Injective x) (n : ℕ → ℤ)
    (out : ∀ i, aeval (x i) J = (n i : ℚ) * aeval (x i) K)
    {A B : ℚ[X]} (red : IsCoprime A B)
    (step : ∀ i, A.eval (x i) = x (i+1) * B.eval (x i)) :
    B.natDegree = 0 := by
  have h := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt ((Nat.zero_le _).trans_lt deg))
  have g (i : ℕ) := fromOutput deg (out i)
  exact grids red inj h h g (fun i => g (i+1)) step

/-- Every other integral rational output is polynomial as well, even if
its numerator and denominator degrees have no prescribed relation. -/
theorem polynomialOutput {J K : ℤ[X]} (deg : K.natDegree < J.natDegree)
    {x : ℕ → ℚ} (inj : Function.Injective x) (n : ℕ → ℤ)
    (out : ∀ i, aeval (x i) J = (n i : ℚ) * aeval (x i) K)
    {A B : ℚ[X]} (red : IsCoprime A B) (m : ℕ → ℤ)
    (val : ∀ i, A.eval (x i) = (m i : ℚ) * B.eval (x i)) :
    B.natDegree = 0 := by
  have h := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt ((Nat.zero_le _).trans_lt deg))
  exact grids red inj h (one_ne_zero : (1 : ℤ) ≠ 0) (fun i => fromOutput deg (out i))
    (fun i => ⟨m i, by simp⟩) val

open SqHeight SqGap

variable {F T G H N U : ℚ[X]} {x r : ℕ → ℚ} {n : ℕ → ℕ}

/-- A reduced map cannot have a vanishing denominator at a represented point. -/
theorem regular (h : Represents N U x r) (i : ℕ) : U.eval (x i) ≠ 0 := by
  intro he
  obtain ⟨P,Q,id⟩ := h.1
  have z := congrArg (eval (x i)) id
  simp [h.2 i,he] at z

/-- Elementary consequences of the strict greedy cut. -/
theorem spacing (np : ∀ i, 2 ≤ n i) (rp : ∀ i, 0 < r i)
    (cut : ∀ i, r i * ((n i:ℚ)-1)^2 < 1)
    (step : ∀ i, r i - 1/(n i:ℚ)^2 = r (i+1)) (i : ℕ) :
    r i * (n i:ℚ)^2 ≤ 4 ∧ (n i:ℚ)^3 < 8*(n (i+1):ℚ)^2 := by
  have l : (2:ℚ) ≤ n i := by exact_mod_cast np i
  have p : (0:ℚ) < n i := by linarith
  have m : (0:ℚ) < n (i+1) := by exact_mod_cast (by have := np (i+1); omega : 0 < n (i+1))
  have u : (n i:ℚ)^2 ≤ 4*((n i:ℚ)-1)^2 := by nlinarith
  refine ⟨by linarith [mul_le_mul_of_nonneg_left u (rp i).le, cut i],?_⟩
  have low : (1:ℚ) ≤ r (i+1)*(n (i+1):ℚ)^2 :=
    (div_le_iff₀ (by positivity : (0:ℚ) < (n (i+1):ℚ)^2)).mp
      (by linarith [step (i+1),rp (i+1+1)])
  have gap : r (i+1)*(n i:ℚ)^2 = r i * (n i:ℚ)^2 - 1 := by
    rw [← step]; field_simp
  have s : r (i+1)*(n i:ℚ)^2*((n i:ℚ)-1)^2 < 2*(n i:ℚ) := by
    rw [gap]
    linarith [mul_lt_mul_of_pos_right (cut i) (show (0:ℚ) < (n i:ℚ)^2 by positivity)]
  have t : r (i+1)*(n i:ℚ)^3 < 8 := by
    apply lt_of_mul_lt_mul_right _ p.le
    linarith [mul_le_mul_of_nonneg_left u (mul_nonneg (rp (i+1)).le (sq_nonneg (n i:ℚ)))]
  linarith [mul_le_mul_of_nonneg_right low (show (0:ℚ) ≤ (n i:ℚ)^3 by positivity),
    mul_lt_mul_of_pos_right t (show (0:ℚ) < (n (i+1):ℚ)^2 by positivity)]

/-- The parameter orbit is injective as soon as one output is injective. -/
theorem injective (out : Represents N U x r) (inj : Function.Injective r) :
    Function.Injective x := by
  intro i j e
  have h := out.2 i
  rw [e,out.2 j] at h
  exact inj (mul_right_cancel₀ (regular out j) h.symm)

/-- Any constant gap on infinitely many parameters holds identically. -/
theorem propagate (tail : Represents F T x r) (out : Represents N U x (fun i => (n i:ℚ)))
    (inc : StrictMono n) (rp : ∀ i, 0 < r i) {k : ℚ}
    (inf : Set.Infinite {i | gap (n i) (r i) = k}) :
    ∀ i, gap (n i) (r i) = k := by
  have inj := injective out (fun i j h => inc.injective (Nat.cast_injective h))
  let P := fun i => (N^2 - C k * U^2).eval (x i) * F.eval (x i)
  let Q := fun i => (U^2 * T).eval (x i)
  have iff (i : ℕ) : P i = Q i ↔ gap (n i) (r i) = k := by
    unfold P Q gap
    rw [eval_sub,eval_mul,eval_pow,eval_pow,eval_C,eval_mul,eval_pow,out.2 i,tail.2 i]
    have he : (n i:ℚ)^2 - 1/r i = k ↔ ((n i:ℚ)^2-k)*r i = 1 := by
      rw [← eq_div_iff (rp i).ne']
      constructor <;> intro h <;> linarith
    rw [he]
    have nz := mul_ne_zero (pow_ne_zero 2 (regular out i)) (regular tail i)
    constructor
    · intro h
      apply mul_right_cancel₀ nz
      linear_combination h
    · intro h
      linear_combination (U.eval (x i))^2 * T.eval (x i) * h
  have eq : (N^2-C k*U^2)*F = U^2*T := by
    apply eq_of_infinite_eval_eq
    apply (inf.image inj.injOn).mono
    rintro _ ⟨i,hi,rfl⟩
    rw [Set.mem_ofPred_eq,eval_mul]
    exact (iff i).mpr hi
  intro i
  apply (iff i).mp
  unfold P Q
  rw [← eval_mul,eq]

/-- No rational transition and rational integral output can realize a
one-output telescope with rational incoming tails on a strict greedy orbit.
The telescope need only hold at the orbit points. All three maps are
arbitrary reduced quotients over ℚ, with no conditions on poles or degrees. -/
theorem noRational (trans : Represents G H x (fun i => x (i+1)))
    (out : Represents N U x (fun i => (n i:ℚ))) (tail : Represents F T x r)
    (np : ∀ i, 2 ≤ n i) (inc : StrictMono n) (rp : ∀ i, 0 < r i)
    (cut : ∀ i, r i * ((n i:ℚ)-1)^2 < 1)
    (step : ∀ i, r i - 1/(n i:ℚ)^2 = r (i+1)) : False := by
  let D := max G.natDegree H.natDegree
  have pos (i : ℕ) : 0 < n i := by have := np i; omega
  have nn (i : ℕ) : (1:ℚ) ≤ n i := by exact_mod_cast pos i
  have size := spacing np rp cut step
  obtain ⟨A,B,ap,bp,est⟩ := along trans out
  simp only [htNat (pos _)] at est
  have dg : 2 ≤ D := by
    by_contra! small
    obtain ⟨i,hi⟩ := exists_nat_gt (8*A^2)
    have h : (8:ℚ)*A^2 < n i := hi.trans_le
      (by exact_mod_cast (show i ≤ n i from inc.id_le i))
    have t : (n (i+1):ℚ) ≤ A*n i := (est i).1.trans (mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_right₀ (nn i) (show D ≤ 1 by omega)) ap.le)
    have p : (0:ℚ) < n i := by exact_mod_cast pos i
    linarith [(size i).2,pow_le_pow_left₀ (Nat.cast_nonneg _) t 2,
      mul_lt_mul_of_pos_right h (show (0:ℚ) < (n i:ℚ)^2 by positivity)]
  obtain ⟨_,C,_,cp,s⟩ := along trans tail
  have data (i : ℕ) : 0 < gap (n i) (r i) ∧
      ht (gap (n i) (r i)) ≤ (4*B^2+1)*(8*C) := by
    apply gapBound (pos i) (rp i) (rp (i+1)) (step i) (size i).1 (size (i+1)).1 cp bp
    · exact (pow_le_pow_right₀ (htOne _) dg).trans (s i).2
    · exact (pow_le_pow_right₀ (nn _) dg).trans (est i).2
  obtain ⟨k,inf⟩ := repeated (fun i => (data i).2)
  have g := propagate tail out inc rp inf
  have kp : 0 < k := (g 0) ▸ (data 0).1
  apply constantImpossible kp (pos 0) inc
  intro i
  have formula (j : ℕ) : r j = 1/((n j:ℚ)^2-k) := by
    rw [← g j]; unfold gap
    rw [sub_sub_cancel,one_div,one_div,inv_inv]
  have e := step i
  have nz (j : ℕ) : (n j:ℚ)^2-k ≠ 0 := by
    rw [← g j]; unfold gap
    rw [sub_sub_cancel]; exact one_div_ne_zero (rp j).ne'
  rw [formula i, formula (i+1)] at e
  have p := pos i
  have a := nz i
  have b := nz (i+1)
  field_simp at e
  linarith


/-- The rational starting sum and the telescope need not have the same
initial value. Drop the first root so that even a leading 1 is allowed. -/
theorem noRationalSeries {f : ℕ → ℚ} (trans : Represents G H x (fun i => x (i+1)))
    (out : Represents N U x (fun i => (n i:ℚ))) (val : Represents F T x f)
    (np : 0 < n 0) (inc : StrictMono n)
    (tel : ∀ i, f i - f (i+1) = 1/(n i:ℚ)^2) (s : ℚ)
    (greedy : ∀ i, let y := s - ∑ j ∈ Finset.range (i+1), 1/(n j:ℚ)^2
                   0 < y ∧ y*((n (i+1):ℚ)-1)^2 < 1) : False := by
  let y := fun i => s - ∑ j ∈ Finset.range i, 1/(n j:ℚ)^2
  have step (i : ℕ) : y i - 1/(n i:ℚ)^2 = y (i+1) := by
    unfold y; rw [Finset.sum_range_succ]; ring
  let c := s - f 0
  have shift (i : ℕ) : y i = f i + c := by
    induction i with
    | zero => simp [y,c]
    | succ i ih => rw [← step,ih,← tel]; ring
  have co : IsCoprime (F+C c*T) T := val.1.add_mul_right_left _
  have tail : Represents (F+C c*T) T (fun i => x (i+1)) (fun i => y (i+1)) := by
    refine ⟨co,fun i => ?_⟩
    dsimp only
    rw [eval_add,eval_mul,eval_C,val.2,shift]; ring
  apply noRational (x := fun i => x (i+1)) (n := fun i => n (i+1))
    (G := G) (H := H) (N := N) (U := U)
    ⟨trans.1,fun i => trans.2 (i+1)⟩ ⟨out.1,fun i => out.2 (i+1)⟩ tail
  · intro i; have := inc (show 0 < i+1 by omega); omega
  · exact fun _ _ h => inc (Nat.succ_lt_succ h)
  · exact fun i => (greedy i).1
  · exact fun i => (greedy i).2
  · exact fun i => step (i+1)

end
end SqOrbit

#print axioms SqOrbit.fromOutput
#print axioms SqOrbit.polyGrid
#print axioms SqOrbit.grids
#print axioms SqOrbit.polynomialTransition
#print axioms SqOrbit.polynomialOutput
#print axioms SqOrbit.regular
#print axioms SqOrbit.spacing
#print axioms SqOrbit.injective
#print axioms SqOrbit.propagate
#print axioms SqOrbit.noRational
#print axioms SqOrbit.noRationalSeries
