import Adjacent
import Orbit

/-!
A finite substitute for an infinite tower of backward orbits. Choose just one
odd-degree factor, at a depth greater than the degree of the pole divisor.
-/
namespace SqBackward
open Polynomial SqBlock
noncomputable section

theorem oddFactor {K : Type} [Field K] (P : K[X]) (h : Odd P.natDegree) :
    ∃ A : K[X], Irreducible A ∧ A ∣ P ∧ Odd A.natDegree := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at h
  | unit u hu => simp [natDegree_eq_zero_of_isUnit hu] at h
  | mul a i ha hi ih =>
    rw [natDegree_mul hi.ne_zero ha] at h
    by_cases e : Odd i.natDegree
    · exact ⟨i, hi, dvd_mul_right _ _, e⟩
    obtain ⟨A, ir, d, o⟩ := ih (by rw [Nat.odd_iff] at h e ⊢; omega)
    exact ⟨A, ir, dvd_mul_of_dvd_right d _, o⟩

/-- Taking a norm descends a square through an odd extension. -/
theorem descend {K L : Type} [Field K] [Field L] [Algebra K L]
    (odd : Odd (Module.finrank K L)) {c : K} (hc : ∀ z : K, z^2 ≠ c) :
    ∀ z : L, z^2 ≠ algebraMap K L c := by
  intro z h
  have nz : c ≠ 0 := fun e => hc 0 (by simp [e])
  have eq := congrArg (Algebra.norm K) h
  obtain ⟨k,hk⟩ := odd
  rw [map_pow,Algebra.norm_algebraMap,hk,pow_succ c, Nat.mul_comm 2 k,pow_mul] at eq
  apply hc (Algebra.norm K z / c^k)
  rw [div_pow,div_eq_iff (by positivity)]
  linear_combination eq

/-- An arbitrarily deep preimage retains a prescribed nonsquare. -/
theorem liftOdd {K : Type} [Field K] (P : K[X]) (h : Odd P.natDegree)
    {c : K} (hc : ∀ z : K, z^2 ≠ c) :
    ∃ A : K[X], ∃ ir : Irreducible A, letI := (⟨ir⟩ : Fact (Irreducible A))
      (∀ z : AdjoinRoot A, z^2 ≠ algebraMap K _ c) ∧
        aeval (AdjoinRoot.root A) P = 0 := by
  obtain ⟨A,ir,d,o⟩ := oddFactor P h
  let _ : Fact (Irreducible A) := ⟨ir⟩
  refine ⟨A,ir,descend ?_ hc,?_⟩
  · rwa [PowerBasis.finrank (AdjoinRoot.powerBasis ir.ne_zero),AdjoinRoot.powerBasis_dim]
  · rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero]
    exact d

/-- First hitting times distinguish all the points before a fixed point. -/
theorem count {K : Type} [Field K] {g : K → K} {z y : K} {n : ℕ}
    (fix : g y = y) (last : g^[n] z ≠ y) (hit : g^[n+1] z = y)
    {D : K → Prop} (hy : D y)
    (back : ∀ x, x ≠ y → D (g x) → D x)
    (P : K[X]) (p : P ≠ 0) (root : ∀ x, D x → P.eval x = 0) :
    n+1 ≤ P.natDegree := by
  classical
  have avoid (i : ℕ) (hi : i ≤ n) : g^[i] z ≠ y := by
    intro e
    apply last
    rw [← Nat.sub_add_cancel hi, Function.iterate_add_apply,e,Function.iterate_fixed fix]
  have allD (i : ℕ) (hi : i ≤ n+1) : D (g^[i] z) := by
    induction hi using Nat.decreasingInduction with
    | self => rwa [hit]
    | of_succ i h ih =>
      apply back _ (avoid _ (by omega))
      rwa [Function.iterate_succ_apply'] at ih
  have diff (i j : ℕ) (ij : i < j) (hj : j ≤ n) : g^[i] z ≠ g^[j] z := by
    intro e
    have eq := congrArg (g^[n+1-j]) e
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.sub_add_cancel
      (by omega : j ≤ n+1),hit] at eq
    exact avoid _ (by omega) eq
  have bd : (Finset.range (n+1)).card ≤ P.roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun i => g^[i] z)
    · intro i hi
      simp only [Finset.mem_coe,Finset.mem_range] at hi
      rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots p]
      exact root _ (allD i hi.le)
    intro i hi j hj eq
    simp only [Finset.mem_coe,Finset.mem_range] at hi hj
    rcases lt_trichotomy i j with a|a|a
    · exact (diff i j a (by omega) eq).elim
    · exact a
    · exact (diff j i a (by omega) eq.symm).elim
  rw [Finset.card_range] at bd
  exact bd.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))

def iteratePoly (G : Poly) : ℕ → Poly
  | 0 => X
  | n+1 => G.comp (iteratePoly G n)

theorem iterateEval {K : Type} [Field K] [Algebra ℚ K] (G : Poly) (n : ℕ) (z : K) :
    aeval z (iteratePoly G n) = (fun x : K => aeval x G)^[n] z := by
  induction n with
  | zero => simp [iteratePoly]
  | succ n ih => rw [iteratePoly,aeval_comp,ih,Function.iterate_succ_apply']

theorem iterateDegree {G : Poly} (g : G.natDegree = 3) (n : ℕ) :
    Odd (iteratePoly G n).natDegree := by
  induction n with
  | zero => simp [iteratePoly]
  | succ n ih =>
    rw [iteratePoly,natDegree_comp,g]
    exact Odd.mul (by decide) ih

abbrev Gauss := QuadraticAlgebra ℚ (-1) 0

local instance : Fact (∀ r : ℚ, r ^ 2 ≠ -1 + 0 * r) := ⟨fun r => by nlinarith⟩

/-- A square class that persists off y cannot mark a finite pole set if
one preimage of y is different from y and lies in the given field. -/
theorem obstruction {E : Type} [Field E] [Algebra ℚ E] {G P T : Poly} (g : G.natDegree = 3) (p : P ≠ 0)
    {y : ℚ} (fix : G.eval y = y)
    (seed : ∃ z : E, z ≠ algebraMap ℚ E y ∧ aeval z G = algebraMap ℚ E y)
    (uniq : ∀ u : ℚ, G.eval u = y → u = y)
    (py : P.eval y = 0) (no : ∀ z : E, z^2 ≠ algebraMap ℚ E (T.eval y))
    (step : ∀ (K : Type) [Field K] [Algebra ℚ K] (z : K), (∀ u : ℚ, z ≠ algebraMap ℚ K u) →
      aeval (aeval z G) P = 0 → (∀ w : K, w^2 ≠ aeval (aeval z G) T) →
      aeval z P = 0 ∧ ∀ w : K, w^2 ≠ aeval z T) : False := by
  obtain ⟨b,nb,hb⟩ := seed
  let n := P.natDegree
  let B := (iteratePoly G n).map (algebraMap ℚ E) - C b
  have o : Odd B.natDegree := by
    unfold B
    rw [natDegree_sub_C,natDegree_map]
    exact iterateDegree g n
  obtain ⟨A,ir,h⟩ := liftOdd B o no
  let _ : Fact (Irreducible A) := ⟨ir⟩
  let K := AdjoinRoot A
  let z : K := AdjoinRoot.root A
  let f := algebraMap E K
  let u := algebraMap ℚ K y
  let d (x : K) := aeval x G
  have ye : u = f (algebraMap ℚ E y) := IsScalarTower.algebraMap_apply ℚ E K _
  have reach : d^[n] z = f b := by
    have r : aeval z B = 0 := h.2
    unfold B at r
    rw [map_sub,aeval_C,aeval_map_algebraMap,iterateEval,sub_eq_zero] at r
    exact r
  have nex : d^[n] z ≠ u := by rw [reach,ye]; exact f.injective.ne nb
  have endp : d^[n+1] z = u := by
    rw [Function.iterate_succ_apply',reach,ye]
    exact (aeval_algebraMap_apply K b G).trans (congrArg f hb)
  have ev (W : Poly) : aeval u W = algebraMap ℚ K (W.eval y) :=
    eval₂_at_apply (algebraMap ℚ K) y
  have fixed : d u = u := (ev G).trans (congrArg (algebraMap ℚ K) fix)
  let D (x : K) := (x = u ∨ ∀ t : ℚ, x ≠ algebraMap ℚ K t) ∧
    aeval x P = 0 ∧ ∀ v : K, v^2 ≠ aeval x T
  have ini : D u := by
    refine ⟨Or.inl rfl,?_,?_⟩
    · rw [ev,py,map_zero]
    rw [ev,IsScalarTower.algebraMap_apply ℚ E K]
    exact h.1
  have back (t : K) (nt : t ≠ u) (hd : D (d t)) : D t := by
    have bad (a : ℚ) : t ≠ algebraMap ℚ K a := by
      intro e
      have j : d t = algebraMap ℚ K (G.eval a) := by
        rw [e]; exact eval₂_at_apply (algebraMap ℚ K) a
      rcases hd.1 with m|m
      · have k := uniq a ((algebraMap ℚ K).injective (j.symm.trans m))
        exact nt (by rw [e,k])
      exact m _ j
    exact ⟨Or.inr bad,step K t bad hd.2.1 hd.2.2⟩
  have bd := count fixed nex endp ini back
    (P.map (algebraMap ℚ K)) (map_ne_zero p) (fun x hx => by
      rw [eval_map_algebraMap]; exact hx.2.1)
  rw [natDegree_map] at bd
  exact Nat.not_succ_le_self _ bd

end
end SqBackward
#print axioms SqBackward.oddFactor
#print axioms SqBackward.descend
#print axioms SqBackward.liftOdd
#print axioms SqBackward.count
#print axioms SqBackward.iterateEval
#print axioms SqBackward.iterateDegree
#print axioms SqBackward.obstruction
