import Uniform

/-! The inert-prime test for short multi-output models requires no
congruence hypothesis on any iterate of the strict continuation. -/
namespace SqInertPrefix
open SqInertStrictOrbit SqBoundaryLaw SqHeight Finset

theorem firstTwo {p : ℕ} (hp : p.Prime) (large : 31 ≤ p) :
    orbN p p 0 < p ∧ orbN p p 1 < p := by
  let n := orbN p p 0
  let k := orbN p p 1
  have h6 : 6 ≤ n := (inert_seed_init hp large).2.1
  have lo : (n-1)^2 ≤ p := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [← sq]
    exact orb_floor_bound hp.pos 0
  have up : p < n^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    rw [← sq]
    exact orb_ceiling 0 (orbA_pos (M₀ := p) hp.pos 0)
  have ne : n^2 ≠ p+1 := by
    intro e
    have eq : (n-1)*(n+1) = p := by
      have a : n-1+1 = n := by omega
      nlinarith
    have alt := hp.eq_one_or_self_of_dvd (n-1) (Dvd.intro (n+1) eq)
    rcases alt with l|l
    · omega
    rw [l] at eq
    nlinarith
  have small : 2*n^2 ≤ 3*p := by
    have a : n-1+1 = n := by omega
    nlinarith [show 5 ≤ n-1 by omega]
  have np : n < p := by nlinarith
  refine ⟨np,?_⟩
  by_contra! bad
  change p ≤ k at bad
  have d : 2*p ≤ orbA p p 1 := by
    have t : orbA p p 1+p^2=p*n^2 := orbA_step hp.pos 0
    nlinarith [Nat.mul_le_mul_left p (show p+2 ≤ n^2 by omega)]
  have b : 2*p*(p-1)^2 ≤ (p*n)^2 :=
    (Nat.mul_le_mul d (Nat.pow_le_pow_left (Nat.sub_le_sub_right bad 1) 2)).trans
      (orb_floor_bound hp.pos 1)
  have e : 2*(p-1)^2 ≤ p*n^2 := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    nlinarith
  have a : p-1+1 = p := by omega
  nlinarith [Nat.mul_le_mul_left p small,show 30 ≤ p-1 by omega]

theorem sparsePrefix {p h : ℕ} (hp : p.Prime) (large : 31 ≤ p) (short : h ≤ 4) :
    ((range (h-1)).filter (fun i => p ∣ orbN p p i)).card ≤ 1 := by
  have pair := firstTwo hp large
  have force (i : ℕ) (b : i < h-1) (d : p ∣ orbN p p i) : i = 2 := by
    have t := Nat.le_of_dvd (orbN_pos p p i) d
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | e
    · exact (pair.1.not_ge t).elim
    · exact (pair.2.not_ge t).elim
    exact e
  refine card_le_one_iff.mpr (@fun i j hi hj => ?_)
  exact (force _ (mem_range.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2).trans
    (force _ (mem_range.mp (mem_filter.mp hj).1) (mem_filter.mp hj).2).symm

theorem positiveFour {p : ℕ} (hp : p.Prime) (mod4 : p%4 = 3) (large : 31 ≤ p) :
    ∀ t ≤ 3, 0 < Erdos282.greedyUnitFractionRem {n : ℕ | IsSquare n} (1/(p:ℚ)) t :=
  fun t ht => (inert_orbit_pos_of_at_most_one_mult hp mod4 large 3
    (sparsePrefix hp large (h := 4) le_rfl) t ht).2

/-- It suffices to realize the root word. No tail, hit avoidance,
or all-time multiplicity assumption appears here. -/
theorem shortModel {p h : ℕ} {x : ℕ → ℚ} {G H : Poly}
    (hp : p.Prime) (mod4 : p%4 = 3) (large : 31 ≤ p) (pos : 0 < h) (short : h ≤ 4)
    (tr : Represents G H x (fun i => x (i+1))) (out : SqMulti.Emits x (orbN p p) h) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) :=
  disproof_of_inert_block hp mod4 large pos tr out (sparsePrefix hp large short)

end SqInertPrefix
