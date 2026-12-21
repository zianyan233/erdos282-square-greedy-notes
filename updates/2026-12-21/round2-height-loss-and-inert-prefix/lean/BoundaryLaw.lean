import Blocks

/-! A finite-exception law and a finite-prefix test for genuine strict orbits. -/
namespace SqBoundaryLaw
open Polynomial SqHeight SqOrbit SqProjective SqFour SqBlocks Filter SqInertStrictOrbit
noncomputable section

variable {n : ℕ → ℕ} {r x : ℕ → ℚ} {G H : Poly} {h a m : ℕ}

def Hit (a m i : ℕ) : Prop :=
  orbR a m i = 1/((orbN a m i-1:ℕ):ℚ)^2

theorem equalOrFinite {y z : ℕ → ℚ} (inj : Function.Injective x)
    (s : Form x y) (t : Form x z) :
    (∀ i, y i = z i) ∨ (∀ᶠ i in atTop, y i ≠ z i) := by
  obtain ⟨A,B,ab⟩ := s
  obtain ⟨P,Q,pq⟩ := t
  let M := A*Q-P*B
  have e (i : ℕ) : M.eval (x i) = 0 ↔ y i = z i := by
    have b := regular ab i
    have q := regular pq i
    unfold M
    rw [eval_sub,eval_mul,eval_mul,ab.2,pq.2,
      show y i*B.eval (x i)*Q.eval (x i)-z i*Q.eval (x i)*B.eval (x i) =
        (y i-z i)*(B.eval (x i)*Q.eval (x i)) by ring,
      mul_eq_zero,or_iff_left (mul_ne_zero b q),sub_eq_zero]
  by_cases z : M = 0
  · exact Or.inl (fun i => (e i).mp (by rw [z,eval_zero]))
  exact Or.inr ((SqRecover.avoid inj z).mono fun i hn he => hn ((e i).mpr he))

theorem boundaryForm {j : ℕ → ℕ} (np : ∀ i, 1 < n (j i))
    (s : Form x (fun i => (n (j i):ℚ))) :
    Form x (fun i => 1/((n (j i)-1:ℕ):ℚ)^2) := by
  obtain ⟨P,Q,rep⟩ := s
  have ev (i : ℕ) : (P-Q).eval (x i) = ((n (j i)-1:ℕ):ℚ)*Q.eval (x i) := by
    rw [eval_sub,rep.2,Nat.cast_sub (np i).le,Nat.cast_one]; ring
  apply reduce (A := Q^2) (B := (P-Q)^2)
  · intro i
    rw [eval_pow,ev]
    exact pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.mpr (by have := np i; omega))
      (regular rep i))
  intro i
  have z : (0:ℚ) < ((n (j i)-1:ℕ):ℚ) := Nat.cast_pos.mpr (by have := np i; omega)
  rw [eval_pow,eval_pow,ev]
  field_simp

theorem phaseLaw (ap : 0 < a) (mp : 0 < m) (h6 : 6 ≤ orbN a m 0)
    (hp : 0 < h) (tr : Represents G H x (fun i => x (i+1)))
    (out : SqMulti.Emits x (orbN a m) h) (j : ℕ) :
    (∀ i, Hit a m (h*i+j)) ∨ (∀ᶠ i in atTop, ¬ Hit a m (h*i+j)) := by
  have g := strict ap mp h6
  have root := outputs hp tr out j
  have big (i : ℕ) : 1 < orbN a m (h*i+j) := by
    have := (orb_gap_two_of_ge_six ap h6 (h*i+j)).1
    omega
  have inj : Function.Injective x := by
    obtain ⟨A,B,e⟩ := root
    apply injective e
    intro i k d
    exact Nat.eq_of_mul_eq_mul_left hp
      (Nat.add_right_cancel (g.inc.injective (Nat.cast_injective d)))
  exact equalOrFinite inj (automatic g hp tr out j)
    (boundaryForm (j := fun i => h*i+j) big root)

/-- Infinitely many hits force a whole progression, starting in the first block. -/
theorem recurrent (ap : 0 < a) (mp : 0 < m) (h6 : 6 ≤ orbN a m 0)
    (hp : 0 < h) (tr : Represents G H x (fun i => x (i+1)))
    (out : SqMulti.Emits x (orbN a m) h) :
    (∃ j < h, ∀ i, Hit a m (h*i+j)) ∨ (∀ᶠ t in atTop, ¬ Hit a m t) := by
  by_cases z : ∃ j < h, ∀ i, Hit a m (h*i+j)
  · exact Or.inl z
  right
  have each (j : Fin h) : ∀ᶠ i in atTop, ¬ Hit a m (h*i+j.val) :=
    (phaseLaw ap mp h6 hp tr out j).resolve_left (fun e => z ⟨j,j.isLt,e⟩)
  obtain ⟨k,b⟩ := eventually_atTop.mp (eventually_all.mpr each)
  filter_upwards [eventually_ge_atTop (h*k)] with t ht
  have v := b (t/h) ((Nat.le_div_iff_mul_le hp).mpr (by rwa [Nat.mul_comm]))
    ⟨t%h,Nat.mod_lt _ hp⟩
  simpa only [Nat.div_add_mod] using v

/-- This tests the first block, even though isolated later hits are allowed. -/
theorem disproof_of_clear_block (ap : 0 < a) (mp : 0 < m) (h6 : 6 ≤ orbN a m 0)
    (hp : 0 < h) (tr : Represents G H x (fun i => x (i+1)))
    (out : SqMulti.Emits x (orbN a m) h)
    (clear : ∀ j < h, ¬ Hit a m j) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  have ev := (recurrent ap mp h6 hp tr out).resolve_left (by
    rintro ⟨j,hj,all⟩
    exact clear j hj (by simpa using all 0))
  apply disproof_of_parametric_hit_avoidance ap mp h6
  obtain ⟨k,b⟩ := eventually_atTop.mp ev
  filter_upwards [eventually_ge_atTop k] with i hi
  have := (orb_gap_two_of_ge_six ap h6 (i+1)).1
  exact lt_of_le_of_ne (orbR_hi ap mp (i+1) (by omega)) (b _ (by omega))

/-- Only roots strictly before the last phase of block zero are counted.
There is no test on the multiplicities after this prefix. -/
theorem disproof_of_inert_block {p : ℕ} (prime : p.Prime) (mod4 : p%4 = 3) (large : 31 ≤ p)
    (hp : 0 < h) (tr : Represents G H x (fun i => x (i+1)))
    (out : SqMulti.Emits x (orbN p p) h)
    (sparse : ((Finset.range (h-1)).filter (fun i => p ∣ orbN p p i)).card ≤ 1) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  obtain ⟨_,h6,b0,_⟩ := inert_seed_init prime large
  apply disproof_of_clear_block prime.pos prime.pos h6 hp tr out
  intro j hj hit
  cases j with
  | zero => exact b0.ne hit
  | succ j =>
    have two := inert_hit_requires_two_prefix_multiples prime mod4 large j hit
    have l := Finset.card_le_card (Finset.filter_subset_filter (fun i => p ∣ orbN p p i)
      (Finset.range_mono (show j+1 ≤ h-1 by omega)))
    omega

end
end SqBoundaryLaw
