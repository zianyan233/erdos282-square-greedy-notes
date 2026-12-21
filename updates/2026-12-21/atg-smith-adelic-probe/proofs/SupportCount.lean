import SupportPrice

/-!
# A finite sharing threshold for stopping families

An upper bound on the number of inputs needs no bound on terminal height
if we can bound the Euler product of the shared support. Only the first-cut
prefix needs to use that support.
-/

open Finset Real
noncomputable section
namespace SquareProbe

variable {q a i j k X Y : ℕ} {P w I D : Finset ℕ} {x : ℚ} {σ : ℝ}

theorem spacing_arith (hj : 0 < j) (he : 1 / (j : ℚ) ^ 2 ≤ x)
    (hh : x * (i : ℚ) ^ 3 < 4) : i ^ 3 < 4 * j ^ 2 := by
  have ht : 1 / (j : ℚ) ^ 2 * (i : ℚ) ^ 3 < 4 :=
    (mul_le_mul_of_nonneg_right he (by positivity)).trans_lt hh
  rw [one_div, inv_mul_lt_iff₀ (by positivity), mul_comm ((j : ℚ) ^ 2)] at ht
  exact_mod_cast ht

theorem value_lower (hj : j ∈ P) : 1 / (j : ℚ) ^ 2 ≤ value P := by
  unfold value
  exact single_le_sum (f := fun n : ℕ => 1 / (n : ℚ) ^ 2) (fun _ _ => by positivity) hj

theorem Trace.spacing (h : Trace x w) (hi : i ∈ w) (hj : j ∈ w) (hij : i < j) :
    i ^ 3 < 4 * j ^ 2 :=
  spacing_arith (Nat.zero_lt_of_lt hij)
    (value_lower (show j ∈ w.filter (fun n => i < n) from mem_filter.mpr ⟨hj, hij⟩)) (h.tail hi)

theorem Trace.two_steps (h : Trace x w) (hi : i ∈ w) (hj : j ∈ w) (hk : k ∈ w)
    (hij : i < j) (hjk : j < k) : i ^ 2 < 4 * k := by
  have h₁ := h.spacing hi hj hij
  have h₂ := h.spacing hj hk hjk
  have h₃ : 4 * (i ^ 2) ^ 4 < 4 * (4 * k) ^ 4 := by
    calc
      _ ≤ i * (i ^ 2) ^ 4 := Nat.mul_le_mul_right _ (h.roots _ hi)
      _ = (i ^ 3) ^ 3 := by ring
      _ < (4 * j ^ 2) ^ 3 := Nat.pow_lt_pow_left h₁ (by decide)
      _ = 4 ^ 3 * (j ^ 3) ^ 2 := by ring
      _ ≤ 4 ^ 3 * (4 * k ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂.le 2)
      _ = _ := by ring
  by_contra! hl
  exact h₃.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))

theorem Trace.large (h : Trace x w) (hs : P ⊆ w) (hc : 2 * k + 5 ≤ P.card) :
    ∃ n ∈ P, 4 * 2 ^ (2 ^ k) ≤ n := by
  induction k generalizing P with
  | zero =>
    by_contra! he
    have hsub : P ⊆ Icc 4 7 := by
      intro i hi
      have hb := he i hi
      exact mem_Icc.mpr ⟨h.roots _ (hs hi), by norm_num at hb; omega⟩
    have hu := card_le_card hsub
    rw [Nat.card_Icc] at hu
    omega
  | succ k ih =>
    have hn : P.Nonempty := card_pos.mp (by omega)
    let m := P.max' hn
    have hm : m ∈ P := max'_mem _ _
    have hmc := card_erase_of_mem hm
    have hn' : (P.erase m).Nonempty := card_pos.mp (by omega)
    let l := (P.erase m).max' hn'
    have hl : l ∈ P.erase m := max'_mem _ _
    have hlc := card_erase_of_mem hl
    obtain ⟨n, h₁, h₂⟩ := ih (P := (P.erase m).erase l)
      (fun _ hn => hs (mem_of_mem_erase (mem_of_mem_erase hn))) (by omega)
    have hnl : n < l := lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase h₁))
      (mem_erase.mp h₁).1
    have hlm : l < m := lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase hl))
      (mem_erase.mp hl).1
    have he := h.two_steps (hs (mem_of_mem_erase (mem_of_mem_erase h₁)))
      (hs (mem_of_mem_erase hl)) (hs hm) hnl hlm
    have h₃ := (Nat.pow_le_pow_left h₂ 2).trans he.le
    rw [mul_pow] at h₃
    refine ⟨m, hm, ?_⟩
    rw [pow_succ, pow_mul]
    omega

theorem cut_card (hq : 0 < q) (hsm : x ≤ 1 / 12) (h : Trace x w) (hs : P ⊆ w)
    (hc : Cut x q P X) (hk : q < 2 ^ (2 ^ k)) : P.card ≤ 2 * k + 4 := by
  by_contra! hn
  obtain ⟨n, hnP, hn'⟩ := h.large hs (show 2 * k + 5 ≤ P.card by omega)
  have hb : (4 : ℚ) ^ (P.erase n).card ≤ ∏ i ∈ P.erase n, (i : ℚ) := by
    rw [← prod_const]
    refine prod_le_prod (fun _ _ => by norm_num) fun i hi => ?_
    exact_mod_cast h.roots i (hs (mem_of_mem_erase hi))
  have he : (n : ℚ) * 4 ^ (P.erase n).card ≤ load P := by
    exact (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans_eq
      (mul_prod_erase P (fun i => (i : ℚ)) hnP)
  have hp : 0 ≤ load P := by unfold load; positivity
  have hu := (mul_le_mul_of_nonneg_right hc.lb hp).trans
    (hc.ub.trans (mul_le_mul_of_nonneg_left
      (hsm.trans (by norm_num : (1 : ℚ) / 12 ≤ 1)) (by positivity)))
  rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one] at hu
  have hc' : P.card = (P.erase n).card + 1 := (card_erase_add_one hnP).symm
  rw [hc', pow_succ] at hu
  have hu' : (n : ℚ) ≤ 4 * q := by
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℚ) < 4 ^ (P.erase n).card)
    exact (he.trans hu).trans_eq (by ring)
  have hu'' : n ≤ 4 * q := by exact_mod_cast hu'
  omega

/-- A common dictionary for the first-cut roots suffices. The prime set,
crossing scale, and interpolation exponent can all be chosen after the traces. -/
theorem support_count (hq : 0 < q) (hk : q < 2 ^ (2 ^ k)) (hY : 0 < Y)
    (hD : ∀ p ∈ D, Nat.Prime p) (hs : 0 < σ) (ht : σ ≤ 1)
    (hsm : ∀ i ∈ I, (i : ℚ) / q ≤ 1 / 12)
    (ha : ∀ i ∈ I, ∃ (w P : Finset ℕ) (X : ℕ),
      Trace ((i : ℚ) / q) w ∧ P ⊆ w ∧ X ∈ w ∧ Cut ((i : ℚ) / q) q P X ∧
      ∀ n ∈ insert X P, n.primeFactors ⊆ D) :
    (I.card : ℝ) ≤ supportPrice q Y (2 * k + 4) D σ := by
  choose! w S Z h using ha
  let A := I.biUnion fun i => insert (Z i) (S i)
  have hA (n : ℕ) (hn : n ∈ A) : n ≠ 0 ∧ n.primeFactors ⊆ D := by
    obtain ⟨i, hi, hni⟩ := mem_biUnion.mp hn
    obtain ⟨hw, hP, hX, _, hd⟩ := h i hi
    have h₄ := hw.roots n ((insert_subset hX hP) hni)
    exact ⟨by omega, hd _ hni⟩
  refine le_trans ?_ (price_le_support q (2 * k + 4) hY hD hs ht hA)
  refine finite_count hq hY S (X := Z) ?_ hsm (fun i hi => (h i hi).2.2.2.1)
    (fun i hi => mem_biUnion.mpr ⟨i, hi, mem_insert_self _ _⟩) ?_
    (euler_one hD hs) hs.le ht
  · intro i hi
    apply prod_pos
    intro n hn
    have hp := (h i hi).1.roots _ ((h i hi).2.1 hn)
    exact_mod_cast (show 0 < n by omega)
  · intro i hi
    obtain ⟨hw, hP, _, hc, _⟩ := h i hi
    exact ⟨fun _ hn => mem_biUnion.mpr ⟨i, hi, mem_insert_of_mem hn⟩,
      cut_card hq (hsm i hi) hw hP hc hk⟩

end SquareProbe
