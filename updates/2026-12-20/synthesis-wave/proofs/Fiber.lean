import FinalFive

/-!
# Recovering the simple part of a solitary product

Fix the normalized final pair, all the other parts of the earlier
roots, and the powerful part of the solitary product. The remaining
simple factors form one group per earlier root. Revealing a group
restricts the product of all still unknown groups modulo its square.
-/

namespace OMA.Fiber
open Finset OMA.TerminalLCM

variable {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {n d h : ι → ℕ} {i j : ι} {P q W H D Z U Q b c F L : ℕ}

/-- The denominator belongs entirely to the complementary scale. -/
theorem outside (hq : q ∣ H^2) (hH : H = D*W) (hc : q.Coprime D) : q ∣ W^2 := by
  rw [hH,mul_pow] at hq
  exact (hc.pow_right 2).dvd_of_dvd_mul_left hq

/-- Clear the prefix and normalize the two terminal terms. U denotes
the product of the simple groups, Z the powerful part. -/
theorem prefix_scale (hij : i ≠ j) (hdis : Disjoint s {i,j}) (hq : q ≠ 0)
    (hL : L ≠ 0) (hscale : L = U*Z*W*Q) (hqW : q ∣ W^2)
    (hn : ∀ k ∈ s ∪ {i,j}, n k ≠ 0)
    (he : (P:ℚ)/q = ∑ k ∈ s ∪ {i,j}, 1/(n k:ℚ)^2)
    (hb : L = n i*b) (hc : L = n j*c)
    (hpre : ∀ k ∈ s, L = n k*(h k*(U/d k))) :
    U^2 ∣ (∑ k ∈ s, (h k*(U/d k))^2) + (b^2+c^2) := by
  have hd : ∀ k ∈ s ∪ {i,j}, n k ∣ L := by
    intro k hk
    rcases mem_union.mp hk with h|h
    · exact ⟨_,hpre k h⟩
    · simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact ⟨b,hb⟩
      · exact ⟨c,hc⟩
  have heq := OMA.TerminalLCM.clear hq hL hd he
  have hsum : (∑ k ∈ s, (L/n k)^2) = ∑ k ∈ s, (h k*(U/d k))^2 := by
    refine sum_congr rfl fun k hk => ?_
    rw [Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero (hn k (mem_union_left _ hk))) (hpre k hk)]
  rw [sum_union hdis,sum_pair hij,
    Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero (hn i (by simp))) hb,
    Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero (hn j (by simp))) hc,hsum] at heq
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hq)
  rw [heq,hscale,show U*Z*W*Q = W*U*(Z*Q) by ring, mul_pow, mul_pow W]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (mul_dvd_mul_right hqW _) _) _

/-- A whole group divides the fixed positive norm left when all
other groups are known. -/
theorem isolate (hi : i ∈ s)
    (hp : U^2 ∣ (∑ k ∈ s, (h k*(U/d k))^2)+F)
    (hu : d i ∣ U) (hd : ∀ k ∈ s, k ≠ i → d i * d k ∣ U) :
    (d i)^2 ∣ (h i*(U/d i))^2 + F := by
  have ht := (pow_dvd_pow_of_dvd hu 2).trans hp
  have hz : (d i)^2 ∣ ∑ k ∈ s.erase i, (h k*(U/d k))^2 := by
    apply dvd_sum
    intro k hk
    obtain ⟨hk',hks⟩ := mem_erase.mp hk
    have hpair := hd k hks hk'
    by_cases he : d k = 0
    · simp [he]
    apply pow_dvd_pow_of_dvd _ 2
    apply dvd_mul_of_dvd_right
    exact (Nat.dvd_div_iff_mul_dvd ((dvd_mul_left _ _).trans hpair)).mpr
      (by rwa [mul_comm])
  rw [← sum_erase_add _ _ hi, add_assoc] at ht
  exact (Nat.dvd_add_right hz).mp ht

/-- With known subproduct B, write U=B*X. For an assigned d|B, the
coefficient in the congruence is h*(B/d), coprime to d. -/
theorem regroup {B X r h : ℕ} (hd : r ∣ B)
    (hi : r^2 ∣ (h*(B*X/r))^2 + F) :
    r^2 ∣ (h*(B/r))^2 * X^2 + F := by
  rw [Nat.mul_div_right_comm hd,← mul_assoc,mul_pow] at hi
  exact hi

/-- Two completions have the same squared residue, with no need to
choose a sign in advance. -/
theorem residue {A X Y r : ℕ} (hc : r.Coprime A)
    (hx : r^2 ∣ A^2*X^2+F) (hy : r^2 ∣ A^2*Y^2+F) :
    X^2 ≡ Y^2 [MOD r^2] := by
  have ht : A^2*X^2+F ≡ A^2*Y^2+F [MOD r^2] :=
    (Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm
  exact Nat.ModEq.cancel_left_of_coprime (hc.pow 2 2).gcd_eq_one
    (Nat.ModEq.add_right_cancel' _ ht)

/-- Combine the moduli without a loss. -/
theorem join {A B X Y : ℕ} (hc : A.Coprime B)
    (hx : X^2 ≡ Y^2 [MOD A^2]) (hy : X^2 ≡ Y^2 [MOD B^2]) :
    X^2 ≡ Y^2 [MOD (A*B)^2] := by
  rw [mul_pow]
  exact (Nat.modEq_and_modEq_iff_modEq_mul (hc.pow 2 2)).mp ⟨hx,hy⟩

/-- Either one large group can be left until the end or a collection
of whole groups has between one quarter and one half of the weight. -/
theorem balance {w : ι → ℝ} {y : ℝ} (hy : 0 < y) (hs : y ≤ ∑ i ∈ s, w i) :
    (∃ i ∈ s, y/2 ≤ w i) ∨
      ∃ t ⊆ s, y/4 ≤ ∑ i ∈ t, w i ∧ (∑ i ∈ t, w i) ≤ y/2 := by
  by_cases hx : ∃ i ∈ s, y/4 ≤ w i
  · obtain ⟨i,hi,h⟩ := hx
    rcases le_total (y/2) (w i) with ht|ht
    · exact Or.inl ⟨i,hi,ht⟩
    exact Or.inr ⟨{i},singleton_subset_iff.mpr hi,by simpa,by simpa⟩
  right
  push Not at hx
  have hq : y/4 ≤ ∑ i ∈ s, w i := by linarith
  clear hs
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty] at hq; linarith
  | @insert i s hi ih =>
    by_cases ht : y/4 ≤ ∑ k ∈ s, w k
    · obtain ⟨t,hsub,h₁,h₂⟩ := ih (fun j hj => hx j (mem_insert_of_mem hj)) ht
      exact ⟨t,hsub.trans (subset_insert ..),h₁,h₂⟩
    refine ⟨insert i s,Subset.rfl,hq,?_⟩
    rw [sum_insert hi]
    linarith [hx i (mem_insert_self ..)]

theorem cost {y t z : ℝ} (h₁ : y/4 ≤ t) (h₂ : t ≤ y/2) :
    z/2 + t + max (y-3*t) 0 ≤ (y+z)/2 := by
  rcases le_total (y-3*t) 0 with h|h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

end OMA.Fiber
