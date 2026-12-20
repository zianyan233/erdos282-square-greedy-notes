import BlockNorm

/-!
# Counting choices at the first cut of width 1/q

An odd prime shared with a single earlier root may leave one copy in
the denominator. It then supplies one digit instead of two. The last
root's remaining free cofactor participates in the congruence as well.
-/

namespace OMA.FirstCut
open Finset

/-- The two displayed roots are M*x and M*y. Every other root divides
V. Writing M = d*t, d occurs once in the denominator after reduction
and the part t does not occur. -/
theorem pair {ι : Type*} {s : Finset ι} {n : ι → ℕ} {p q d t M V x y : ℕ}
    (hM : 0 < M) (hV : 0 < V) (hx : 0 < x) (hy : 0 < y) (hq : 0 < q)
    (hm : M = d*t) (hc : M.Coprime q) (hv : M.Coprime V)
    (hn : ∀ i ∈ s, n i ∣ V)
    (he : (p:ℚ)/((d*q:ℕ):ℚ) =
      1/((M*x:ℕ):ℚ)^2 + 1/((M*y:ℕ):ℚ)^2 + ∑ i ∈ s, 1/(n i:ℚ)^2) :
    M*t ∣ x^2+y^2 := by
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at hm; omega)
  let L := M*x*y*V
  have hL : 0 < L := by unfold L; positivity
  have hz := BlockNorm.scaled hL (show L = 1*V*(M*x*y) by unfold L; ring) hn
  simp only [one_mul] at hz
  have ha : (L:ℚ)^2*(1/((M*x:ℕ):ℚ)^2) = ((y^2*V^2:ℕ):ℚ) := by
    unfold L
    push_cast
    field_simp
  have hb : (L:ℚ)^2*(1/((M*y:ℕ):ℚ)^2) = ((x^2*V^2:ℕ):ℚ) := by
    unfold L
    push_cast
    field_simp
  have hclear : p*L^2 = d*q*((x^2+y^2)*V^2 + BlockNorm.coeff s n V*(M*x*y)^2) := by
    have hh := congrArg (fun z : ℚ => (L:ℚ)^2*z) he
    rw [mul_add,mul_add,ha,hb,hz,← mul_div_assoc,
      div_eq_iff (show ((d*q:ℕ):ℚ) ≠ 0 by positivity),mul_comm _ (p:ℚ),mul_comm _ (↑(d*q:ℕ):ℚ),
      add_comm (↑(y^2*V^2:ℕ):ℚ),← Nat.cast_add,← add_mul] at hh
    exact_mod_cast hh
  have h : M^2 ∣ p*L^2 := dvd_mul_of_dvd_right
    (pow_dvd_pow_of_dvd (show M ∣ L from ⟨x*y*V,by unfold L;ring⟩) 2) _
  rw [hclear,show M^2 = d*(M*t) by rw [hm];ring, mul_assoc d q] at h
  have hm' : M*t ∣ M^2 := ⟨d,by rw [hm]; ring⟩
  have hcut := ((hc.pow_left 2).of_dvd_left hm').dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left hd h)
  have hout : M*t ∣ BlockNorm.coeff s n V*(M*x*y)^2 := hm'.trans
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (show M ∣ M*x*y from
      ⟨x*y,mul_assoc ..⟩) 2) _)
  exact ((hv.pow 2 2).of_dvd_left hm').dvd_of_dvd_mul_right
    ((Nat.dvd_add_left hout).mp hcut)

variable {ι : Type*} [DecidableEq ι] {s : Finset ι}

/-- Accumulate small groups until reaching the requested modulus. -/
theorem fill {f : ι → ℝ} {h : ℝ} (hh : 0 < h)
    (hsmall : ∀ i ∈ s, f i < h) (hall : h ≤ ∑ i ∈ s, f i) :
    ∃ r ⊆ s, h ≤ ∑ i ∈ r, f i ∧ ∑ i ∈ r, f i ≤ 2*h := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty] at hall; linarith
  | @insert i s hi ih =>
    by_cases hs : h ≤ ∑ j ∈ s, f j
    · obtain ⟨r,hr,hl,hu⟩ := ih (fun j hj ↦ hsmall j (mem_insert_of_mem hj)) hs
      exact ⟨r,hr.trans (subset_insert ..),hl,hu⟩
    refine ⟨insert i s,Subset.rfl,hall,?_⟩
    rw [sum_insert hi]
    linarith [hsmall i (mem_insert_self ..)]

/-- k is the shared weight, b the part with just one digit, z the
weight still to be specified in the last root (including shared parts).
Either one label can be recovered by divisors or revealing whole groups
gives the stated saving against the remaining product. -/
theorem select {k b : ι → ℝ} {K B Z : ℝ} (hk : K = ∑ i ∈ s, k i)
    (hb : B = ∑ i ∈ s, b i) (hZ : K ≤ Z)
    (h₀ : ∀ i ∈ s, 0 ≤ b i) (h₁ : ∀ i ∈ s, b i ≤ k i) :
    let H := min (Z/2-B/4) (2*K-B)
    (∃ i ∈ s, H ≤ k i) ∨
    ∃ r ⊆ s, H ≤ ∑ i ∈ r, (2*k i-b i) ∧ H ≤ Z-∑ i ∈ r, k i := by
  intro H
  have hb0 : 0 ≤ B := hb ▸ sum_nonneg h₀
  have hbk : B ≤ K := by rw [hk,hb]; exact sum_le_sum h₁
  have h₁' : H ≤ Z/2-B/4 := min_le_left ..
  have h₂' : H ≤ 2*K-B := min_le_right ..
  by_cases hi : ∃ i ∈ s, H ≤ k i
  · exact Or.inl hi
  right
  push Not at hi
  by_cases hh : 0 < H
  · by_cases hx : ∃ i ∈ s, H ≤ 2*k i-b i
    · obtain ⟨i,his,hi'⟩ := hx
      refine ⟨{i},singleton_subset_iff.mpr his,by simpa using hi',?_⟩
      rw [sum_singleton]
      linarith [hi i his]
    push Not at hx
    have ht : H ≤ ∑ i ∈ s, (2*k i-b i) := by
      rw [sum_sub_distrib,← mul_sum,← hk,← hb]
      exact h₂'
    obtain ⟨r,hr,hl,hu⟩ := fill hh hx ht
    refine ⟨r,hr,hl,?_⟩
    have hsub : ∑ i ∈ r, b i ≤ B := by
      rw [hb]
      exact sum_le_sum_of_subset_of_nonneg hr (fun i h _ ↦ h₀ i h)
    rw [sum_sub_distrib,← mul_sum] at hu
    linarith
  refine ⟨∅,empty_subset _,?_,?_⟩ <;> rw [sum_empty] <;> linarith

/-- U is the earlier free weight and D is the outside denominator
weight. The count drops below a full q choices whenever D < 2 log q
with fixed slack, since U+K ≤ log q + O(1) at the first cut. -/
theorem price {U K B Z D : ℝ} (hB : 0 ≤ B) (hb : B ≤ K)
    (hd : 2*U+2*(Z-K)+B ≤ D) :
    U+Z-min (Z/2-B/4) (2*K-B) ≤ max ((U+K)/2+D/4) (D/2) := by
  rcases le_total (Z/2-B/4) (2*K-B) with h|h
  · rw [min_eq_left h]; exact le_max_of_le_left (by linarith)
  rw [min_eq_right h]; exact le_max_of_le_right (by linarith)

/-- Two independent counts balance the earlier powerful part J. Q bounds
both the log grid size and the log of the earlier product, up to
lower-order terms. -/
theorem combine {U K B Z D Q J : ℝ} (hB : 0 ≤ B) (hb : B ≤ K)
    (hd : 2*U+2*(Z-K)+B ≤ D) (hp : J+U+K ≤ Q) :
    min (Q-J/2) (J/2+U+Z-min (Z/2-B/4) (2*K-B)) ≤ Q/2+D/4 := by
  have h := price hB hb hd
  rcases le_total ((U+K)/2+D/4) (D/2) with hs|hs
  · rw [max_eq_right hs] at h
    rcases le_total (Q-J/2) (Q/2+D/4) with hl|hl
    · exact min_le_of_left_le hl
    exact min_le_of_right_le (by linarith)
  rw [max_eq_left hs] at h
  exact min_le_of_right_le (by linarith)

end OMA.FirstCut
