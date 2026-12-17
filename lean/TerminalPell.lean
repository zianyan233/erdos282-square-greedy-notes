import FormalConjectures.ErdosProblems.«282»

/-!
# An unbounded family of three-term greedy inputs

This family realizes the relaxed incoming-denominator bound with a full
power of room. It makes no assertion that these tails can be reached
from a prescribed earlier input.
-/

namespace OMA.TerminalPell

open Erdos282

/-- Multiplication by 99 + 70 √2 preserves the negative Pell equation and
fixes the first coefficient modulo 7. -/
theorem parameters (B : ℕ) :
    ∃ a b : ℕ, B < a ∧ 0 < b ∧ a^2 + 1 = 2*b^2 ∧ a % 7 = 1 := by
  induction B with
  | zero => exact ⟨1,1,by decide⟩
  | succ B ih =>
    obtain ⟨a,b,ha,hb,hpell,h7⟩ := ih
    refine ⟨99*a+140*b,70*a+99*b,by omega,by omega,?_,by omega⟩
    nlinarith only [hpell]

/-- Cubing a negative Pell unit gives another negative Pell unit. -/
theorem cube {a b : ℕ} (h : a^2 + 1 = 2*b^2) :
    (a*(4*a^2+3))^2 + 1 = 2*(b*(4*a^2+1))^2 := by
  rw [mul_pow b, ← mul_assoc 2, ← h]
  ring

theorem small_tail {n : ℕ} (hn : 1 < n) {r : ℚ} (hr : r ≤ 1/(n:ℚ)^3) :
    1/(n:ℚ)^2+r < 1/((n:ℚ)-1)^2 := by
  have hnr : (1:ℚ) < n := by exact_mod_cast hn
  have hnr' : (0:ℚ) < n-1 := by linarith
  apply lt_of_le_of_lt (add_le_add_right hr _)
  field_simp
  nlinarith

/-- Strict upper bound and weak lower bound identify the greedy square,
also when equality gives the last subtraction. -/
theorem choose {A : Set ℕ} {x : ℚ} {k : ℕ}
    (ha : A ⊆ {n | IsSquare n}) (hmem : k^2 ∈ A) (hk : 1 < k)
    (hx : 1/(k:ℚ)^2 ≤ x) (hm : x < 1/((k:ℚ)-1)^2) :
    sInf {n : ℕ | n ∈ A ∧ 1/x ≤ (n:ℚ)} = k^2 := by
  have hkr : 1 < (k : ℚ) := by exact_mod_cast hk
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hx
  apply IsLeast.csInf_eq
  refine ⟨⟨hmem, ?_⟩, ?_⟩
  · push_cast
    rw [div_le_iff₀ hp, mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hx
  · rintro n ⟨hn, hl⟩
    obtain ⟨j, rfl⟩ := ha hn
    rw [← pow_two] at hl ⊢
    by_contra! h
    have hj : j < k := by nlinarith
    have hj' : (j : ℚ) + 1 ≤ k := by exact_mod_cast hj
    have hsq : (j : ℚ)^2 ≤ ((k : ℚ) - 1)^2 := by
      gcongr
      linarith
    push_cast at hl
    have ht := (div_le_iff₀ hp).mp hl
    have hu := (lt_div_iff₀ (by positivity)).mp hm
    nlinarith [mul_le_mul_of_nonneg_right hsq hp.le]

theorem greedy_triple {n g m : ℕ} {r s : ℚ} (hn : 1 < n) (hg : n < g)
    (hm : g < m) (hr : r = 1/(n:ℚ)^2 + s)
    (hs : s = 1/(g:ℚ)^2 + 1/(m:ℚ)^2)
    (hr' : s ≤ 1/(n:ℚ)^3) (hs' : 1/(m:ℚ)^2 ≤ 1/(g:ℚ)^3) :
    greedyUnitFractionRem {d | IsSquare d} r 0 = s ∧
    greedyUnitFractionRem {d | IsSquare d} r 1 = 1/(m:ℚ)^2 ∧
    greedyUnitFractionRem {d | IsSquare d} r 2 = 0 := by
  let A : Set ℕ := {d | IsSquare d}
  let B := A \ {n^2}
  let C := B \ {g^2}
  have hg0 : 0 < g := by omega
  have hmpos : 0 < m := by omega
  have hs0 : 0 < s := by rw [hs]; positivity
  have hr0 : 0 < r := by rw [hr]; positivity
  have h1 := choose (x:=r) (A:=A) Set.Subset.rfl ⟨n,pow_two n⟩ hn
    (by rw [hr]; linarith) (by rw [hr]; exact small_tail hn hr')
  have hgb : g^2 ∈ B := ⟨⟨g,pow_two _⟩,(Nat.pow_lt_pow_left hg (by decide : 2 ≠ 0)).ne'⟩
  have h2 := choose (x:=s) (A:=B) (fun _ h => h.1) hgb (hn.trans hg)
    (by rw [hs]; exact le_add_of_nonneg_right (by positivity))
    (by rw [hs]; exact small_tail (hn.trans hg) hs')
  have hmc : m^2 ∈ C :=
    ⟨⟨⟨m,pow_two _⟩,(Nat.pow_lt_pow_left (hg.trans hm) (by decide : 2 ≠ 0)).ne'⟩,
      (Nat.pow_lt_pow_left hm (by decide : 2 ≠ 0)).ne'⟩
  have h3 := choose (x:=1/(m:ℚ)^2) (A:=C) (fun _ h => h.1.1) hmc
    ((hn.trans hg).trans hm) le_rfl
    (by simpa using small_tail ((hn.trans hg).trans hm) (r:=0) (by positivity))
  have hrsub : r - 1/(n:ℚ)^2 = s := by rw [hr]; ring
  have hssub : s - 1/(g:ℚ)^2 = 1/(m:ℚ)^2 := by rw [hs]; ring
  have hm0 : 0 < 1/(m:ℚ)^2 := by positivity
  change greedyUnitFractionRem A r 0 = s ∧ greedyUnitFractionRem A r 1 = 1/(m:ℚ)^2 ∧
    greedyUnitFractionRem A r 2 = 0
  dsimp [C,B] at h2 h3
  simp only [greedyUnitFractionRem, if_neg hr0.not_ge, h1, Nat.cast_pow, hrsub, if_neg hs0.not_ge,
    h2, hssub, if_neg hm0.not_ge, h3, sub_self, and_self]

theorem den_bound (P Q : ℕ) (hQ : 0 < Q) : ((P:ℚ)/Q).den ≤ Q := by
  apply Nat.le_of_dvd hQ
  apply Int.natCast_dvd_natCast.mp
  simpa [Rat.divInt_eq_div] using Rat.den_dvd (P:ℤ) (Q:ℤ)

/-- The three roots n, g, gA come from a cubed Pell unit. For arbitrarily
large first roots, their reduced incoming denominator is below 86 n³.
In particular it is below the relaxed target 2 n⁴. -/
theorem triples (B : ℕ) :
    ∃ n g A : ℕ, B < n ∧ n < g ∧ g < g*A ∧ n^3 ≤ g^2 ∧ g^3 ≤ (g*A)^2 ∧
      A^2 + 1 = 2*g^2 ∧ 4*A^2 < 343*n^3 ∧
      let r := 1/(n:ℚ)^2 + 2/(A:ℚ)^2
      r.den ≤ A^2 ∧ r.den < 2*n^4 ∧
      greedyUnitFractionRem {d | IsSquare d} r 0 = 2/(A:ℚ)^2 ∧
      greedyUnitFractionRem {d | IsSquare d} r 1 = 1/((g*A:ℕ):ℚ)^2 ∧
      greedyUnitFractionRem {d | IsSquare d} r 2 = 0 := by
  obtain ⟨a,b,ha,hb,hpell,h7⟩ := parameters (B+43)
  let n := (4*a^2+3)/7
  let g := b*(4*a^2+1)
  let A := a*(4*a^2+3)
  have hd : 7*n = 4*a^2+3 := by
    apply Nat.mul_div_cancel'
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,Nat.pow_mod,h7]
  have ha0 : 0 < a := by omega
  have han : a ≤ n := by nlinarith
  have hn : 1 < n := by omega
  have hn0 : 0 < n := by omega
  have hn2 : n ≤ a^2 := by nlinarith
  have hg : n < g := by
    unfold g
    have h := Nat.mul_le_mul_right (4*a^2+1) hb
    nlinarith
  have hg0 : 0 < g := by omega
  have hA : 1 < A := by
    unfold A
    have h := Nat.mul_le_mul_right (4*a^2+3) ha0
    nlinarith
  have hA0 : 0 < A := by omega
  have hga : g < g*A := by simpa using Nat.mul_lt_mul_of_pos_left hA hg0
  have hmain : A^2+1 = 2*g^2 := cube hpell
  have hscale : A = 7*a*n := by unfold A; rw [← hd]; ring
  have hsqr : A^2 = 49*a^2*n^2 := by rw [hscale]; ring
  have hbound : 4*A^2 < 343*n^3 := by
    have h := Nat.mul_lt_mul_of_pos_right
      (show 4*a^2 < 7*n by omega) (show 0 < n^2 by positivity)
    nlinarith only [h,hsqr]
  have hlow : 2*n^3 ≤ A^2 := by
    have h := Nat.mul_le_mul_right (n^2) hn2
    nlinarith only [h,hsqr,show 0 ≤ n^3 by positivity]
  have hg3 : g^3 ≤ (g*A)^2 := by
    have hh : g ≤ A^2 := by nlinarith
    rw [mul_pow g A]
    simpa only [show g^3 = g^2 * g by ring] using Nat.mul_le_mul_left (g^2) hh
  refine ⟨n,g,A,by omega,hg,hga,by omega,hg3,hmain,hbound,?_⟩
  intro r
  have hr : r = ((49*a^2+2:ℕ):ℚ)/((A^2:ℕ):ℚ) := by
    have hq : (A:ℚ) = 7*a*n := by exact_mod_cast hscale
    unfold r
    push_cast
    rw [hq]
    field_simp
    ring
  have hden : r.den ≤ A^2 := by rw [hr]; exact den_bound _ _ (by positivity)
  refine ⟨hden,?_,?_⟩
  · have h := Nat.mul_le_mul_right (n^3) (show 43 ≤ n by omega)
    nlinarith only [h,hden,hbound]
  apply greedy_triple hn hg hga rfl
  · have hq : (A:ℚ)^2 + 1 = 2*(g:ℚ)^2 := by exact_mod_cast hmain
    push_cast
    field_simp
    linarith only [hq]
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hlow
  · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hg3)

end OMA.TerminalPell
