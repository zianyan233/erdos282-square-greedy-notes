import InertUpstream
import TerminalLCM

/-!
# Two digits of a cleared reciprocal-square sum

Over F_p we use W₂(F_p) ≃ ℤ/p². All divisions used to read a
vanishing first digit are exact. The carry is part of the second digit.
-/

open Finset Erdos282 SqInertUpstream
namespace SqWitt

variable {ι : Type*} {s : Finset ι} {p q a L : ℕ} {n : ι → ℕ}

def lift (p u : ℕ) : ℤ := (u:ℤ)^p
def delta (p u : ℕ) : ℤ := ((u:ℤ) - lift p u) / (p:ℤ)

theorem split (hp : p.Prime) (u : ℕ) :
    (u:ℤ) = lift p u + (p:ℤ)*delta p u := by
  let : Fact p.Prime := ⟨hp⟩
  have hd : (p:ℤ) ∣ (u:ℤ) - lift p u := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [lift, ZMod.pow_card]
  unfold delta
  rw [Int.mul_ediv_cancel' hd]
  ring

/-- The representative is fixed by p-th power modulo p². -/
theorem teich (hp : p.Prime) (u : ℕ) :
    (p:ℤ)^2 ∣ lift p u ^ p - lift p u := by
  have hd : (p:ℤ) ∣ lift p u - (u:ℤ) := by
    refine ⟨-delta p u,?_⟩
    linarith [split hp u]
  have h : (p:ℤ)^2 ∣ (lift p u - (u:ℤ) + u)^p - (u:ℤ)^p := by
    apply hp.dvd_add_pow_sub_pow_of_dvd
    · exact (pow_dvd_pow_of_dvd hd 2).trans (pow_dvd_pow _ hp.two_le)
    rw [sq]
    exact mul_dvd_mul (dvd_refl _) hd
  rw [sub_add_cancel] at h
  exact h

def value (s : Finset ι) (f : ι → ℕ) := ∑ i ∈ s, (f i)^2

def base (p : ℕ) (s : Finset ι) (f : ι → ℕ) : ℤ :=
  ∑ i ∈ s, lift p (f i)^2

def tangent (p : ℕ) (s : Finset ι) (f : ι → ℕ) : ℤ :=
  ∑ i ∈ s, 2*lift p (f i)*delta p (f i)

def second (p : ℕ) (s : Finset ι) (f : ι → ℕ) : ℤ :=
  base p s f / (p:ℤ) + tangent p s f

theorem expansion (hp : p.Prime) (s : Finset ι) (f : ι → ℕ) :
    (value s f : ℤ) = base p s f + (p:ℤ)*tangent p s f +
      (p:ℤ)^2 * ∑ i ∈ s, delta p (f i)^2 := by
  unfold value base tangent
  rw [Nat.cast_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_pow, split hp (f i)]
  ring

/-- The formula is an equality in the actual truncated Witt ring. -/
theorem witt_expansion [hp : Fact p.Prime] (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, (f i : TruncatedWittVector p 2 (ZMod p))^2) =
      (base p s f : TruncatedWittVector p 2 (ZMod p)) + p * (tangent p s f :
        TruncatedWittVector p 2 (ZMod p)) := by
  let W := TruncatedWittVector p 2 (ZMod p)
  have hzero : (p:W)^2 = 0 := by
    let : CharP W (p^2) := TruncatedWittVector.charP_zmod p 2
    rw [← Nat.cast_pow]
    exact CharP.cast_eq_zero W (p^2)
  have he := congrArg (fun z : ℤ => (z:W)) (expansion hp.out s f)
  unfold W at he hzero
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_pow] at he
  rw [hzero, zero_mul, add_zero] at he
  simpa [value] using he

theorem first_digit (hp : p.Prime) (s : Finset ι) (f : ι → ℕ) :
    p ∣ value s f ↔ (p:ℤ) ∣ base p s f := by
  rw [← Int.natCast_dvd_natCast, expansion hp s f, dvd_add_left
    (dvd_mul_of_dvd_left (dvd_pow (dvd_refl _) (by decide : 2 ≠ 0)) _),
    dvd_add_left (dvd_mul_right _ _)]

theorem second_digit (hp : p.Prime) {f : ι → ℕ} (h : p ∣ value s f) :
    (value s f : ℤ) = (p:ℤ)*second p s f +
      (p:ℤ)^2 * ∑ i ∈ s, delta p (f i)^2 := by
  rw [expansion hp s f, second, mul_add, Int.mul_ediv_cancel' ((first_digit hp s f).mp h)]

theorem two_digits (hp : p.Prime) (s : Finset ι) (f : ι → ℕ) :
    p^2 ∣ value s f ↔ (p:ℤ) ∣ base p s f ∧ (p:ℤ) ∣ second p s f := by
  by_cases h : p ∣ value s f
  · rw [and_iff_right ((first_digit hp s f).mp h), ← Int.natCast_dvd_natCast,
      Nat.cast_pow, second_digit hp h, dvd_add_left (dvd_mul_right _ _), sq,
      mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)]
  exact iff_of_false (fun hh => h ((dvd_pow (dvd_refl _) (by decide : 2 ≠ 0)).trans hh))
    (fun hh => h ((first_digit hp s f).mpr hh.1))

theorem witt_vanishing [hp : Fact p.Prime] (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, (f i : TruncatedWittVector p 2 (ZMod p))^2) = 0 ↔
      (p:ℤ) ∣ base p s f ∧ (p:ℤ) ∣ second p s f := by
  let W := TruncatedWittVector p 2 (ZMod p)
  let : CharP W (p^2) := TruncatedWittVector.charP_zmod p 2
  rw [← two_digits hp.out, ← CharP.cast_eq_zero_iff W (p^2) (value s f)]
  simp [value, W]

/-- Lower tiers vanish together, including in the second digit. -/
theorem restrict_units (s : Finset ι) (f : ι → ℕ) (p : ℕ) :
    p^2 ∣ value s f ↔ p^2 ∣ value (s.filter (fun i => ¬ p ∣ f i)) f := by
  unfold value
  rw [← sum_filter_add_sum_filter_not s (fun i => ¬ p ∣ f i)]
  exact Nat.dvd_add_left (dvd_sum fun i hi =>
    pow_dvd_pow_of_dvd (not_not.mp (mem_filter.mp hi).2) 2)

/-- Exact valuation, so a single cancelled digit need not give two. -/
theorem valuation (p : ℕ) (ha : 0 < a) (hq : 0 < q) (hl : 0 < L)
    (hd : ∀ i ∈ s, n i ∣ L) (he : (a:ℚ)/q = ∑ i ∈ s, 1/(n i:ℚ)^2) :
    q.factorization p + (value s (fun i => L/n i)).factorization p =
      a.factorization p + 2 * L.factorization p := by
  have h : q * value s (fun i => L/n i) = a * L^2 :=
    OMA.TerminalLCM.clear hq.ne' hl.ne' hd he
  have hv : value s (fun i => L/n i) ≠ 0 := fun hz => by
    rw [hz, mul_zero] at h
    exact (show 0 < a*L^2 by positivity).ne h
  have ht := congrArg (fun r : ℕ => r.factorization p) h
  simp only [Nat.factorization_mul hq.ne' hv, Nat.factorization_mul ha.ne'
    (pow_ne_zero 2 hl.ne'), Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
    smul_eq_mul] at ht
  exact ht

/-- A necessary and sufficient test at every prime for every common multiple. -/
theorem local_test (hp : p.Prime) (ha : 0 < a) (hq : 0 < q) (hl : 0 < L)
    (hd : ∀ i ∈ s, n i ∣ L) (he : (a:ℚ)/q = ∑ i ∈ s, 1/(n i:ℚ)^2) :
    let f := fun i => L/n i
    let T := s.filter (fun i => ¬ p ∣ f i)
    (p:ℤ) ∣ base p T f ∧ (p:ℤ) ∣ second p T f ↔
      q.factorization p + 2 ≤ a.factorization p + 2 * L.factorization p := by
  intro f T
  have h : q * value s f = a * L^2 := OMA.TerminalLCM.clear hq.ne' hl.ne' hd he
  have hv : value s f ≠ 0 := fun hz => by
    rw [hz,mul_zero] at h
    exact (show 0 < a*L^2 by positivity).ne h
  rw [← two_digits hp, ← restrict_units, hp.pow_dvd_iff_le_factorization hv,
    ← valuation p ha hq hl hd he, Nat.add_le_add_iff_left]

end SqWitt
