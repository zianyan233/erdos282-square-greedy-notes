import Witt

/-!
# Rational unramified layers and the isolated three-frequency score

The comparison here follows from integer factorization. It does not use
the spectral height theorem for algebraic irrational marks.
-/

open Real Finset SqWitt SqInertUpstream Erdos282

noncomputable section
namespace SqSpectral

/-- The first derivative of a lift of p^(k+1) times a unit. The last
coefficient may vary with the lift of the unit. -/
def derivative (p k u : ℕ) (z : ℤ) : ℤ :=
  (p:ℤ)^k * ((k+1:ℕ) : ℤ) * u + (p:ℤ)^(k+1) * z

theorem precision {p u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) (k : ℕ) (z : ℤ) :
    (p:ℤ)^k ∣ derivative p k u z ∧
      ((p:ℤ)^(k+1) ∣ derivative p k u z ↔ p ∣ k+1) := by
  unfold derivative
  constructor
  · rw [pow_succ]
    exact ⟨((k+1:ℕ):ℤ)*u + p*z, by ring⟩
  rw [dvd_add_left (dvd_mul_right _ _), pow_succ, mul_assoc,
    mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)),
    ← Nat.cast_mul, Int.natCast_dvd_natCast, hp.dvd_mul, or_iff_left hu]

def depth (p m : ℕ) := if p ∣ m then m else m-1

def bT (T c d : ℝ) :=
  d - (max (√(T * max d 0) - √(2*c-d)) 0)^2 / (T-1)

def score (p m : ℕ) : ℝ := bT 3 (m*log p) (depth p m * log p)

/-- A full log p is charged for every prime above 3, including when p divides m. -/
def charge (p : ℕ) : ℝ := min 1 ((p:ℝ)/4) * log p

theorem score_simple {p : ℕ} (hp : p.Prime) : score p 1 = 0 := by
  have h : ¬ p ∣ 1 := fun d => hp.ne_one (Nat.eq_one_of_dvd_one d)
  simp [score,depth,h,bT,Real.sqrt_nonneg]

theorem score_double {p : ℕ} (ho : ¬ p ∣ 2) : score p 2 = log p := by
  have h := log_natCast_nonneg p
  have he : depth p 2 = 1 := by simp [depth,ho]
  unfold score bT
  rw [he]
  push_cast
  rw [one_mul,max_eq_left h,show 2*(2*log p)-log p = 3*log p by ring]
  ring_nf
  simp

theorem score_lower {p m : ℕ} (hm : 2 ≤ m) : (m:ℝ)*log p/2 ≤ score p m := by
  let c := (m:ℝ)*log p
  let d := (depth p m:ℝ)*log p
  have hm₁ : depth p m ≤ m := by unfold depth; split <;> omega
  have hm₂ : m ≤ 2 * depth p m := by unfold depth; split <;> omega
  have h0 : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  have h1 : d ≤ c := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm₁) (log_natCast_nonneg _)
  have h2 : c ≤ 2*d := by
    have hcast : (m:ℝ) ≤ 2*(depth p m:ℝ) := by exact_mod_cast hm₂
    unfold c d
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcast (log_natCast_nonneg _)
  change c/2 ≤ bT 3 c d
  unfold bT
  rw [max_eq_left h0]
  have h₃ : 0 ≤ 2*c-d := by linarith
  have h₄ : 2*c-d ≤ 3*d := by linarith
  rw [max_eq_left (sub_nonneg.mpr (sqrt_le_sqrt h₄))]
  have hsq : (3*c)^2 ≤ (2 * √(3*d) * √(2*c-d))^2 := by
    rw [mul_pow (2 * √(3*d)) _, mul_pow (2:ℝ) _, sq_sqrt (by linarith : 0 ≤ 3*d), sq_sqrt h₃]
    nlinarith [mul_nonneg (show 0 ≤ 2*d-c by linarith) (show 0 ≤ 3*c-2*d by linarith)]
  have hh : 3*c ≤ 2 * √(3*d) * √(2*c-d) :=
    le_of_sq_le_sq hsq (by positivity)
  linarith [sq_sqrt (by linarith : 0 ≤ 3*d), sq_sqrt h₃]

theorem score_upper {p m : ℕ} (hm : 0 < m) :
    score p m + charge p ≤ (m:ℝ)*log p := by
  have hlog := log_natCast_nonneg p
  by_cases h : p ∣ m
  · let c := (m:ℝ)*log p
    have h0 : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) hlog
    have hd : depth p m = m := if_pos h
    unfold score
    rw [hd]
    change bT 3 c c + charge p ≤ c
    have hu : charge p ≤ c/4 := by
      have hp : (p:ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_of_dvd hm h)
      unfold charge c
      apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hlog)
      linarith [mul_le_mul_of_nonneg_right hp hlog]
    unfold bT
    rw [max_eq_left h0,show 2*c-c=c by ring,
      max_eq_left (sub_nonneg.mpr (sqrt_le_sqrt (by linarith : c ≤ 3*c)))]
    linarith [sq_sqrt h0, sq_sqrt (by linarith : 0 ≤ 3*c),
      sq_nonneg (√(3*c) - 2*√c)]
  have he : (depth p m : ℝ) = (m:ℝ)-1 := by
    unfold depth
    rw [if_neg h, Nat.cast_sub hm, Nat.cast_one]
  have hu : charge p ≤ log p :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hlog).trans_eq (one_mul _)
  have hT (c d : ℝ) : bT 3 c d ≤ d :=
    sub_le_self _ (div_nonneg (sq_nonneg _) (by norm_num))
  unfold score
  rw [he]
  linarith [hT ((m:ℝ)*log p) (((m:ℝ)-1)*log p)]

def total (S : ℕ) := ∑ p ∈ S.primeFactors, score p (S.factorization p)
def supportCost (S : ℕ) := ∑ p ∈ S.primeFactors, charge p
def deepMass (S : ℕ) := ∑ p ∈ S.primeFactors,
  if 2 ≤ S.factorization p then (S.factorization p:ℝ) * log p / 2 else 0

theorem spectral {S : ℕ} (hs : 0 < S) :
    deepMass S ≤ total S ∧ total S + supportCost S ≤ log S := by
  have hm (p : ℕ) (h : p ∈ S.primeFactors) : 0 < S.factorization p :=
    ((Nat.prime_of_mem_primeFactors h).dvd_iff_one_le_factorization hs.ne').mp
      (Nat.dvd_of_mem_primeFactors h)
  constructor
  · apply sum_le_sum
    intro p h
    have hp := hm p h
    split
    · exact score_lower (by assumption)
    rw [show S.factorization p = 1 by omega, score_simple (Nat.prime_of_mem_primeFactors h)]
  unfold total supportCost
  rw [← sum_add_distrib]
  have he : log S = ∑ p ∈ S.primeFactors, (S.factorization p:ℝ) * log p := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hs.ne', Nat.cast_prod]
    rw [log_prod (fun i hi => by have := Nat.pos_of_mem_primeFactors hi; positivity)]
    simp only [Nat.cast_pow, log_pow]
  rw [he]
  exact sum_le_sum fun p h => score_upper (hm p h)

theorem reciprocal_height {a q S L : ℕ} (ha : 0 < a) (hq : 0 < q) (hl : 0 < L)
    (he : q*S = a*L^2) :
    deepMass S ≤ total S ∧ total S + supportCost S + log q ≤ log a + 2*log L := by
  have hs : 0 < S := Nat.pos_of_ne_zero fun h => by
    rw [h,mul_zero] at he
    exact (show 0 < a*L^2 by positivity).ne he
  have hr : (q:ℝ)*S = (a:ℝ)*L^2 := by exact_mod_cast he
  have hh := congrArg log hr
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  exact ⟨(spectral hs).1,by linarith [(spectral hs).2]⟩

end SqSpectral
