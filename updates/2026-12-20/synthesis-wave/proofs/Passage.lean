import DebtBridge

/-!
# Debt carried past the last multiple of an inert denominator prime

If R is any chosen inert part of the prefix LCM away from q, the factor
`carried` only counts debts supported on R, truncated at twice its exponents.
-/

namespace OMA.Passage

open OMA.TerminalLCM OMA.InertDebt Finset

variable {ι : Type*} {s : Finset ι} {n : ι → ℕ} {R P q a b : ℕ}

/-- A restricted part of the ledger that must divide any completion. -/
def carried (R q : ℕ) (s : Finset ι) (n : ι → ℕ) : ℕ :=
  Nat.gcd (R^2) (D₂ q s n ^ 2 * D₁ q s n)

/-- The weight retained in the bound is an actual divisor of the future product. -/
theorem payment [DecidableEq ι] {t : Finset ι} (R : ℕ)
    (hq : q ≠ 0) (hn : ∀ j ∈ s ∪ t, n j ≠ 0)
    (heq : (P:ℚ)/q = ∑ j ∈ s ∪ t, 1/(n j:ℚ)^2) :
    carried R q s n ∣ t.prod n :=
  (Nat.gcd_dvd_right _ _).trans (ledger hq hn heq)

/-- Pay the extra two copies of every marked power using either the
past product beyond the LCM or the outstanding restricted ledger.
The prime q has already attained its maximum at least three times. -/
theorem budget (hn : ∀ j ∈ s, n j ≠ 0) (hq : q.Prime)
    (hdq : q ∣ s.lcm n) (hcount : 3 ≤ count s n q)
    (hr : R ∣ s.lcm n) (hmarks : ∀ p : ℕ, p.Prime → p ∣ R → p % 4 = 3 ∧ ¬ p ∣ q) :
    s.lcm n * q^2 * R^2 ∣ s.prod n * carried R q s n := by
  have hL := lcm_ne_zero_iff.mpr hn
  have hD := prod_ne_zero_iff.mpr hn
  have hR : R ≠ 0 := ne_zero_of_dvd_ne_zero hL hr
  have hq2 := pow_ne_zero 2 hq.ne_zero
  have hr2 := pow_ne_zero 2 hR
  have h2 : D₂ q s n ≠ 0 := debt_ne _ _ _ _
  have h1 : D₁ q s n ≠ 0 := debt_ne _ _ _ _
  have hA := mul_ne_zero (pow_ne_zero 2 h2) h1
  unfold carried
  apply (Nat.factorization_prime_le_iff_dvd (mul_ne_zero (mul_ne_zero hL hq2) hr2)
    (mul_ne_zero hD (Nat.gcd_ne_zero_left hr2))).mp
  intro p hp
  rw [Nat.factorization_mul (mul_ne_zero hL hq2) hr2,
    Nat.factorization_mul hL hq2, Nat.factorization_mul hD (Nat.gcd_ne_zero_left hr2),
    Nat.factorization_gcd hr2 hA, Nat.factorization_mul (pow_ne_zero 2 h2) h1]
  simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.inf_apply, debt_exp _ _ _ _ hp]
  have hv : count s n p * level s n p ≤ (s.prod n).factorization p :=
    copies_charge p (level s n p) hn
  have hm : R.factorization p ≤ level s n p :=
    (Nat.factorization_le_iff_dvd hR hL).mpr hr p
  change level s n p + _ + _ ≤ (s.prod n).factorization p + _
  by_cases hpr : p ∣ R
  · obtain ⟨h3, hpq⟩ := hmarks p hp hpr
    have hl := card_pos.mpr (maxima_nonempty hp hL rfl (hpr.trans hr))
    rw [DebtBridge.maxima_eq hp hn] at hl
    change 0 < count s n p at hl
    rw [Nat.factorization_eq_zero_of_not_dvd hpq]
    by_cases hc : count s n p = 1
    · rw [hc] at hv
      simp only [h3, hpq, hc, not_false_eq_true, and_self, if_true]
      omega
    by_cases hc' : count s n p = 2
    · rw [hc'] at hv
      simp only [h3, hpq, hc', not_false_eq_true, and_self, if_true]
      omega
    have hu := (Nat.mul_le_mul_right (level s n p)
      (show 3 ≤ count s n p by omega)).trans hv
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hpr]
  by_cases hpq : p ∣ q
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    have ht : 1 ≤ level s n p := (hp.dvd_iff_one_le_factorization hL).mp hdq
    have hu := (Nat.mul_le_mul_right (level s n p) hcount).trans hv
    rw [hp.factorization_self]
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hpq]
  have hu : level s n p ≤ (s.prod n).factorization p :=
    (Nat.factorization_le_iff_dvd hL hD).mpr (lcm_dvd_prod s n) p
  omega

/-- When the reduced remainder has lost q, its denominator and three
copies of q can be charged simultaneously with the marked primes. -/
theorem passage (hn : ∀ j ∈ s, n j ≠ 0) (hq : q.Prime) (h3 : q % 4 = 3)
    (hpq : P.Coprime q) (hb : b ≠ 0) (hc : a.Coprime b) (hqb : ¬ q ∣ b)
    (heq : (P:ℚ)/q = (∑ j ∈ s, 1/(n j:ℚ)^2) + (a:ℚ)/b)
    (hr : R ∣ s.lcm n) (hmarks : ∀ p : ℕ, p.Prime → p ∣ R → p % 4 = 3 ∧ ¬ p ∣ q) :
    b * q^6 * R^4 ∣ (s.prod n * carried R q s n)^2 := by
  have hi := DebtBridge.identity hq.ne_zero hb hn heq
  have hcop := hq.coprime_iff_not_dvd.mpr hqb
  have hqL : q ∣ s.lcm n := by
    apply hq.dvd_of_dvd_pow (n := 2)
    apply (hpq.symm.mul_right hcop).dvd_of_dvd_mul_left
    rw [← hi]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hqL2 := pow_dvd_pow_of_dvd hqL 2
  have hbL : b ∣ (s.lcm n)^2 := by
    apply hcop.symm.dvd_of_dvd_mul_left
    apply hc.symm.dvd_of_dvd_mul_right
    rw [mul_right_comm q]
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_left b q) _)).mp
    rw [hi]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hs : q ∣ ∑ j ∈ s, (s.lcm n / n j)^2 := by
    apply hcop.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hq.pos
    rw [← pow_two, ← mul_assoc]
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_right hqL2 (q*a))).mp
    rw [hi]
    exact dvd_mul_of_dvd_right hqL2 _
  have hcnt := (maxima_many hq (lcm_ne_zero_iff.mpr hn) rfl hqL hs).2 h3
  rw [DebtBridge.maxima_eq hq hn] at hcnt
  have hbud := budget hn hq hqL hcnt hr hmarks
  have hd := (hcop.symm.pow_right 2).mul_dvd_of_dvd_of_dvd hbL hqL2
  calc
    _ = b * q^2 * (q^2 * R^2)^2 := by ring
    _ ∣ (s.lcm n)^2 * (q^2 * R^2)^2 := mul_dvd_mul_right hd _
    _ = (s.lcm n * q^2 * R^2)^2 := by ring
    _ ∣ _ := pow_dvd_pow_of_dvd hbud 2

/-- Logarithmic consequence for four roots through the last multiple.
The error variable absorbs the small unmarked factors and rounding. -/
theorem lower {x a X D h r z ε : ℝ} (hx : x ≤ 177147/41336)
    (ha : 16*x/81 ≤ a) (hX : X ≤ x) (he : ε ≤ 1/10000)
    (hD : D ≤ 3*a+19*X/9+ε) (hh : 3*X/2-ε ≤ h) (hr : 2*a-ε ≤ r)
    (hz : 3+h+2*r ≤ D+z) :
    1227/1000 < z := by
  linarith

end OMA.Passage
