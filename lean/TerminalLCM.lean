import FormalConjectures.ErdosProblems.«282»

/-!
# Prime-power accounting for a finite reciprocal-square sum

These statements hold for arbitrary positive roots of a reduced rational
sum. They apply both to an entire terminating word and to any terminal
suffix. No analytic height estimate or conjecture is assumed.

The full powers of every inert prime canceled in the denominator count
toward an extra factor on the left of the divisibility. Only prime powers
with completely retained square count toward the loss on the right.
-/

namespace OMA.TerminalLCM

variable {ι : Type*} {s : Finset ι} {n : ι → ℕ} {a q L p : ℕ}

/-- The left side is an integer because the denominators are squares. -/
theorem clear (hq : q ≠ 0) (hL : L ≠ 0) (hdiv : ∀ i ∈ s, n i ∣ L)
    (heq : (a:ℚ)/q = ∑ i ∈ s, 1/(n i:ℚ)^2) :
    q * (∑ i ∈ s, (L / n i)^2) = a * L^2 := by
  have hscale : (∑ i ∈ s, ((L / n i : ℕ):ℚ)^2) = (L:ℚ)^2 * ((a:ℚ)/q) := by
    rw [heq, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hd := hdiv i hi
    have hni : n i ≠ 0 := by intro h; rw [h,zero_dvd_iff] at hd; contradiction
    rw [Nat.cast_div hd (by positivity : (n i:ℚ) ≠ 0)]
    ring
  have hcast : (q:ℚ) * (∑ i ∈ s, ((L / n i : ℕ):ℚ)^2) = a * (L:ℚ)^2 := by
    rw [hscale]
    field_simp
  exact_mod_cast hcast

/-- The full reduced denominator divides the square of any common multiple. -/
theorem denominator_dvd (hq : q ≠ 0) (hL : L ≠ 0) (hc : Nat.Coprime a q)
    (hdiv : ∀ i ∈ s, n i ∣ L) (heq : (a:ℚ)/q = ∑ i ∈ s, 1/(n i:ℚ)^2) :
    q ∣ L^2 := by
  apply hc.symm.dvd_of_dvd_mul_left
  rw [← clear hq hL hdiv heq]
  exact dvd_mul_right _ _

/-- Maximal root exponents are exactly the unit weights after clearing. -/
def maxima (s : Finset ι) (n : ι → ℕ) (L p : ℕ) :=
  s.filter fun i => ¬ p ∣ L / n i

theorem maxima_nonempty (hp : p.Prime) (hL : L ≠ 0) (hmin : s.lcm n = L)
    (hd : p ∣ L) : (maxima s n L p).Nonempty := by
  by_contra hempty
  have hvan (i) (hi : i ∈ s) : p ∣ L / n i := by
    by_contra h
    exact hempty ⟨i, Finset.mem_filter.mpr ⟨hi,h⟩⟩
  have hd' : L ∣ L / p := by
    conv_lhs => rw [← hmin]
    apply Finset.lcm_dvd
    intro i hi
    have hni : n i ∣ L := hmin ▸ Finset.dvd_lcm hi
    exact (Nat.dvd_div_iff_mul_dvd hd).mpr
      ((mul_comm (n i) p) ▸ (Nat.dvd_div_iff_mul_dvd hni).mp (hvan i hi))
  exact (Nat.div_lt_self (Nat.pos_of_ne_zero hL) hp.one_lt).not_ge
    (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL) hd) hp.pos) hd')

theorem maxima_sum (hd : p ∣ ∑ i ∈ s, (L / n i)^2) :
    ∑ i ∈ maxima s n L p, (↑(L / n i : ℕ) : ZMod p)^2 = 0 := by
  have h : (∑ i ∈ s, (↑(L / n i : ℕ) : ZMod p)^2) = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  unfold maxima
  rw [Finset.sum_filter]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h' : p ∣ L / n i
  · simp [h', (ZMod.natCast_eq_zero_iff _ _).mpr h']
  · simp [h']

theorem binary {x y : ZMod p} (hp : p.Prime) (h3 : p % 4 = 3) (h : x^2 + y^2 = 0) :
    x = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  classical
  by_cases hy : y = 0
  · simpa [hy] using h
  exfalso
  apply (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mp _ h3
  refine ⟨x/y, ?_⟩
  rw [← pow_two,div_pow,eq_div_iff (pow_ne_zero _ hy)]
  linear_combination -h

theorem maxima_many (hp : p.Prime) (hL : L ≠ 0) (hmin : s.lcm n = L)
    (hd : p ∣ L) (hzero : p ∣ ∑ i ∈ s, (L / n i)^2) :
    2 ≤ (maxima s n L p).card ∧
      (p % 4 = 3 → 3 ≤ (maxima s n L p).card) := by
  let : Fact p.Prime := ⟨hp⟩
  classical
  have hcard := Finset.card_pos.mpr (maxima_nonempty hp hL hmin hd)
  have h := maxima_sum hzero
  have hu (i) (hi : i ∈ maxima s n L p) : (↑(L / n i : ℕ) : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Finset.mem_filter.mp hi).2
  have h2 : 2 ≤ (maxima s n L p).card := by
    by_contra h'
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp
      (show (maxima s n L p).card = 1 by omega)
    apply (pow_ne_zero 2 (hu i (by rw [hi]; simp)))
    simpa only [hi, Finset.sum_singleton] using h
  refine ⟨h2,fun h3 => ?_⟩
  by_contra h'
  obtain ⟨i,j,hij,hij'⟩ := Finset.card_eq_two.mp
    (show (maxima s n L p).card = 2 by omega)
  apply hu i (by rw [hij']; simp)
  apply binary (y := ↑(L / n j : ℕ)) hp h3
  simpa [hij',hij] using h

/-- The exponent charge for the full collection of maximizing roots. -/
theorem charge (p : ℕ) (hL : L ≠ 0) (hmin : s.lcm n = L) :
    (maxima s n L p).card * L.factorization p ≤ (s.prod n).factorization p := by
  have hne : ∀ i ∈ s, n i ≠ 0 := Finset.lcm_ne_zero_iff.mp (hmin ▸ hL)
  rw [Nat.factorization_prod_apply hne]
  calc
    _ = ∑ _i ∈ maxima s n L p, L.factorization p := by simp
    _ = ∑ i ∈ maxima s n L p, (n i).factorization p := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hi, hu⟩ := Finset.mem_filter.mp hi
      have hni : n i ∣ L := hmin ▸ Finset.dvd_lcm hi
      have h0 : L / n i ≠ 0 := by intro h; rw [h] at hu; simp at hu
      calc
        _ = (n i * (L/n i)).factorization p := by rw [Nat.mul_div_cancel' hni]
        _ = _ := by simp [Nat.factorization_mul (hne _ hi) h0,
          Nat.factorization_eq_zero_of_not_dvd hu]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)

/-- At a partially canceled denominator prime, the weight sum vanishes mod p. -/
theorem cancelled {S : ℕ} (_hp : p.Prime) (hq : q ≠ 0) (hL : L ≠ 0)
    (heq : q * S = a * L^2)
    (hcancel : q.factorization p < 2 * L.factorization p) : p ∣ S := by
  by_contra h
  have hn : S ≠ 0 := by intro hz; rw [hz] at h; simp at h
  have hdiv : L^2 ∣ q*S := by rw [heq]; exact dvd_mul_left _ _
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hL) (mul_ne_zero hq hn)).mpr hdiv p
  simp [Nat.factorization_mul hq hn, Nat.factorization_eq_zero_of_not_dvd h] at hle
  omega

/-- Multiplying prescribed powers of all primes in the support. -/
def build (M : ℕ) (f : ℕ → ℕ) : ℕ := ∏ r ∈ M.primeFactors, r ^ f r

theorem build_ne (M : ℕ) (f : ℕ → ℕ) : build M f ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro r hr
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero

theorem build_exp {M : ℕ} {f : ℕ → ℕ} (hp : p.Prime)
    (hz : M.factorization p = 0 → f p = 0) : (build M f).factorization p = f p := by
  unfold build
  rw [Nat.factorization_prod_apply (fun r hr =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero)]
  rw [Finset.sum_eq_single p, Nat.factorization_pow_self hp]
  · intro r hr hne
    have hnp : ¬ p ∣ r := fun hd =>
      hne ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hr)).mp hd).symm
    simp [Nat.factorization_eq_zero_of_not_dvd hnp]
  · intro h
    have h0 : M.factorization p = 0 := by
      by_contra h'
      apply h
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr h'
    simp [hz h0]

/-- Square-root of the largest square dividing q. -/
def squarePart (q : ℕ) := build q fun p => q.factorization p / 2

/-- Multiplying inert primes of odd input valuation, without repetition. -/
def inertOdd (q : ℕ) :=
  build q fun p => if p % 4 = 3 ∧ q.factorization p % 2 = 1 then 1 else 0

/-- Full LCM powers retained twice in the denominator. -/
def full (L q : ℕ) :=
  build L fun p => if q.factorization p = 2 * L.factorization p then L.factorization p else 0

/-- All canceled inert primes contribute at their full LCM order. -/
def extra (L q : ℕ) :=
  build L fun p => if p % 4 = 3 ∧ q.factorization p < 2 * L.factorization p
                   then L.factorization p else 0

theorem squarePart_exp (hp : p.Prime) :
    (squarePart q).factorization p = q.factorization p / 2 :=
  build_exp hp (by intro h; simp [h])

theorem inertOdd_exp (hp : p.Prime) :
    (inertOdd q).factorization p = if p % 4 = 3 ∧ q.factorization p % 2 = 1 then 1 else 0 :=
  build_exp hp (by intro h; simp [h])

theorem full_exp (hp : p.Prime) :
    (full L q).factorization p =
      if q.factorization p = 2 * L.factorization p then L.factorization p else 0 :=
  build_exp hp (by intro h; simp [h])

theorem extra_exp (hp : p.Prime) :
    (extra L q).factorization p =
      if p % 4 = 3 ∧ q.factorization p < 2 * L.factorization p then L.factorization p else 0 :=
  build_exp hp (by intro h; simp [h])

theorem full_dvd (L q : ℕ) : full L q ∣ squarePart q := by
  apply (Nat.factorization_prime_le_iff_dvd (d := full L q) (n := squarePart q)
    (build_ne _ _) (build_ne _ _)).mp
  intro p hp
  rw [full_exp hp,squarePart_exp hp]
  split_ifs <;> omega

theorem input_le (p : ℕ) (hq : q ≠ 0) (hL : L ≠ 0) (hd : q ∣ L^2) :
    q.factorization p ≤ 2 * L.factorization p := by
  have h := (Nat.factorization_le_iff_dvd hq (pow_ne_zero 2 hL)).mpr hd p
  simpa using h

theorem inertOdd_dvd (hq : q ≠ 0) (hL : L ≠ 0) (hd : q ∣ L^2) :
    inertOdd q ∣ extra L q := by
  apply (Nat.factorization_prime_le_iff_dvd (d := inertOdd q) (n := extra L q)
    (build_ne _ _) (build_ne _ _)).mp
  intro p hp
  have h := input_le p hq hL hd
  rw [inertOdd_exp hp,extra_exp hp]
  split_ifs <;> omega

/-- The exact local condition after full cancellation has been accounted for. -/
theorem charge_bound (p : ℕ) (hp : p.Prime) (hq : q ≠ 0) (hL : L ≠ 0)
    (hmin : s.lcm n = L) (hd : q ∣ L^2)
    (heq : q * (∑ i ∈ s, (L / n i)^2) = a * L^2) :
    2 * L.factorization p + (extra L q).factorization p ≤
      (full L q).factorization p + (s.prod n).factorization p := by
  rw [extra_exp hp,full_exp hp]
  by_cases h : p ∣ L
  · have hcharge := charge p hL hmin
    have hqle := input_le p hq hL hd
    rcases hqle.eq_or_lt with hret | hlose
    · have h1 := Finset.card_pos.mpr (maxima_nonempty hp hL hmin h)
      have hge := (Nat.mul_le_mul_right (L.factorization p) h1).trans hcharge
      rw [if_pos hret, if_neg (by omega)]
      omega
    · have hcount := maxima_many hp hL hmin h (cancelled hp hq hL heq hlose)
      rw [if_neg (ne_of_lt hlose)]
      by_cases h3 : p % 4 = 3
      · rw [if_pos ⟨h3,hlose⟩]
        have hge := (Nat.mul_le_mul_right (L.factorization p) (hcount.2 h3)).trans hcharge
        omega
      · rw [if_neg (by simp [h3])]
        have hge := (Nat.mul_le_mul_right (L.factorization p) hcount.1).trans hcharge
        omega
  · simp [Nat.factorization_eq_zero_of_not_dvd h]

/-- Full power accounting. The factor on the left includes all canceled
inert primes, even those that do not occur in q. -/
theorem terminal_charge (hq : q ≠ 0) (hc : Nat.Coprime a q) (hn : ∀ i ∈ s, n i ≠ 0)
    (heq : (a:ℚ)/q = ∑ i ∈ s, 1/(n i:ℚ)^2) :
    (s.lcm n)^2 * extra (s.lcm n) q ∣ full (s.lcm n) q * s.prod n := by
  have hL := Finset.lcm_ne_zero_iff.mpr hn
  have hprod := Finset.prod_ne_zero_iff.mpr hn
  have hT : extra (s.lcm n) q ≠ 0 := build_ne _ _
  have hU : full (s.lcm n) q ≠ 0 := build_ne _ _
  have hdiv : ∀ i ∈ s, n i ∣ s.lcm n := fun _ hi => Finset.dvd_lcm hi
  have hd := denominator_dvd hq hL hc hdiv heq
  apply (Nat.factorization_prime_le_iff_dvd
    (mul_ne_zero (pow_ne_zero 2 hL) hT) (mul_ne_zero hU hprod)).mp
  intro p hp
  rw [Nat.factorization_mul (pow_ne_zero 2 hL) hT, Nat.factorization_mul hU hprod,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact charge_bound p hp hq hL rfl hd (clear hq hL hdiv heq)

/-- The denominator-only form, using the notation s(q) and t(q) of the
logarithmic differential argument. -/
theorem gauss_divisibility (hq : q ≠ 0) (hc : Nat.Coprime a q) (hn : ∀ i ∈ s, n i ≠ 0)
    (heq : (a:ℚ)/q = ∑ i ∈ s, 1/(n i:ℚ)^2) :
    (s.lcm n)^2 * inertOdd q ∣ squarePart q * s.prod n := by
  have hL := Finset.lcm_ne_zero_iff.mpr hn
  have hd := denominator_dvd hq hL hc (fun _ hi => Finset.dvd_lcm hi) heq
  exact (Nat.mul_dvd_mul_left _ (inertOdd_dvd hq hL hd)).trans
    ((terminal_charge hq hc hn heq).trans (Nat.mul_dvd_mul (full_dvd _ _) (dvd_refl _)))

/-- Removing fewer vertices than the number of maxima cannot change the
maximum. The surviving LCM has the same p-adic order. -/
theorem erase_exp [DecidableEq ι] (p : ℕ) (t : Finset ι) (hn : ∀ i ∈ s, n i ≠ 0)
    (hmore : t.card < (maxima s n (s.lcm n) p).card) :
    ((s \ t).lcm n).factorization p = (s.lcm n).factorization p := by
  have hL := Finset.lcm_ne_zero_iff.mpr hn
  have hne : (s \ t).lcm n ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i hi =>
    hn i (Finset.mem_sdiff.mp hi).1
  have hdiv : (s \ t).lcm n ∣ s.lcm n := Finset.lcm_dvd fun _ hi =>
    Finset.dvd_lcm (Finset.mem_sdiff.mp hi).1
  refine le_antisymm ((Nat.factorization_le_iff_dvd hne hL).mpr hdiv p) ?_
  have hex : ¬ maxima s n (s.lcm n) p ⊆ t :=
    fun h => (Finset.card_le_card h).not_gt hmore
  obtain ⟨i,hi,hout⟩ := Finset.not_subset.mp hex
  obtain ⟨hi,hu⟩ := Finset.mem_filter.mp hi
  have hni : n i ∣ s.lcm n := Finset.dvd_lcm hi
  have hzero := Nat.factorization_eq_zero_of_not_dvd hu
  rw [Nat.factorization_div hni, Finsupp.tsub_apply] at hzero
  exact le_trans (Nat.sub_eq_zero_iff_le.mp hzero)
    ((Nat.factorization_le_iff_dvd (hn i hi) hne).mpr
      (Finset.dvd_lcm (Finset.mem_sdiff.mpr ⟨hi,hout⟩)) p)

/-- Even after deleting any two terms, all canceled inert powers remain.
The surviving terms need not themselves represent the original input. -/
theorem erase_two [DecidableEq ι] (hq : q ≠ 0) (hn : ∀ i ∈ s, n i ≠ 0)
    (heq : (a:ℚ)/q = ∑ i ∈ s, 1/(n i:ℚ)^2) (t : Finset ι) (ht : t.card ≤ 2) :
    extra (s.lcm n) q ∣ (s \ t).lcm n := by
  have hL := Finset.lcm_ne_zero_iff.mpr hn
  have hne : (s \ t).lcm n ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i hi =>
    hn i (Finset.mem_sdiff.mp hi).1
  have hclear := clear hq hL (fun _ hi => Finset.dvd_lcm hi) heq
  apply (Nat.factorization_prime_le_iff_dvd (d := extra (s.lcm n) q) (build_ne _ _) hne).mp
  intro p hp
  rw [extra_exp hp]
  split_ifs with h
  · have hd : p ∣ s.lcm n := (hp.dvd_iff_one_le_factorization hL).mpr (by omega)
    have hm := (maxima_many hp hL rfl hd (cancelled hp hq hL hclear h.2)).2 h.1
    exact (erase_exp p t hn (lt_of_le_of_lt ht (show 2 < _ from hm))).ge
  exact Nat.zero_le _

/-- Deleting any one term leaves all LCM powers except possibly the
ones fully retained in the denominator. -/
theorem erase_one [DecidableEq ι] (hq : q ≠ 0) (hc : Nat.Coprime a q)
    (hn : ∀ i ∈ s, n i ≠ 0) (heq : (a:ℚ)/q = ∑ i ∈ s, 1/(n i:ℚ)^2)
    (i : ι) : s.lcm n ∣ (full (s.lcm n) q).lcm ((s \ {i}).lcm n) := by
  have hL := Finset.lcm_ne_zero_iff.mpr hn
  have hne : (s \ {i}).lcm n ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun j hj =>
    hn j (Finset.mem_sdiff.mp hj).1
  have hU : full (s.lcm n) q ≠ 0 := build_ne _ _
  have hdiv : ∀ j ∈ s, n j ∣ s.lcm n := fun _ hj => Finset.dvd_lcm hj
  have hclear := clear hq hL hdiv heq
  have hdq := denominator_dvd hq hL hc hdiv heq
  apply (Nat.factorization_prime_le_iff_dvd hL
    (Nat.lcm_ne_zero hU hne)).mp
  intro p hp
  rw [Nat.factorization_lcm hU hne, Finsupp.sup_apply, full_exp hp]
  rcases (input_le p hq hL hdq).eq_or_lt with h|h
  · rw [if_pos h]
    exact le_sup_left
  have hd : p ∣ s.lcm n := (hp.dvd_iff_one_le_factorization hL).mpr (by omega)
  have hm := (maxima_many hp hL rfl hd (cancelled hp hq hL hclear h)).1
  have he := erase_exp p {i} hn (by simpa using (show 1 < _ from hm))
  exact le_trans he.ge le_sup_right

/-- In particular the newly introduced factor of any root is bounded by the
square part of the denominator. -/
theorem root_excess [DecidableEq ι] (hq : q ≠ 0) (hc : Nat.Coprime a q)
    (hn : ∀ i ∈ s, n i ≠ 0) (heq : (a:ℚ)/q = ∑ i ∈ s, 1/(n i:ℚ)^2)
    (i : ι) (hi : i ∈ s) :
    n i / Nat.gcd (n i) ((s \ {i}).lcm n) ∣ squarePart q := by
  have ht := erase_one hq hc hn heq i
  have hm : n i ∣ (full (s.lcm n) q).lcm ((s \ {i}).lcm n) :=
    dvd_trans (Finset.dvd_lcm hi) ht
  have hd : n i ∣ ((s \ {i}).lcm n) * full (s.lcm n) q :=
    hm.trans (by rw [mul_comm]; exact Nat.lcm_dvd_mul _ _)
  have hm' : ((s \ {i}).lcm n) * full (s.lcm n) q ≡
    ((s \ {i}).lcm n) * 0 [MOD n i] := by
    rw [mul_zero]
    exact Nat.modEq_zero_iff_dvd.mpr hd
  exact (Nat.modEq_zero_iff_dvd.mp (hm'.cancel_left_div_gcd
    (Nat.pos_of_ne_zero (hn _ hi)))).trans (full_dvd _ _)

open Erdos282

/-- The set of roots in an actual finite greedy trajectory, including the
least-available-denominator check at every step. -/
inductive Word : Set ℕ → ℚ → Finset ℕ → Prop
  | nil (A : Set ℕ) : Word A 0 ∅
  | step {A : Set ℕ} {x : ℚ} {j : ℕ} {u : Finset ℕ}
      (hx : 0 < x) (hj : 0 < j) (ha : j^2 ∈ A)
      (hmin : sInf {d : ℕ | d ∈ A ∧ 1/x ≤ (d:ℚ)} = j^2)
      (htail : Word (A \ {j^2}) (x - 1/(j:ℚ)^2) u) :
      Word A x (insert j u)

theorem word_represents {A : Set ℕ} {x : ℚ} {u : Finset ℕ} (h : Word A x u) :
    (∀ j ∈ u, j ≠ 0 ∧ j^2 ∈ A) ∧ x = ∑ j ∈ u, 1/(j:ℚ)^2 := by
  induction h with
  | nil => simp
  | @step A x j u _ hj ha _ _ ih =>
    have hn : j ∉ u := by
      intro h
      exact (ih.1 j h).2.2 (Set.mem_singleton _)
    constructor
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | h
      · exact ⟨hj.ne',ha⟩
      · exact ⟨(ih.1 k h).1,(ih.1 k h).2.1⟩
    rw [Finset.sum_insert hn, ← ih.2]
    ring

/-- There is always a next affordable unused square at a positive state. -/
theorem next_step {A : Set ℕ} {x : ℚ} {k : ℕ} (hx : 0 < x)
    (hsq : A ⊆ {d | IsSquare d}) (hall : ∀ i : ℕ, k < i → i^2 ∈ A) :
    ∃ j : ℕ, 0 < j ∧ j^2 ∈ A ∧
      sInf {d : ℕ | d ∈ A ∧ 1/x ≤ (d:ℚ)} = j^2 ∧ 0 ≤ x - 1/(j:ℚ)^2 ∧
      ∀ i : ℕ, max k j < i → i^2 ∈ A \ {j^2} := by
  obtain ⟨w,hw⟩ := exists_nat_gt (1/x)
  let m := k+w+1
  have hwm : w ≤ m^2 := by
    have hmw : w ≤ m := by unfold m; omega
    have h1 : 1 ≤ m := by unfold m; omega
    exact hmw.trans (by rw [pow_two]; simpa using Nat.mul_le_mul_left m h1)
  have hsub : 1/x ≤ ((m^2:ℕ):ℚ) := hw.le.trans (by exact_mod_cast hwm)
  let D := {d : ℕ | d ∈ A ∧ 1/x ≤ (d:ℚ)}
  obtain ⟨ha,hscale⟩ := show sInf D ∈ D from Nat.sInf_mem
    ⟨m^2,hall m (by unfold m; omega), hsub⟩
  obtain ⟨j,hj⟩ := hsq ha
  rw [← pow_two] at hj
  rw [hj] at ha hscale
  have hj0 : 0 < j := by
    by_contra! h
    have hz : j = 0 := by omega
    rw [hz] at hscale
    have hx' : 0 < 1/x := by positivity
    norm_num at hscale
    linarith
  refine ⟨j,hj0,ha,hj,?_,?_⟩
  · rw [Nat.cast_pow] at hscale
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    rwa [div_le_iff₀ hx,mul_comm] at hscale
  · intro i hi
    have hi' := max_lt_iff.mp hi
    exact ⟨hall _ hi'.1,(Nat.pow_lt_pow_left hi'.2 (by decide : 2 ≠ 0)).ne'⟩

/-- Every upstream stop yields such a word, with no growth cutoff or
restriction to the ordinary regime. -/
theorem word_of_stop {A : Set ℕ} {x : ℚ} {k t : ℕ}
    (hx : 0 ≤ x) (hsq : A ⊆ {d | IsSquare d}) (hall : ∀ i : ℕ, k < i → i^2 ∈ A)
    (ht : greedyUnitFractionRem A x t = 0) :
    ∃ u, Word A x u := by
  induction t generalizing A x k with
  | _ =>
    by_cases hz : x = 0
    · rw [hz]
      exact ⟨∅,Word.nil A⟩
    have hx' := lt_of_le_of_ne hx (Ne.symm hz)
    obtain ⟨j,hj,ha,hmin,hr,hall'⟩ := next_step hx' hsq hall
    rw [greedyUnitFractionRem,if_neg hx'.not_ge] at ht
    simp only [hmin,Nat.cast_pow] at ht
    suffices ∃ u, Word (A \ {j^2}) (x-1/(j:ℚ)^2) u by
      obtain ⟨u,hu⟩ := this
      exact ⟨insert j u,Word.step hx' hj ha hmin hu⟩
    first
    | rw [ht]; exact ⟨∅, Word.nil _⟩
    | rename_i t ih
      exact ih hr (fun _ h => hsq h.1) hall' ht

/-- The terminal accounting result for the upstream square greedy recursion.
The root finset is certified by a Word, including every greedy choice. -/
theorem upstream_charge {t : ℕ} (hq : q ≠ 0) (hc : Nat.Coprime a q)
    (ht : greedyUnitFractionRem {d | IsSquare d} ((a:ℚ)/q) t = 0) :
    ∃ u, Word {d | IsSquare d} ((a:ℚ)/q) u ∧
      let L := u.lcm id
      L^2 * extra L q ∣ full L q * u.prod id ∧
      L^2 * inertOdd q ∣ squarePart q * u.prod id ∧
      (∀ v : Finset ℕ, v.card ≤ 2 → extra L q ∣ (u \ v).lcm id) ∧
      (∀ j ∈ u, j / Nat.gcd j ((u \ {j}).lcm id) ∣ squarePart q) := by
  obtain ⟨u,hu⟩ := word_of_stop (k:=0) (by positivity) Set.Subset.rfl
    (fun i _ => ⟨i,pow_two _⟩) ht
  obtain ⟨hmem,heq⟩ := word_represents hu
  have hn : ∀ j ∈ u, id j ≠ (0:ℕ) := fun j hj => (hmem j hj).1
  exact ⟨u,hu,terminal_charge hq hc hn heq,gauss_divisibility hq hc hn heq,
    erase_two hq hn heq,root_excess hq hc hn heq⟩

/-- The radical and its missing power factor. -/
def rad (M : ℕ) : ℕ := ∏ p ∈ M.primeFactors, p

def missing (M : ℕ) := M / rad M

theorem missing_spec (M : ℕ) : rad M * missing M = M :=
  Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd M)

/-- Numerator of the reduced ratio (a/b)/(1/N²). This numerator is also
the multiplicative height of the coefficient pair when a/b ≥ 1/N². -/
def pairNum (a b N : ℕ) := a * N^2 / Nat.gcd (a * N^2) b

theorem pairNum_spec {b N : ℕ} (hc : Nat.Coprime a b) :
    pairNum a b N * Nat.gcd b (N^2) = a * N^2 := by
  unfold pairNum
  rw [hc.gcd_mul_left_cancel, Nat.gcd_comm b]
  exact Nat.div_mul_cancel (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)

/-- Finite arithmetic step in the height argument. The height bound
is an explicit hypothesis with multiplicative slack K. -/
theorem gauss_gcd {b N K : ℕ} (ha : 0 < a) (hc : Nat.Coprime a b)
    (hheight : pairNum a b N ≤ K * rad (a*L)) :
    N^2 * missing (a*L) ≤ K * Nat.gcd b (N^2) * L := by
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    _ = pairNum a b N * Nat.gcd b (N^2) * missing (a*L) := by
      rw [pairNum_spec hc, mul_assoc]
    _ ≤ K * rad (a*L) * Nat.gcd b (N^2) * missing (a*L) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hheight)
    _ = K * Nat.gcd b (N^2) * (rad (a*L) * missing (a*L)) := by ring
    _ = _ := by rw [missing_spec]; ring

/-- Convert a suffix height bound into a global inequality with the full
inert gain and the exact radical loss. The suffix denominator b and the
global denominator q have separate roles. The real-height input, when
available, must first be converted to the inequality hheight. -/
theorem gauss_budget {b N K u : ℕ} (hq : q ≠ 0) (hc : Nat.Coprime u q)
    (hn : ∀ i ∈ s, n i ≠ 0)
    (heq : (u:ℚ)/q = ∑ i ∈ s, 1/(n i:ℚ)^2) (hsub : L ∣ s.lcm n)
    (ha : 0 < a) (hab : Nat.Coprime a b)
    (hheight : pairNum a b N ≤ K * rad (a*L)) :
    N^4 * missing (a*L)^2 * extra (s.lcm n) q ≤
      K^2 * (Nat.gcd b (N^2))^2 * full (s.lcm n) q * s.prod n := by
  have h1 := gauss_gcd ha hab hheight
  have hL := Nat.le_of_dvd (Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr hn)) hsub
  have h2 := Nat.pow_le_pow_left (h1.trans (Nat.mul_le_mul_left _ hL)) 2
  have hbudget := Nat.le_of_dvd
    (Nat.pos_of_ne_zero (mul_ne_zero (build_ne _ _) (Finset.prod_ne_zero_iff.mpr hn)))
    (terminal_charge hq hc hn heq)
  calc
    _ = (N^2 * missing (a*L))^2 * extra (s.lcm n) q := by ring
    _ ≤ (K * Nat.gcd b (N^2) * s.lcm n)^2 * extra (s.lcm n) q :=
      Nat.mul_le_mul_right _ h2
    _ = K^2 * (Nat.gcd b (N^2))^2 * ((s.lcm n)^2 * extra (s.lcm n) q) := by ring
    _ ≤ K^2 * (Nat.gcd b (N^2))^2 * (full (s.lcm n) q * s.prod n) :=
      Nat.mul_le_mul_left _ hbudget
    _ = _ := by ring

end OMA.TerminalLCM
