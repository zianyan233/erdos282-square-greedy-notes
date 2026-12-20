import TerminalLCM

/-! # Inert-prime debts at every cut of a finite reciprocal-square sum

The indices in `s` and `t` represent the prefix and suffix, respectively.
No greedy inequalities or lowest-terms assumption are needed.
-/

namespace OMA.InertDebt
open OMA.TerminalLCM Finset

variable {ι : Type*} {s t : Finset ι} {n : ι → ℕ} {a q p e : ℕ}

/-- Record level at the cut. -/
def level (s : Finset ι) (n : ι → ℕ) (p : ℕ) : ℕ :=
  (s.lcm n).factorization p

/-- Positions reaching a fixed level, with the threshold kept fixed across cuts. -/
def copies (s : Finset ι) (n : ι → ℕ) (p e : ℕ) : Finset ι :=
  s.filter fun i => e ≤ (n i).factorization p

/-- Number of roots at the current record level. -/
def count (s : Finset ι) (n : ι → ℕ) (p : ℕ) : ℕ :=
  (copies s n p (level s n p)).card

/-- `debt 1` is D₂, `debt 2` is D₁. The argument counts copies already seen. -/
def debt (k q : ℕ) (s : Finset ι) (n : ι → ℕ) : ℕ :=
  build (s.lcm n) fun p =>
    if p % 4 = 3 ∧ ¬ p ∣ q ∧ count s n p = k then level s n p else 0

abbrev D₂ := @debt ι 1
abbrev D₁ := @debt ι 2

theorem debt_ne (k q : ℕ) (s : Finset ι) (n : ι → ℕ) : debt k q s n ≠ 0 :=
  build_ne _ _

theorem debt_exp (k q : ℕ) (s : Finset ι) (n : ι → ℕ) (hp : p.Prime) :
    (debt k q s n).factorization p =
      if p % 4 = 3 ∧ ¬ p ∣ q ∧ count s n p = k then level s n p else 0 :=
  build_exp hp (by intro h; simp [level, h])

theorem le_level {i : ι} (hn : ∀ j ∈ s, n j ≠ 0) (hi : i ∈ s) (p : ℕ) :
    (n i).factorization p ≤ level s n p :=
  (Nat.factorization_le_iff_dvd (hn _ hi) (lcm_ne_zero_iff.mpr hn)).mpr (dvd_lcm hi) p

theorem copies_dvd (hn : ∀ j ∈ s, n j ≠ 0) (hp : p.Prime) (e : ℕ) :
    copies s n p e = s.filter fun i => p ^ e ∣ n i := by
  ext i
  simp only [copies, mem_filter]
  exact and_congr_right fun hi => (hp.pow_dvd_iff_le_factorization (hn i hi)).symm

theorem count_eq (hn : ∀ j ∈ s, n j ≠ 0) (p : ℕ) :
    count s n p = (s.filter fun i => (n i).factorization p = level s n p).card := by
  unfold count copies
  apply congrArg Finset.card
  ext i
  simp only [mem_filter]
  exact and_congr_right fun hi => ⟨fun h => le_antisymm (le_level hn hi p) h, Eq.ge⟩

/-- Even a partially canceled prime with vₚ(q) < 2e needs three distinct
positions above threshold e. The final maximum can be strictly higher. -/
theorem three (hq : q ≠ 0) (hn : ∀ j ∈ s, n j ≠ 0)
    (heq : (a:ℚ)/q = ∑ j ∈ s, 1/(n j:ℚ)^2)
    (hp : p.Prime) (h3 : p % 4 = 3) (hcancel : q.factorization p < 2 * e)
    (he : e ≤ level s n p) : 3 ≤ (copies s n p e).card := by
  have hL := lcm_ne_zero_iff.mpr hn
  have hclear := clear hq hL (fun _ hi => dvd_lcm hi) heq
  have hzero := cancelled hp hq hL hclear
    (hcancel.trans_le (Nat.mul_le_mul_left 2 he))
  have hdiv := (hp.dvd_iff_one_le_factorization hL).mpr
    (show 1 ≤ level s n p by omega)
  apply ((maxima_many hp hL rfl hdiv hzero).2 h3).trans
  apply card_le_card
  intro i hi
  obtain ⟨hi, hu⟩ := mem_filter.mp hi
  have hd : n i ∣ s.lcm n := dvd_lcm hi
  have hz := Nat.factorization_eq_zero_of_not_dvd hu
  rw [Nat.factorization_div hd, Finsupp.tsub_apply] at hz
  exact mem_filter.mpr ⟨hi, he.trans (Nat.sub_eq_zero_iff_le.mp hz)⟩

theorem copies_charge (p e : ℕ) (hn : ∀ j ∈ t, n j ≠ 0) :
    (copies t n p e).card * e ≤ (t.prod n).factorization p := by
  rw [Nat.factorization_prod_apply hn]
  calc
    _ = ∑ _j ∈ copies t n p e, e := by simp
    _ ≤ ∑ j ∈ copies t n p e, (n j).factorization p :=
      sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)

variable [DecidableEq ι]

/-- A single equation subsumes the solitary and paired cases. In particular
a solitary record needs two distinct later positions. -/
theorem future (hq : q ≠ 0) (hn : ∀ j ∈ s ∪ t, n j ≠ 0)
    (heq : (a:ℚ)/q = ∑ j ∈ s ∪ t, 1/(n j:ℚ)^2)
    (hp : p.Prime) (h3 : p % 4 = 3)
    (hcancel : q.factorization p < 2 * level s n p) :
    3 ≤ count s n p + (copies t n p (level s n p)).card := by
  have hsub := (show s ⊆ s ∪ t from subset_union_left)
  have hns : ∀ j ∈ s, n j ≠ 0 := fun j hj => hn _ (hsub hj)
  have hlev : level s n p ≤ level (s ∪ t) n p :=
    (Nat.factorization_le_iff_dvd (lcm_ne_zero_iff.mpr hns)
      (lcm_ne_zero_iff.mpr hn)).mpr (lcm_dvd fun _ hj => dvd_lcm (hsub hj)) p
  have hc := three hq hn heq hp h3 hcancel hlev
  unfold copies at hc
  rw [filter_union] at hc
  exact hc.trans (card_union_le _ _)

/-- Product law at an arbitrary cut, without assuming the prefix and suffix
are ordered. Any partition of the indices works. -/
theorem ledger (hq : q ≠ 0) (hn : ∀ j ∈ s ∪ t, n j ≠ 0)
    (heq : (a:ℚ)/q = ∑ j ∈ s ∪ t, 1/(n j:ℚ)^2) :
    D₂ q s n ^ 2 * D₁ q s n ∣ t.prod n := by
  have ht : ∀ j ∈ t, n j ≠ 0 := fun j hj => hn _ (mem_union_right _ hj)
  have h2 : D₂ q s n ≠ 0 := debt_ne _ _ _ _
  have h1 : D₁ q s n ≠ 0 := debt_ne _ _ _ _
  apply (Nat.factorization_prime_le_iff_dvd
    (mul_ne_zero (pow_ne_zero 2 h2) h1) (prod_ne_zero_iff.mpr ht)).mp
  intro p hp
  rw [Nat.factorization_mul (pow_ne_zero 2 h2) h1, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    debt_exp _ _ _ _ hp, debt_exp _ _ _ _ hp]
  by_cases hh : p % 4 = 3 ∧ ¬ p ∣ q ∧ 0 < level s n p
  · obtain ⟨h3, hpq, he⟩ := hh
    have hfuture := future hq hn heq hp h3
      (by rw [Nat.factorization_eq_zero_of_not_dvd hpq]; omega)
    apply le_trans _ (copies_charge p (level s n p) ht)
    split_ifs with h h'
    · omega
    · rw [add_zero]
      exact Nat.mul_le_mul_right _ (by omega)
    · rw [mul_zero, zero_add]
      simpa using Nat.mul_le_mul_right (level s n p)
        (show 1 ≤ (copies t n p (level s n p)).card by omega)
    · simp
  · split_ifs <;> omega

/-- Strictly raising the record starts a new solitary count even if many
earlier roots attained the previous record. -/
theorem reset {i : ι} (hn : ∀ j ∈ insert i s, n j ≠ 0)
    (hr : level s n p < (n i).factorization p) :
    level (insert i s) n p = (n i).factorization p ∧
      count (insert i s) n p = 1 := by
  have hs : ∀ j ∈ s, n j ≠ 0 := fun _ hj => hn _ (mem_insert_of_mem hj)
  have hl : level (insert i s) n p = (n i).factorization p := by
    unfold level at *
    rw [factorization_lcm hs p] at hr
    rw [factorization_lcm hn, sup_insert, sup_of_le_left hr.le]
  refine ⟨hl, card_eq_one.mpr ⟨i, ?_⟩⟩
  rw [hl]
  ext j
  simp only [copies, mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h | h, hh⟩
    · exact h
    · exact (hr.not_ge (hh.trans (le_level hs h p))).elim
  · rintro rfl
    exact ⟨Or.inl rfl, le_rfl⟩

theorem reset_debt {i : ι} (hn : ∀ j ∈ insert i s, n j ≠ 0)
    (hr : level s n p < (n i).factorization p) (hp : p.Prime)
    (h3 : p % 4 = 3) (hpq : ¬ p ∣ q) :
    p ^ (n i).factorization p ∣ D₂ q (insert i s) n ∧
      ¬ p ∣ D₁ q (insert i s) n := by
  obtain ⟨hl, hc⟩ := reset hn hr
  rw [hp.pow_dvd_iff_le_factorization (debt_ne 1 q (insert i s) n),
    hp.dvd_iff_one_le_factorization (debt_ne 2 q (insert i s) n), debt_exp _ _ _ _ hp,
    debt_exp _ _ _ _ hp]
  simp [hc, hl, h3, hpq]

/-- After a reset at i, two later positions have to reach the new level. -/
theorem reset_future {i : ι} (hq : q ≠ 0)
    (hn : ∀ j ∈ insert i s ∪ t, n j ≠ 0)
    (heq : (a:ℚ)/q = ∑ j ∈ insert i s ∪ t, 1/(n j:ℚ)^2)
    (hr : level s n p < (n i).factorization p) (hp : p.Prime)
    (h3 : p % 4 = 3) (hpq : ¬ p ∣ q) :
    2 ≤ (t.filter fun j => p ^ (n i).factorization p ∣ n j).card := by
  have hs : ∀ j ∈ insert i s, n j ≠ 0 := fun _ hj => hn _ (mem_union_left _ hj)
  have ht : ∀ j ∈ t, n j ≠ 0 := fun _ hj => hn _ (mem_union_right _ hj)
  obtain ⟨hl,hc⟩ := reset hs hr
  have hh := future hq hn heq hp h3
    (by rw [hl, Nat.factorization_eq_zero_of_not_dvd hpq]; omega)
  rw [hc, hl, copies_dvd ht hp] at hh
  omega

/-- A solitary debt is still covered after deleting any one later position.
This bounds every pair of candidate closing roots simultaneously. -/
theorem after_erase (hq : q ≠ 0) (hn : ∀ j ∈ s ∪ t, n j ≠ 0)
    (heq : (a:ℚ)/q = ∑ j ∈ s ∪ t, 1/(n j:ℚ)^2) (i : ι) :
    D₂ q s n ∣ (t.erase i).lcm n := by
  have ht : ∀ j ∈ t.erase i, n j ≠ 0 :=
    fun _ hj => hn _ (mem_union_right _ (mem_of_mem_erase hj))
  apply (Nat.factorization_prime_le_iff_dvd (debt_ne 1 q s n) (lcm_ne_zero_iff.mpr ht)).mp
  intro p hp
  rw [debt_exp _ _ _ _ hp]
  split_ifs with hh
  · obtain ⟨h3, hpq, hc⟩ := hh
    by_cases he : level s n p = 0
    · simp [he]
    have hf := future hq hn heq hp h3
      (by rw [Nat.factorization_eq_zero_of_not_dvd hpq]; omega)
    have hsub : ¬ copies t n p (level s n p) ⊆ {i} := by
      intro h
      have he' := card_le_card h
      rw [card_singleton] at he'
      omega
    obtain ⟨j,hj,hne⟩ := not_subset.mp hsub
    obtain ⟨hj, he'⟩ := mem_filter.mp hj
    exact he'.trans (le_level ht (mem_erase.mpr ⟨mt mem_singleton.mpr hne, hj⟩) p)
  · exact Nat.zero_le _

/-- With a single position left every solitary debt has disappeared. -/
theorem last {i : ι} (hq : q ≠ 0) (hn : ∀ j ∈ s ∪ {i}, n j ≠ 0)
    (heq : (a:ℚ)/q = ∑ j ∈ s ∪ {i}, 1/(n j:ℚ)^2) :
    D₂ q s n = 1 ∧ D₁ q s n ∣ n i := by
  have h2 : D₂ q s n = 1 := Nat.eq_one_of_dvd_one (by
    simpa using after_erase hq hn heq i)
  exact ⟨h2, by simpa [h2] using ledger hq hn heq⟩

/-- With two positions left every solitary debt divides their gcd. -/
theorem last_two {i j : ι} (hij : i ≠ j) (hq : q ≠ 0)
    (hn : ∀ h ∈ s ∪ {i,j}, n h ≠ 0)
    (heq : (a:ℚ)/q = ∑ h ∈ s ∪ {i,j}, 1/(n h:ℚ)^2) :
    D₂ q s n ∣ (n i).gcd (n j) ∧ D₂ q s n ^ 2 * D₁ q s n ∣ n i * n j := by
  refine ⟨Nat.dvd_gcd ?_ ?_, by simpa [hij] using ledger hq hn heq⟩

  · have h : ({i,j} : Finset ι).erase j = {i} := by ext x; simp; grind
    simpa [h] using after_erase hq hn heq j
  · have h : ({i,j} : Finset ι).erase i = {j} := by ext x; simp; grind
    have h' := after_erase hq hn heq i
    rw [h] at h'
    simpa using h'

end OMA.InertDebt
