import FormalConjectures.ErdosProblems.«282»

/-!
# Five-Copy Mod-8 Dyadic Debt Law for Square-Denominator Egyptian Fractions

For `Erdos282.erdos_282.variants.sq`, previous residue-debt modules (`ResidueDebt.lean`, `Dyadic.lean`)
assigned fresh multiplicity `4` to the prime `p = 2` when `2 * v₂(L) > v₂(b)`.
Here we exploit `(2z + 1)² ≡ 1 (mod 8)` and `(2(2z + 1))² ≡ 4 (mod 8)` in `ZMod 8` to prove that
whenever `v₂(b) + 3 ≤ 2 * v₂(L)` (which holds automatically whenever `v₂(L) ≥ 2` and `v₂(b) ≤ 1`,
in particular on `x = 1/2` from step 3 onward and on every odd-denominator input touching a multiple of `4`):
1. The top dyadic tier `{j ∈ s | v₂(n_j) = v₂(L)}` has cardinality a positive multiple of `4` (`≥ 4`),
2. If the top tier has cardinality `≡ 4 (mod 8)` (e.g. `4`), the sub-maximal tier `{j ∈ s | v₂(n_j) = v₂(L) - 1}`
   MUST have odd cardinality (`≥ 1`),
3. Consequently, at least **5** terms lie in the top two dyadic tiers `{v₂(L), v₂(L) - 1}`, and
4. `2 ^ (5 * v₂(L) - 1)` divides `∏ j ∈ s, n_j` (strictly upgrading `4 * v₂(L)` to `5 * v₂(L) - 1`).
-/

namespace GeminiDyadicFive

open Finset

lemma odd_sq_mod8 {x : ℕ} (hx : ¬ 2 ∣ x) : ((x : ZMod 8) ^ 2) = 1 := by
  have hu : ∀ z : ZMod 8, (2 * z + 1) ^ 2 = 1 := by decide
  rw [show x = 2 * (x / 2) + 1 by omega]
  push_cast
  exact hu _

lemma twice_odd_sq_mod8 {x : ℕ} (h2 : 2 ∣ x) (h4 : ¬ 4 ∣ x) : ((x : ZMod 8) ^ 2) = 4 := by
  obtain ⟨y, rfl⟩ := h2
  have hy_odd : ¬ 2 ∣ y := by
    intro hy2
    obtain ⟨z, rfl⟩ := hy2
    exact h4 ⟨z, by ring⟩
  have hy1 : (y : ZMod 8) ^ 2 = 1 := odd_sq_mod8 hy_odd
  calc ((2 * y : ℕ) : ZMod 8) ^ 2 = (2 : ZMod 8) ^ 2 * (y : ZMod 8) ^ 2 := by push_cast; ring
    _ = 4 * 1 := by rw [hy1]; norm_num
    _ = 4 := by norm_num

lemma mult4_sq_mod8 {x : ℕ} (h4 : 4 ∣ x) : ((x : ZMod 8) ^ 2) = 0 := by
  obtain ⟨y, rfl⟩ := h4
  have h4z : ((4 : ZMod 8) ^ 2) = 0 := by decide
  calc ((4 * y : ℕ) : ZMod 8) ^ 2 = ((4 : ZMod 8) ^ 2) * (y : ZMod 8) ^ 2 := by push_cast; ring
    _ = 0 := by rw [h4z, zero_mul]

lemma clear_squares_eq {ι : Type*} [DecidableEq ι] {s : Finset ι} {n : ι → ℕ} {a b L : ℕ}
    (hb : b ≠ 0) (hL : L ≠ 0) (hdiv : ∀ j ∈ s, n j ∣ L)
    (heq : (a : ℚ) / b = ∑ j ∈ s, 1 / (n j : ℚ) ^ 2) :
    b * (∑ j ∈ s, (L / n j) ^ 2) = a * L ^ 2 := by
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hLQ : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  have hsum : (∑ j ∈ s, ((L / n j : ℕ) : ℚ) ^ 2) = (L : ℚ) ^ 2 * ∑ j ∈ s, 1 / (n j : ℚ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hnj : n j ≠ 0 := fun h0 => hL (Nat.eq_zero_of_zero_dvd (h0 ▸ hdiv j hj))
    have hnjQ : (n j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hnj
    have hd : ((L / n j : ℕ) : ℚ) * (n j : ℚ) = (L : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hdiv j hj)
    field_simp [hnjQ]
    nlinarith [hd]
  have hQ : (b : ℚ) * (∑ j ∈ s, ((L / n j : ℕ) : ℚ) ^ 2) = (a : ℚ) * (L : ℚ) ^ 2 := by
    rw [hsum, ← mul_assoc, mul_comm (b : ℚ) ((L : ℚ) ^ 2), mul_assoc]
    have hab : (b : ℚ) * (∑ j ∈ s, 1 / (n j : ℚ) ^ 2) = (a : ℚ) := by
      rw [← heq]; field_simp [hbQ]
    rw [hab, mul_comm]
  exact_mod_cast hQ

/-- **Main 5-Copy Mod-8 Dyadic Debt Theorem**:
Whenever `(a : ℚ) / b = ∑ j ∈ s, 1 / (n j)²` with `L = s.lcm n` and `v₂(b) + 3 ≤ 2 * v₂(L)`,
at least 5 elements of `s` have 2-adic valuation `≥ v₂(L) - 1` (at least 4 at `v₂(L)`), and
`2 ^ (5 * v₂(L) - 1)` divides `∏ j ∈ s, n j`. -/
theorem dyadic_five_debt {ι : Type*} [DecidableEq ι] {s : Finset ι} {n : ι → ℕ} {a b : ℕ}
    (hb : b ≠ 0) (hn : ∀ j ∈ s, n j ≠ 0)
    (heq : (a : ℚ) / b = ∑ j ∈ s, 1 / (n j : ℚ) ^ 2)
    (hlevel : b.factorization 2 + 3 ≤ 2 * (s.lcm n).factorization 2) :
    let L := s.lcm n
    let e := L.factorization 2
    let top := s.filter (fun j => (n j).factorization 2 = e)
    let tier2 := s.filter (fun j => e ≤ (n j).factorization 2 + 1)
    4 ≤ top.card ∧ top.card % 4 = 0 ∧ 5 ≤ tier2.card ∧ 2 ^ (5 * e - 1) ∣ ∏ j ∈ s, n j := by
  intro L e top tier2
  change b.factorization 2 + 3 ≤ 2 * e at hlevel
  have he_ge2 : 2 ≤ e := by omega
  have hL : L ≠ 0 := by
    change s.lcm n ≠ 0
    exact lcm_ne_zero_iff.mpr hn
  have hdiv : ∀ j ∈ s, n j ∣ L := fun j hj => dvd_lcm hj
  have hclear := clear_squares_eq hb hL hdiv heq
  -- Divide out `2 ^ (b.factorization 2)` to deduce `8 ∣ ∑ j ∈ s, (L / n j)^2`
  let k := b.factorization 2
  let b_odd := ordCompl[2] b
  have hb_eq : 2 ^ k * b_odd = b := Nat.ordProj_mul_ordCompl_eq_self b 2
  have hb_not2 : ¬ 2 ∣ b_odd := Nat.not_dvd_ordCompl Nat.prime_two hb
  have h2e_dvd_L2 : 2 ^ (2 * e) ∣ L ^ 2 := by
    have he_dvd_L : 2 ^ e ∣ L := Nat.ordProj_dvd L 2
    obtain ⟨L_odd, hL_eq⟩ := he_dvd_L
    refine ⟨L_odd ^ 2, ?_⟩
    rw [hL_eq]
    ring
  have hk3_dvd_L2 : 2 ^ (k + 3) ∣ a * L ^ 2 := by
    have hpow : 2 ^ (k + 3) ∣ 2 ^ (2 * e) := Nat.pow_dvd_pow 2 hlevel
    exact dvd_mul_of_dvd_right (dvd_trans hpow h2e_dvd_L2) a
  obtain ⟨rhs_q, hrhs⟩ := hk3_dvd_L2
  have hcancel : b_odd * (∑ j ∈ s, (L / n j) ^ 2) = 8 * rhs_q := by
    have hpow_pos : 0 < 2 ^ k := by positivity
    apply Nat.eq_of_mul_eq_mul_left hpow_pos
    calc 2 ^ k * (b_odd * ∑ j ∈ s, (L / n j) ^ 2)
        = (2 ^ k * b_odd) * ∑ j ∈ s, (L / n j) ^ 2 := by ring
      _ = b * ∑ j ∈ s, (L / n j) ^ 2 := by rw [hb_eq]
      _ = a * L ^ 2 := hclear
      _ = 2 ^ (k + 3) * rhs_q := hrhs
      _ = 2 ^ k * (8 * rhs_q) := by rw [pow_add]; ring
  have hcop8 : Nat.Coprime b_odd 8 := by
    have hcop2 : Nat.Coprime 2 b_odd := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hb_not2
    exact hcop2.symm.pow_right 3
  have h8_dvd_sum : 8 ∣ ∑ j ∈ s, (L / n j) ^ 2 :=
    hcop8.symm.dvd_of_dvd_mul_left ⟨rhs_q, hcancel⟩
  have hsum_mod8 : (∑ j ∈ s, ((L / n j : ℕ) : ZMod 8) ^ 2) = 0 := by
    have hcast : ((∑ j ∈ s, (L / n j) ^ 2 : ℕ) : ZMod 8) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 8).mpr h8_dvd_sum
    push_cast at hcast
    exact hcast
  -- Partition `s` by `v₂(n j)`: `= e` (`top`), `= e - 1` (`sub`), and `≤ e - 2`
  let sub := s.filter (fun j => (n j).factorization 2 = e - 1)
  have hval_le : ∀ j ∈ s, (n j).factorization 2 ≤ e := by
    intro j hj
    exact (Nat.factorization_le_iff_dvd (hn j hj) hL).mpr (hdiv j hj) 2
  have hquot_ne : ∀ j ∈ s, L / n j ≠ 0 := by
    intro j hj h0
    have := Nat.div_mul_cancel (hdiv j hj)
    rw [h0, zero_mul] at this
    exact hL this.symm
  have hquot_val : ∀ j ∈ s, (L / n j).factorization 2 = e - (n j).factorization 2 := by
    intro j hj
    rw [Nat.factorization_div (hdiv j hj), Finsupp.tsub_apply]
  have hterm_mod8 : ∀ j ∈ s, ((L / n j : ℕ) : ZMod 8) ^ 2 =
      if j ∈ top then 1 else if j ∈ sub then 4 else 0 := by
    intro j hj
    have hqv := hquot_val j hj
    have hvle := hval_le j hj
    have hqne := hquot_ne j hj
    by_cases htop : j ∈ top
    · rw [if_pos htop]
      have hve : (n j).factorization 2 = e := (Finset.mem_filter.mp htop).2
      have hnot2 : ¬ 2 ∣ (L / n j) := by
        rw [Nat.prime_two.dvd_iff_one_le_factorization hqne, hqv, hve]
        omega
      exact odd_sq_mod8 hnot2
    · rw [if_neg htop]
      have hvne : (n j).factorization 2 ≠ e := fun heq' => htop (Finset.mem_filter.mpr ⟨hj, heq'⟩)
      by_cases hsub : j ∈ sub
      · rw [if_pos hsub]
        have hve1 : (n j).factorization 2 = e - 1 := (Finset.mem_filter.mp hsub).2
        have h2 : 2 ∣ (L / n j) := by
          rw [Nat.prime_two.dvd_iff_one_le_factorization hqne, hqv, hve1]
          omega
        have h4 : ¬ 4 ∣ (L / n j) := by
          change ¬ 2 ^ 2 ∣ (L / n j)
          rw [Nat.prime_two.pow_dvd_iff_le_factorization hqne, hqv, hve1]
          omega
        exact twice_odd_sq_mod8 h2 h4
      · rw [if_neg hsub]
        have hvne1 : (n j).factorization 2 ≠ e - 1 := fun heq' => hsub (Finset.mem_filter.mpr ⟨hj, heq'⟩)
        have h4 : 4 ∣ (L / n j) := by
          change 2 ^ 2 ∣ (L / n j)
          rw [Nat.prime_two.pow_dvd_iff_le_factorization hqne, hqv]
          omega
        exact mult4_sq_mod8 h4
  -- Evaluate the sum in ZMod 8
  have hdisj : Disjoint top sub := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    omega
  have hsum_eval : (∑ j ∈ s, ((L / n j : ℕ) : ZMod 8) ^ 2) =
      (top.card : ZMod 8) + 4 * (sub.card : ZMod 8) := by
    have h1 : (∑ j ∈ s, ((L / n j : ℕ) : ZMod 8) ^ 2) =
        ∑ j ∈ s, (if j ∈ top then (1 : ZMod 8) else if j ∈ sub then 4 else 0) :=
      Finset.sum_congr rfl hterm_mod8
    rw [h1]
    have hsplit : ∀ j ∈ s, (if j ∈ top then (1 : ZMod 8) else if j ∈ sub then 4 else 0) =
        (if j ∈ top then (1 : ZMod 8) else 0) + (if j ∈ sub then (4 : ZMod 8) else 0) := by
      intro j _
      by_cases ht : j ∈ top
      · have hsnot : j ∉ sub := Finset.disjoint_left.mp hdisj ht
        simp [ht, hsnot]
      · simp [ht]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have htop_sub : top ⊆ s := Finset.filter_subset _ s
    have hsub_sub : sub ⊆ s := Finset.filter_subset _ s
    have hsum_top : (∑ j ∈ s, if j ∈ top then (1 : ZMod 8) else 0) = (top.card : ZMod 8) := by
      rw [← Finset.sum_filter]
      have : s.filter (fun j => j ∈ top) = top := by
        ext j; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => htop_sub h
      rw [this]; simp
    have hsum_sub : (∑ j ∈ s, if j ∈ sub then (4 : ZMod 8) else 0) = 4 * (sub.card : ZMod 8) := by
      rw [← Finset.sum_filter]
      have : s.filter (fun j => j ∈ sub) = sub := by
        ext j; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hsub_sub h
      rw [this]; simp [mul_comm]
    rw [hsum_top, hsum_sub]
  rw [hsum_mod8] at hsum_eval
  -- `top` is nonempty because `e = v₂(lcm s n) ≥ 2`!
  have htop_ne : top.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hlcm_dvd : L ∣ 2 ^ (e - 1) * ordCompl[2] L := by
      change s.lcm n ∣ _
      apply Finset.lcm_dvd
      intro j hj
      have hvne : (n j).factorization 2 ≠ e := fun he' => by
        have : j ∈ top := Finset.mem_filter.mpr ⟨hj, he'⟩
        rw [hemp] at this
        exact Finset.notMem_empty j this
      have hvle := hval_le j hj
      have hv_le1 : (n j).factorization 2 ≤ e - 1 := by omega
      have h2part : 2 ^ (n j).factorization 2 ∣ 2 ^ (e - 1) := Nat.pow_dvd_pow 2 hv_le1
      have hodd_part : ordCompl[2] (n j) ∣ ordCompl[2] L :=
        Nat.ordCompl_dvd_ordCompl_of_dvd (hdiv j hj) 2
      have hdecomp : 2 ^ (n j).factorization 2 * ordCompl[2] (n j) = n j :=
        Nat.ordProj_mul_ordCompl_eq_self (n j) 2
      rw [← hdecomp]
      exact mul_dvd_mul h2part hodd_part
    have hL_decomp : 2 ^ e * ordCompl[2] L = L := Nat.ordProj_mul_ordCompl_eq_self L 2
    have hord_pos : 0 < ordCompl[2] L := Nat.ordCompl_pos 2 hL
    have hpow_le : 2 ^ e * ordCompl[2] L ≤ 2 ^ (e - 1) * ordCompl[2] L := by
      rw [hL_decomp]
      exact Nat.le_of_dvd (by positivity) hlcm_dvd
    have h2lt : 2 ^ (e - 1) < 2 ^ e := Nat.pow_lt_pow_right (by decide) (by omega)
    nlinarith
  have htop_pos : 0 < top.card := Finset.Nonempty.card_pos htop_ne
  -- Extract mod-8 arithmetic from `(top.card : ZMod 8) + 4 * (sub.card : ZMod 8) = 0`
  have hmod8_nat : (top.card + 4 * sub.card) % 8 = 0 := by
    have hcast : ((top.card + 4 * sub.card : ℕ) : ZMod 8) = 0 := by
      push_cast
      exact hsum_eval.symm
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 8).mp hcast)
  have htop_mod4 : top.card % 4 = 0 := by omega
  have htop_ge4 : 4 ≤ top.card := by omega
  -- Either `8 ≤ top.card` OR `top.card = 4` and `1 ≤ sub.card`!
  have hcases : 8 ≤ top.card ∨ (top.card = 4 ∧ 1 ≤ sub.card) := by omega
  have hunion_sub_tier2 : top ∪ sub ⊆ tier2 := by
    intro j hj
    rcases Finset.mem_union.mp hj with ht | hs
    · obtain ⟨hjs, hve⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hjs, by omega⟩
    · obtain ⟨hjs, hve1⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hjs, by omega⟩
  have htier2_ge5 : 5 ≤ tier2.card := by
    have hcard_u : top.card + sub.card ≤ tier2.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hunion_sub_tier2
    omega
  have hprod_ne : (∏ j ∈ s, n j) ≠ 0 := Finset.prod_ne_zero_iff.mpr hn
  have hdvd_prod : 2 ^ (5 * e - 1) ∣ ∏ j ∈ s, n j := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hprod_ne, Nat.factorization_prod_apply hn]
    have hsub_s : top ∪ sub ⊆ s := by
      intro j hj
      rcases Finset.mem_union.mp hj with ht | hs
      · exact (Finset.mem_filter.mp ht).1
      · exact (Finset.mem_filter.mp hs).1
    have hsum_ge : ∑ j ∈ top ∪ sub, (n j).factorization 2 ≤ ∑ j ∈ s, (n j).factorization 2 :=
      Finset.sum_le_sum_of_subset hsub_s
    rw [Finset.sum_union hdisj] at hsum_ge
    have hsum_top_eq : ∑ j ∈ top, (n j).factorization 2 = top.card * e := by
      calc ∑ j ∈ top, (n j).factorization 2 = ∑ _j ∈ top, e :=
            Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
        _ = top.card * e := by simp
    have hsum_sub_eq : ∑ j ∈ sub, (n j).factorization 2 = sub.card * (e - 1) := by
      calc ∑ j ∈ sub, (n j).factorization 2 = ∑ _j ∈ sub, (e - 1) :=
            Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
        _ = sub.card * (e - 1) := by simp
    rw [hsum_top_eq, hsum_sub_eq] at hsum_ge
    rcases hcases with h8 | ⟨h4, hsub1⟩
    · have : 5 * e - 1 ≤ 8 * e := by omega
      have h8e : 8 * e ≤ top.card * e := Nat.mul_le_mul_right e h8
      omega
    · rw [h4] at hsum_ge
      have h1e : 1 * (e - 1) ≤ sub.card * (e - 1) := Nat.mul_le_mul_right (e - 1) hsub1
      omega
  exact ⟨htop_ge4, htop_mod4, htier2_ge5, hdvd_prod⟩

#check @dyadic_five_debt
#print axioms dyadic_five_debt

end GeminiDyadicFive
