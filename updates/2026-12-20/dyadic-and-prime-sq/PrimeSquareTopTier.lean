import FormalConjectures.ErdosProblems.«282»

/-!
# Universal `ZMod (p²)` Top-Tier Law & Mod-9 Rigidity for Square-Denominator Egyptian Fractions

For `Erdos282.erdos_282.variants.sq`, previous inert-debt modules (`TerminalLCM.lean`, `InertDebt.lean`,
`FinalFive.character`) reduced the cleared square identity `b * ∑ (L / n_j)² = a * L²` modulo `p` (`ZMod p`).
Here we observe a fundamental quadratic-valuation phenomenon valid for **every** prime `p`:
- Whenever `v_p(b) + 2 ≤ 2 * v_p(L)` (which holds automatically whenever `p ∤ b` and `p ∣ L`!),
  `p²` divides the entire cleared square sum `∑_{j ∈ s} (L / n_j)²`.
- Crucially, for **every** non-maximal term `v_p(n_j) < v_p(L)`, `p` divides `L / n_j`, so **`p²` divides `(L / n_j)²`**!
  Unlike `p = 2` in `ZMod 8` (where `v₂ = e - 1` contributed `4 mod 8`), modulo `p²` **every sub-maximal tier
  vanishes identically**, isolating the top tier `top_p = {j ∈ s | v_p(n_j) = v_p(L)}` in `ZMod (p²)`!

From this we prove three main theorems:
1. `top_tier_mod_prime_sq`: `p² ∣ ∑ j ∈ top_p, (L / n_j)²` (and `∑ j ∈ top_p, ((L / n_j) : ZMod (p²))² = 0`)
   for EVERY prime `p` with `v_p(b) + 2 ≤ 2 * v_p(L)`.
2. `mod_nine_three_copy_rigidity` (`p = 3`, `ZMod 9`): in the minimal 3-copy case `top_3 = {i₁, i₂, i₃}`,
   the three cleared mod-9 squares `((L / n_{i_r}) : ZMod 9)² ∈ {1, 4, 7}` can NEVER be all equal and can
   NEVER be pairwise distinct (forcing an exact `2 + 1` split in `{1, 4, 7}`).
3. `solitary_pair_completion_mod_prime_sq`: lifting `FinalFive.character` from `ZMod p` to `ZMod (p²)` —
   any two-term completion `{i, j}` of a solitary `p ≡ 3 (mod 4)` record `k₀ ∈ s` at level `e = v_p(L)`
   must satisfy `(n i).factorization p = e`, `(n j).factorization p = e`, AND
   `p² ∣ (L / n k₀)² + (L / n i)² + (L / n j)²`.
-/

namespace GeminiPrimeSquareTopTier

open Finset

lemma clear_squares_eq {ι : Type*} [DecidableEq ι] {s : Finset ι} {n : ι → ℕ} {a b L : ℕ}
    (hb : b ≠ 0) (hL : L ≠ 0) (hdiv : ∀ j ∈ s, n j ∣ L)
    (heq : (a : ℚ) / b = ∑ j ∈ s, 1 / (n j : ℚ) ^ 2) :
    b * (∑ j ∈ s, (L / n j) ^ 2) = a * L ^ 2 := by
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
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

/-- **Theorem 1 (Universal `ZMod (p²)` Top-Tier Isolation)**:
For ANY prime `p`, if `(a : ℚ) / b = ∑ j ∈ s, 1 / (n j)²` with `L = s.lcm n` and
`v_p(b) + 2 ≤ 2 * v_p(L)`, then `p²` divides the isolated top-tier square sum
`∑ j ∈ top_p, (L / n j)²`, and in `ZMod (p²)` we have `∑ j ∈ top_p, ((L / n j) : ZMod (p²))² = 0`. -/
theorem top_tier_mod_prime_sq {ι : Type*} [DecidableEq ι] {s : Finset ι} {n : ι → ℕ} {a b p : ℕ}
    (hp : p.Prime) (hb : b ≠ 0) (hn : ∀ j ∈ s, n j ≠ 0)
    (heq : (a : ℚ) / b = ∑ j ∈ s, 1 / (n j : ℚ) ^ 2)
    (hlevel : b.factorization p + 2 ≤ 2 * (s.lcm n).factorization p) :
    let L := s.lcm n
    let e := L.factorization p
    let top := s.filter (fun j => (n j).factorization p = e)
    p ^ 2 ∣ (∑ j ∈ top, (L / n j) ^ 2) ∧
      (∑ j ∈ top, ((L / n j : ℕ) : ZMod (p ^ 2)) ^ 2) = 0 := by
  intro L e top
  change b.factorization p + 2 ≤ 2 * e at hlevel
  have hL : L ≠ 0 := by
    change s.lcm n ≠ 0
    exact lcm_ne_zero_iff.mpr hn
  have hdiv : ∀ j ∈ s, n j ∣ L := fun j hj => dvd_lcm hj
  have hclear := clear_squares_eq hb hL hdiv heq
  let k := b.factorization p
  let b_rem := ordCompl[p] b
  have hb_eq : p ^ k * b_rem = b := Nat.ordProj_mul_ordCompl_eq_self b p
  have hb_notp : ¬ p ∣ b_rem := Nat.not_dvd_ordCompl hp hb
  have h2e_dvd_L2 : p ^ (2 * e) ∣ L ^ 2 := by
    have he_dvd_L : p ^ e ∣ L := Nat.ordProj_dvd L p
    obtain ⟨L_rem, hL_eq⟩ := he_dvd_L
    refine ⟨L_rem ^ 2, ?_⟩
    rw [hL_eq]; ring
  have hk2_dvd_rhs : p ^ (k + 2) ∣ a * L ^ 2 := by
    have hpow : p ^ (k + 2) ∣ p ^ (2 * e) := Nat.pow_dvd_pow p hlevel
    exact dvd_mul_of_dvd_right (dvd_trans hpow h2e_dvd_L2) a
  obtain ⟨rhs_q, hrhs⟩ := hk2_dvd_rhs
  have hp_pos : 0 < p := hp.pos
  have hcancel : b_rem * (∑ j ∈ s, (L / n j) ^ 2) = p ^ 2 * rhs_q := by
    have hpk_pos : 0 < p ^ k := pow_pos hp_pos k
    apply Nat.eq_of_mul_eq_mul_left hpk_pos
    calc p ^ k * (b_rem * ∑ j ∈ s, (L / n j) ^ 2)
        = (p ^ k * b_rem) * ∑ j ∈ s, (L / n j) ^ 2 := by ring
      _ = b * ∑ j ∈ s, (L / n j) ^ 2 := by rw [hb_eq]
      _ = a * L ^ 2 := hclear
      _ = p ^ (k + 2) * rhs_q := hrhs
      _ = p ^ k * (p ^ 2 * rhs_q) := by rw [pow_add]; ring
  have hcop_p2 : Nat.Coprime b_rem (p ^ 2) :=
    ((hp.coprime_iff_not_dvd).mpr hb_notp).symm.pow_right 2
  have hp2_full : p ^ 2 ∣ ∑ j ∈ s, (L / n j) ^ 2 :=
    hcop_p2.symm.dvd_of_dvd_mul_left ⟨rhs_q, hcancel⟩
  -- Split `s` into `top` and `s \ top`; every term in `s \ top` is divisible by `p²`!
  let rest := s.filter (fun j => ¬ ((n j).factorization p = e))
  have hpart : top ∪ rest = s := by
    ext j; simp only [top, rest, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint top rest := by
    rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
  have hsum_split : (∑ j ∈ s, (L / n j) ^ 2) =
      (∑ j ∈ top, (L / n j) ^ 2) + (∑ j ∈ rest, (L / n j) ^ 2) := by
    rw [← hpart, Finset.sum_union hdisj]
  have hp2_rest : p ^ 2 ∣ ∑ j ∈ rest, (L / n j) ^ 2 := by
    apply Finset.dvd_sum
    intro j hjr
    obtain ⟨hjs, hvne⟩ := Finset.mem_filter.mp hjr
    have hvle : (n j).factorization p ≤ e :=
      (Nat.factorization_le_iff_dvd (hn j hjs) hL).mpr (hdiv j hjs) p
    have hqne : L / n j ≠ 0 := by
      intro h0
      have := Nat.div_mul_cancel (hdiv j hjs)
      rw [h0, zero_mul] at this
      exact hL this.symm
    have hqv : (L / n j).factorization p = e - (n j).factorization p := by
      rw [Nat.factorization_div (hdiv j hjs), Finsupp.tsub_apply]
    have hp_dvd_q : p ∣ (L / n j) := by
      rw [hp.dvd_iff_one_le_factorization hqne, hqv]
      omega
    exact pow_dvd_pow_of_dvd hp_dvd_q 2
  rw [hsum_split] at hp2_full
  have hp2_top : p ^ 2 ∣ ∑ j ∈ top, (L / n j) ^ 2 :=
    (Nat.dvd_add_iff_left hp2_rest).mpr hp2_full
  refine ⟨hp2_top, ?_⟩
  have hcast : ((∑ j ∈ top, (L / n j) ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ (p ^ 2)).mpr hp2_top
  push_cast at hcast
  exact hcast

/-- Finite exhaustion in `ZMod 9`: if three units `u₁, u₂, u₃` mod `9` (`¬ 3 ∣ u_r`) satisfy
`u₁² + u₂² + u₃² = 0` in `ZMod 9`, their squares `u_r²` can NEVER be all equal and can NEVER
be pairwise distinct! -/
lemma zmod9_unit_three_squares_rigid {x y z : ZMod 9}
    (hx : x ^ 2 = 1 ∨ x ^ 2 = 4 ∨ x ^ 2 = 7)
    (hy : y ^ 2 = 1 ∨ y ^ 2 = 4 ∨ y ^ 2 = 7)
    (hz : z ^ 2 = 1 ∨ z ^ 2 = 4 ∨ z ^ 2 = 7)
    (hsum : x ^ 2 + y ^ 2 + z ^ 2 = 0) :
    ¬ (x ^ 2 = y ^ 2 ∧ y ^ 2 = z ^ 2) ∧ ¬ (x ^ 2 ≠ y ^ 2 ∧ y ^ 2 ≠ z ^ 2 ∧ x ^ 2 ≠ z ^ 2) := by
  have hdec : ∀ a b c : ZMod 9,
      (a = 1 ∨ a = 4 ∨ a = 7) → (b = 1 ∨ b = 4 ∨ b = 7) → (c = 1 ∨ c = 4 ∨ c = 7) →
      a + b + c = 0 → ¬ (a = b ∧ b = c) ∧ ¬ (a ≠ b ∧ b ≠ c ∧ a ≠ c) := by decide
  exact hdec (x ^ 2) (y ^ 2) (z ^ 2) hx hy hz hsum

lemma unit_sq_mod9_mem {u : ℕ} (hu : ¬ 3 ∣ u) :
    ((u : ZMod 9) ^ 2 = 1) ∨ ((u : ZMod 9) ^ 2 = 4) ∨ ((u : ZMod 9) ^ 2 = 7) := by
  have hdec : ∀ r : Fin 9, r.val % 3 ≠ 0 →
      ((r.val : ZMod 9) ^ 2 = 1) ∨ ((r.val : ZMod 9) ^ 2 = 4) ∨ ((r.val : ZMod 9) ^ 2 = 7) := by
    decide
  have hmod3 : (u % 9) % 3 ≠ 0 := by
    intro h0
    apply hu
    omega
  have hinst := hdec ⟨u % 9, Nat.mod_lt u (by decide)⟩ hmod3
  have hcast : ((u % 9 : ℕ) : ZMod 9) = (u : ZMod 9) := ZMod.natCast_mod u 9
  simpa [hcast] using hinst

/-- **Theorem 2 (Mod-9 Three-Copy Rigidity for `p = 3`)**:
Whenever `(a : ℚ) / b = ∑ j ∈ s, 1 / (n j)²` satisfies `v₃(b) + 2 ≤ 2 * v₃(L)` (`L = s.lcm n`)
and the top 3-adic tier `{j ∈ s | v₃(n j) = v₃(L)}` consists of three distinct indices `{i₁, i₂, i₃}`,
their cleared mod-9 squares `((L / n i_r) : ZMod 9)² ∈ {1, 4, 7}` can NEVER be all equal and can
NEVER be pairwise distinct! -/
theorem mod_nine_three_copy_rigidity {ι : Type*} [DecidableEq ι] {s : Finset ι} {n : ι → ℕ}
    {a b : ℕ} {i₁ i₂ i₃ : ι}
    (hb : b ≠ 0) (hn : ∀ j ∈ s, n j ≠ 0)
    (heq : (a : ℚ) / b = ∑ j ∈ s, 1 / (n j : ℚ) ^ 2)
    (hlevel : b.factorization 3 + 2 ≤ 2 * (s.lcm n).factorization 3)
    (h12 : i₁ ≠ i₂) (h23 : i₂ ≠ i₃) (h13 : i₁ ≠ i₃)
    (htop_eq : s.filter (fun j => (n j).factorization 3 = (s.lcm n).factorization 3) = {i₁, i₂, i₃}) :
    let L := s.lcm n
    let s₁ := ((L / n i₁ : ℕ) : ZMod 9) ^ 2
    let s₂ := ((L / n i₂ : ℕ) : ZMod 9) ^ 2
    let s₃ := ((L / n i₃ : ℕ) : ZMod 9) ^ 2
    ¬ (s₁ = s₂ ∧ s₂ = s₃) ∧ ¬ (s₁ ≠ s₂ ∧ s₂ ≠ s₃ ∧ s₁ ≠ s₃) := by
  intro L s₁ s₂ s₃
  have htop := (top_tier_mod_prime_sq Nat.prime_three hb hn heq hlevel).2
  change (∑ j ∈ s.filter (fun j => (n j).factorization 3 = L.factorization 3),
    ((L / n j : ℕ) : ZMod 9) ^ 2) = 0 at htop
  rw [htop_eq] at htop
  have hni23 : i₁ ∉ ({i₂, i₃} : Finset ι) := by simp [h12, h13]
  have hni3 : i₂ ∉ ({i₃} : Finset ι) := by simp [h23]
  rw [Finset.sum_insert hni23, Finset.sum_insert hni3, Finset.sum_singleton, ← add_assoc] at htop
  have hL : L ≠ 0 := lcm_ne_zero_iff.mpr hn
  have hnot3 : ∀ idx, idx ∈ ({i₁, i₂, i₃} : Finset ι) → ¬ 3 ∣ (L / n idx) := by
    intro idx hmem
    rw [← htop_eq] at hmem
    obtain ⟨hjs, hve⟩ := Finset.mem_filter.mp hmem
    have hdiv : n idx ∣ L := dvd_lcm hjs
    have hqne : L / n idx ≠ 0 := by
      intro h0
      have := Nat.div_mul_cancel hdiv
      rw [h0, zero_mul] at this
      exact hL this.symm
    change (n idx).factorization 3 = L.factorization 3 at hve
    rw [Nat.prime_three.dvd_iff_one_le_factorization hqne,
        Nat.factorization_div hdiv, Finsupp.tsub_apply, hve]
    omega
  exact zmod9_unit_three_squares_rigid
    (unit_sq_mod9_mem (hnot3 i₁ (by simp)))
    (unit_sq_mod9_mem (hnot3 i₂ (by simp)))
    (unit_sq_mod9_mem (hnot3 i₃ (by simp)))
    htop

lemma binary_anisotropic_mod_p {p : ℕ} [Fact p.Prime] (_hp : p.Prime) (h3 : p % 4 = 3)
    {x y : ZMod p} (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  by_contra hnot
  by_cases hy0 : y = 0
  · subst hy0
    simp at h
    exact hnot ⟨h, rfl⟩
  · have hratio : (x / y) ^ 2 = -1 := by
      field_simp [hy0]
      linear_combination h
    have hsq : IsSquare (-1 : ZMod p) := ⟨x / y, by rw [← sq, hratio]⟩
    rw [ZMod.exists_sq_eq_neg_one_iff] at hsq
    omega

/-- **Theorem 3 (`p²`-Lifted Solitary Pair Completion Obstruction)**:
Suppose a prefix `s` and final pair `{i, j}` (`Disjoint s {i, j}`, `i ≠ j`) form a square expansion
of `a / b` with `L = (s ∪ {i, j}).lcm n`, `e = L.factorization p`, `p` prime with `p % 4 = 3`,
`v_p(b) + 2 ≤ 2 * e`, and `k₀ ∈ s` is the UNIQUE element of `s` achieving `v_p(n k₀) = e`.
Then BOTH `n i` and `n j` MUST achieve valuation `e`, AND their cleared quotients satisfy the
**modulo `p²`** congruence `p ^ 2 ∣ (L / n k₀)² + (L / n i)² + (L / n j)²`! -/
theorem solitary_pair_completion_mod_prime_sq {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {n : ι → ℕ} {i j k₀ : ι} {a b p : ℕ}
    (hij : i ≠ j) (hdisj : Disjoint s {i, j})
    (hp : p.Prime) (h3 : p % 4 = 3) (hb : b ≠ 0)
    (hn : ∀ h ∈ s ∪ {i, j}, n h ≠ 0)
    (heq : (a : ℚ) / b = ∑ h ∈ s ∪ {i, j}, 1 / (n h : ℚ) ^ 2)
    (hlevel : b.factorization p + 2 ≤ 2 * ((s ∪ {i, j}).lcm n).factorization p)
    (hsol : s.filter (fun h => (n h).factorization p = ((s ∪ {i, j}).lcm n).factorization p) = {k₀}) :
    let L := (s ∪ {i, j}).lcm n
    let e := L.factorization p
    (n i).factorization p = e ∧ (n j).factorization p = e ∧
      p ^ 2 ∣ ((L / n k₀) ^ 2 + (L / n i) ^ 2 + (L / n j) ^ 2) := by
  intro L e
  let : Fact p.Prime := ⟨hp⟩
  have htop_p2 := (top_tier_mod_prime_sq hp hb hn heq hlevel).1
  change p ^ 2 ∣ ∑ h ∈ (s ∪ {i, j}).filter (fun h => (n h).factorization p = e), (L / n h) ^ 2 at htop_p2
  have hfilt_union : (s ∪ {i, j}).filter (fun h => (n h).factorization p = e) =
      s.filter (fun h => (n h).factorization p = e) ∪
        ({i, j} : Finset ι).filter (fun h => (n h).factorization p = e) :=
    Finset.filter_union _ _ _
  rw [hfilt_union, hsol] at htop_p2
  have hdisj_f : Disjoint ({k₀} : Finset ι) (({i, j} : Finset ι).filter (fun h => (n h).factorization p = e)) := by
    have hk0_s : k₀ ∈ s := by
      have : k₀ ∈ ({k₀} : Finset ι) := by simp
      rw [← hsol] at this
      exact (Finset.mem_filter.mp this).1
    rw [Finset.disjoint_singleton_left]
    intro hmem
    have hij_mem := (Finset.mem_filter.mp hmem).1
    exact Finset.disjoint_left.mp hdisj hk0_s hij_mem
  have hL : L ≠ 0 := lcm_ne_zero_iff.mpr hn
  have hk0_notp : ¬ p ∣ (L / n k₀) := by
    have hk0_mem : k₀ ∈ s.filter (fun h => (n h).factorization p = e) := by rw [hsol]; simp
    obtain ⟨hk0_s, hk0_e⟩ := Finset.mem_filter.mp hk0_mem
    have hdiv : n k₀ ∣ L := dvd_lcm (Finset.mem_union_left _ hk0_s)
    have hqne : L / n k₀ ≠ 0 := by
      intro h0; have := Nat.div_mul_cancel hdiv; rw [h0, zero_mul] at this; exact hL this.symm
    rw [hp.dvd_iff_one_le_factorization hqne, Nat.factorization_div hdiv, Finsupp.tsub_apply, hk0_e]
    omega
  -- Notice `p ∣ p^2 ∣ sum`, so mod `p`, `{i, j}.filter ...` CANNOT have 0 or 1 elements!
  have hp_dvd_sum : p ∣ ∑ h ∈ ({k₀} : Finset ι) ∪ ({i, j} : Finset ι).filter (fun h => (n h).factorization p = e),
      (L / n h) ^ 2 := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) htop_p2
  rw [Finset.sum_union hdisj_f, Finset.sum_singleton] at hp_dvd_sum htop_p2
  have hi_eq : (n i).factorization p = e := by
    by_contra hni
    by_cases hnj : (n j).factorization p = e
    · have hf : ({i, j} : Finset ι).filter (fun h => (n h).factorization p = e) = {j} := by
        ext h; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, he'⟩
          · exact (hni he').elim
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hnj⟩
      rw [hf, Finset.sum_singleton] at hp_dvd_sum
      have hmodp : ((L / n k₀ : ℕ) : ZMod p) ^ 2 + ((L / n j : ℕ) : ZMod p) ^ 2 = 0 := by
        have hc := (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_sum
        push_cast at hc; exact hc
      have hzero := (binary_anisotropic_mod_p hp h3 hmodp).1
      exact hk0_notp ((ZMod.natCast_eq_zero_iff _ p).mp hzero)
    · have hf : ({i, j} : Finset ι).filter (fun h => (n h).factorization p = e) = ∅ := by
        ext h; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl)
        · exact hni
        · exact hnj
      rw [hf, Finset.sum_empty, add_zero] at hp_dvd_sum
      exact hk0_notp (hp.dvd_of_dvd_pow hp_dvd_sum)
  have hj_eq : (n j).factorization p = e := by
    by_contra hnj
    have hf : ({i, j} : Finset ι).filter (fun h => (n h).factorization p = e) = {i} := by
      ext h; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, he'⟩
        · rfl
        · exact (hnj he').elim
      · rintro rfl; exact ⟨Or.inl rfl, hi_eq⟩
    rw [hf, Finset.sum_singleton] at hp_dvd_sum
    have hmodp : ((L / n k₀ : ℕ) : ZMod p) ^ 2 + ((L / n i : ℕ) : ZMod p) ^ 2 = 0 := by
      have hc := (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_sum
      push_cast at hc; exact hc
    have hzero := (binary_anisotropic_mod_p hp h3 hmodp).1
    exact hk0_notp ((ZMod.natCast_eq_zero_iff _ p).mp hzero)
  have hf_both : ({i, j} : Finset ι).filter (fun h => (n h).factorization p = e) = {i, j} := by
    ext h; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro (rfl | rfl)
    · exact hi_eq
    · exact hj_eq
  rw [hf_both, Finset.sum_pair hij, ← add_assoc] at htop_p2
  exact ⟨hi_eq, hj_eq, htop_p2⟩

#check @top_tier_mod_prime_sq
#check @mod_nine_three_copy_rigidity
#check @solitary_pair_completion_mod_prime_sq
#print axioms top_tier_mod_prime_sq
#print axioms mod_nine_three_copy_rigidity
#print axioms solitary_pair_completion_mod_prime_sq

end GeminiPrimeSquareTopTier
