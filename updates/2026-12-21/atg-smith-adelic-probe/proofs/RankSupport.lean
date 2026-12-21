import SupportCount

/-!
# Linking the shared prime support to the multi-orbit matrix

The gain anchors detect even primes used by just one word. At primes outside
the input denominator, every maximal prime power is paid for in full twice.
-/

open Finset Adelic
noncomputable section
namespace SquareProbe

variable {q r k Y : ℕ} {σ : ℝ} {b : Block q}

/-- The support of a whole-word row gain outside q is exactly that of the roots. -/
theorem whole_depth (hw : b.roots = b.word) {p : ℕ} (hp : ¬ p ∣ q) :
    b.G.factorization p = 2 * b.L.factorization p := by
  rw [b.outside_depth hp, Block.E, hw]
  simp [scale]

theorem gain_prime (hw : b.roots = b.word) {n p : ℕ} (hn : n ∈ b.word)
    (hp : p ∈ n.primeFactors) (hq : ¬ p ∣ q) : p ∣ b.G := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  rw [hpr.dvd_iff_one_le_factorization b.G_pos.ne', whole_depth hw hq]
  have hL : n ∣ b.L := dvd_lcm (f := id) (show n ∈ b.roots by rw [hw]; exact hn)
  have h₁ := (hpr.dvd_iff_one_le_factorization b.L_pos.ne').mp
    ((Nat.mem_primeFactors.mp hp).2.1.trans hL)
  omega

variable (f : Fin r → Block q)

/-- This set can be computed by the gain formula without any Smith operations. -/
def supportPrimes : Finset ℕ := q.primeFactors ∪ univ.biUnion (fun i => (f i).G.primeFactors)

theorem support_prime (p : ℕ) (hp : p ∈ supportPrimes f) : p.Prime := by
  rcases mem_union.mp hp with h | h
  · exact Nat.prime_of_mem_primeFactors h
  obtain ⟨_, _, h⟩ := mem_biUnion.mp h
  exact Nat.prime_of_mem_primeFactors h

theorem support_rank {p : ℕ} (hp : p ∈ supportPrimes f) (hq : ¬ p ∣ q) :
    ((probe f).map (Int.castRingHom (ZMod p))).rank < r ∧ p ∣ bill f := by
  have hpr := support_prime f p hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp ((mem_union.mp hp).resolve_left
    (fun h => hq (Nat.mem_primeFactors.mp h).2.1))
  have hd := (Nat.mem_primeFactors.mp hi).2.1
  constructor
  · apply lt_of_le_of_lt (rank_drop f hpr)
    have hsub : (univ.filter fun j => ¬ p ∣ (f j).G) ⊂ univ := by
      refine ⟨filter_subset _ _, fun h => ?_⟩
      exact (mem_filter.mp (h (mem_univ i))).2 hd
    simpa using card_lt_card hsub
  · exact dvd_mul_of_dvd_left (hd.trans (dvd_prod_of_mem (fun j => (f j).G) (mem_univ i))) _

theorem all_roots_supported (hw : ∀ i, (f i).roots = (f i).word) (i : Fin r)
    (n : ℕ) (hn : n ∈ (f i).word) : n.primeFactors ⊆ supportPrimes f := by
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  by_cases hq : p ∣ q
  · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpr, hq, (f i).qpos.ne'⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, Nat.mem_primeFactors.mpr
    ⟨hpr, gain_prime (hw i) hn hp hq, (f i).G_pos.ne'⟩⟩)

/-- A family at one q, with distinct positive numerators. No slope, support-size,
terminal-height, or prime-multiplicity hypothesis. The estimate is effective
when the Euler product of the row support is small. -/
theorem orbit_count (hq : 0 < q) (hk : q < 2 ^ (2 ^ k)) (hY : 0 < Y)
    (hs : 0 < σ) (ht : σ ≤ 1) (hw : ∀ i, (f i).roots = (f i).word)
    (ha : Function.Injective fun i => (f i).a) (hp : ∀ i, 0 < (f i).a)
    (hsm : ∀ i, ((f i).a : ℚ) / q ≤ 1 / 12) :
    (r : ℝ) ≤ supportPrice q Y (2 * k + 4) (supportPrimes f) σ := by
  let I := univ.image fun i => (f i).a
  have he : I.card = r := (card_image_of_injective _ ha).trans
    (card_univ.trans (Fintype.card_fin _))
  have hb : (I.card : ℝ) ≤ supportPrice q Y (2 * k + 4) (supportPrimes f) σ := by
    apply support_count hq hk hY (support_prime f) hs ht
    · intro a h
      obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact hsm i
    intro a h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    obtain ⟨P, X, hP, hX, _, c⟩ := (f i).trace.cut hq
      (div_le_div_of_nonneg_right (by exact_mod_cast hp i) (by positivity))
    exact ⟨_, P, X, (f i).trace, hP, hX, c, fun n hn =>
      all_roots_supported f hw i n (insert_subset hX hP hn)⟩
  rwa [he] at hb

/-- Exact threshold for consuming a bound on the *sum* of outside log costs
with the coefficient in SHARING.md. An average bound forces a positive
fraction into a smaller fixed budget. -/
theorem budget_fraction (W : Fin r → ℝ) (Q c d : ℝ) (hc : 0 < c)
    (hQ : 0 < Q) (hd : d < c) (hw : ∀ i, 0 ≤ W i)
    (h : ∑ i, W i ≤ r * (d * Q)) :
    0 < 1 - d / c ∧ (1 - d / c) * r ≤ ((univ.filter fun i => W i ≤ c * Q).card : ℝ) := by
  let L := univ.filter fun i => W i ≤ c * Q
  let H := univ.filter fun i => ¬ W i ≤ c * Q
  have he : (L.card : ℝ) + H.card = r := by
    exact_mod_cast (show L.card + H.card = r from
      (card_filter_add_card_filter_not _).trans (card_univ.trans (Fintype.card_fin _)))
  have hh : (H.card : ℝ) * (c * Q) ≤ r * (d * Q) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun i hi => (not_le.mp (mem_filter.mp hi).2).le).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ H) fun i _ _ => hw i).trans h)
  have h' : (H.card : ℝ) * c ≤ r * d := by
    apply le_of_mul_le_mul_right _ hQ
    simpa only [mul_assoc] using hh
  refine ⟨sub_pos.mpr ((div_lt_one hc).mpr hd), ?_⟩
  change (1 - d / c) * r ≤ (L.card : ℝ)
  field_simp
  nlinarith [congrArg (fun z => c * z) he]

end SquareProbe
