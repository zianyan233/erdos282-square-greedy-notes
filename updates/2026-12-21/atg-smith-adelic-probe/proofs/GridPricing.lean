import GreedyTrace
import PlacedPricing

/-!
# Counting an entire family from the first cut, with arbitrary continuations

The root alphabet and the set of prefixes may be chosen after seeing the
family. The two bounds per prefix use the grid and the crossing root.
-/

open Finset Real Erdos282
noncomputable section
namespace SquareProbe

variable {q Y a b : ℕ} {I A P : Finset ℕ} {X : ℕ → ℕ}

def load (P : Finset ℕ) : ℚ := ∏ n ∈ P, (n : ℚ)

/-- A closed interval contains at most its length plus one integers. -/
theorem grid_interval {l u : ℚ} (hne : I.Nonempty)
    (h : ∀ a ∈ I, l ≤ a ∧ (a : ℚ) ≤ u) : (I.card : ℚ) ≤ u - l + 1 := by
  have hsub : I ⊆ Finset.Icc (I.min' hne) (I.max' hne) :=
    fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi, le_max' _ _ hi⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have ht := (h _ (min'_mem I hne)).1
  have hb := (h _ (max'_mem I hne)).2
  have hm : I.min' hne ≤ I.max' hne := le_max' _ _ (min'_mem _ _)
  have hk : (I.card : ℚ) + I.min' hne ≤ (I.max' hne : ℚ) + 1 := by
    exact_mod_cast (show I.card + I.min' hne ≤ I.max' hne + 1 by omega)
  linarith

theorem grid_price (hq : 0 < q) (hP : 0 < load P) (hsm : ∀ a ∈ I, (a : ℚ) / q ≤ 1 / 12)
    (hc : ∀ a ∈ I, Cut ((a : ℚ) / q) q P (X a)) :
    (I.card : ℚ) ≤ q / 12 * (4 ^ P.card / load P) := by
  have hq' : (0 : ℚ) < q := by positivity
  rcases I.eq_empty_or_nonempty with h | h
  · rw [h, card_empty, Nat.cast_zero]
    positivity
  let z : ℚ := q / 12 * (4 ^ P.card / load P)
  have H := grid_interval (l := q * value P + 1) (u := q * value P + z) h
  have h' : (I.card : ℚ) ≤ q * value P + z - (q * value P + 1) + 1 := by
    apply H
    intro a ha
    have ht := (hc a ha).lb
    have hu : ((a : ℚ) / q - value P) * load P ≤ 4 ^ P.card * (1 / 12 : ℚ) :=
      (hc a ha).ub.trans (mul_le_mul_of_nonneg_left (hsm a ha) (by positivity))
    constructor
    · field_simp at ht
      linarith
    · unfold z
      field_simp at hu ⊢
      linarith
  change (I.card : ℚ) ≤ z
  linarith

theorem crossing_injective (hq : 0 < q)
    (ha : Cut ((a : ℚ) / q) q P (X a)) (hb : Cut ((b : ℚ) / q) q P (X b))
    (he : X a = X b) : a = b := by
  have hq' : (0 : ℚ) < q := by positivity
  have hl := ha.lo
  have hu := ha.hi
  rw [he] at hl hu
  have h₁ : (a : ℚ) / q < ((b : ℚ) + 1) / q := by
    rw [add_div]
    linarith [hb.lo]
  have h₂ : (b : ℚ) / q < ((a : ℚ) + 1) / q := by
    rw [add_div]
    linarith [hb.hi]
  rw [div_lt_div_iff_of_pos_right hq'] at h₁ h₂
  exact le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast h₁))
    (Nat.le_of_lt_succ (by exact_mod_cast h₂))

theorem crossing_price (hq : 0 < q) (hY : 0 < Y)
    (hc : ∀ a ∈ I, Cut ((a : ℚ) / q) q P (X a))
    (hX : ∀ a ∈ I, X a ∈ A) :
    (I.card : ℚ) ≤ (A.filter (· ≤ Y)).card + (q : ℚ) / Y ^ 2 + 1 := by
  let J := I.filter fun i => X i ≤ Y
  let K := I.filter fun i => ¬ X i ≤ Y
  have hn : J.card ≤ (A.filter (· ≤ Y)).card := by
    apply card_le_card_of_injOn X
    · intro i hi
      obtain ⟨h, h'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hX _ h, h'⟩
    · intro i hi j hj he
      exact crossing_injective hq (hc i (mem_filter.mp hi).1) (hc j (mem_filter.mp hj).1) he
  have hk : (K.card : ℚ) ≤ (q : ℚ) / Y ^ 2 + 1 := by
    rcases K.eq_empty_or_nonempty with h | h
    · rw [h, card_empty, Nat.cast_zero]
      positivity
    have hq' : (0 : ℚ) < q := by positivity
    let l := q * value P + 1
    have H : (K.card : ℚ) ≤ (l + q / (Y : ℚ) ^ 2) - l + 1 := by
      apply grid_interval h
      intro i hi
      obtain ⟨hi', hin⟩ := mem_filter.mp hi
      have h₁ := (hc i hi').lb
      have h₂ := (hc i hi').hi
      have ht : (Y : ℚ) ≤ X i := by exact_mod_cast (lt_of_not_ge hin).le
      have hh := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (Y : ℚ)^2)
        (pow_le_pow_left₀ (by positivity) ht 2)
      have he : (i : ℚ) / q ≤ value P + 1 / (Y : ℚ)^2 + 1 / q := by linarith
      unfold l
      constructor
      · field_simp at h₁
        linarith
      · field_simp at he ⊢
        linarith
    linarith
  have he : J.card + K.card = I.card := card_filter_add_card_filter_not _
  have h₀ : (J.card : ℚ) ≤ (A.filter (· ≤ Y)).card := by exact_mod_cast hn
  rw [← he, Nat.cast_add]
  linarith

/-- The finite price is a sum of minima, before choosing a scale. -/
theorem count (hq : 0 < q) (hY : 0 < Y) (S : ℕ → Finset ℕ)
    (hP : ∀ i ∈ I, 0 < load (S i)) (hsm : ∀ i ∈ I, (i : ℚ) / q ≤ 1 / 12)
    (hc : ∀ i ∈ I, Cut ((i : ℚ) / q) q (S i) (X i))
    (hX : ∀ i ∈ I, X i ∈ A) :
    (I.card : ℚ) ≤ ∑ P ∈ I.image S, min ((q : ℚ) / 12 * (4 ^ P.card / load P))
      ((A.filter (· ≤ Y)).card + (q : ℚ) / Y ^ 2 + 1) := by
  have he := card_eq_sum_card_fiberwise (s := I) (t := I.image S) (f := S)
    (fun i hi => mem_image_of_mem S hi)
  rw [he, Nat.cast_sum]
  refine sum_le_sum fun P h => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp h
  have h' (a) (ha : a ∈ I.filter (fun a => S a = S i)) :
      Cut ((a : ℚ) / q) q (S i) (X a) := by
    obtain ⟨ha₀, heq⟩ := mem_filter.mp ha
    rw [← heq]
    exact hc _ ha₀
  exact le_min (grid_price hq (hP i hi) (fun j hj => hsm j (mem_filter.mp hj).1) h')
    (crossing_price hq hY h' (fun j hj => hX j (mem_filter.mp hj).1))

theorem interpolate {σ x y : ℝ} (hs : 0 ≤ σ) (hs' : σ ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    min x y ≤ x ^ σ * y ^ (1 - σ) := by
  have h : 0 < min x y := lt_min hx hy
  calc
    _ = (min x y) ^ σ * (min x y) ^ (1 - σ) := by
      rw [← Real.rpow_add h, add_sub_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow h.le (min_le_left _ _) hs)
      (Real.rpow_le_rpow h.le (min_le_right _ _) (sub_nonneg.mpr hs'))
      (by positivity) (by positivity)

/-- A product over the root alphabet bounds the total prefix weight.
The auxiliary z penalizes long subsets. -/
theorem prefix_price {F : Finset (Finset ℕ)} {K : ℕ} {z σ : ℝ} (hz : 1 ≤ z)
    (hF : ∀ P ∈ F, P ⊆ A ∧ P.card ≤ K) :
    ∑ P ∈ F, ((4 : ℝ) ^ P.card / (load P : ℝ)) ^ σ ≤
      z ^ K * ∏ n ∈ A, (1 + (4 / (n : ℝ)) ^ σ / z) := by
  have hz' : 0 < z := zero_lt_one.trans_le hz
  let w (n : ℕ) := (4 / (n : ℝ)) ^ σ / z
  have hw (n : ℕ) : 0 ≤ w n := by unfold w; positivity
  have hsub : F ⊆ A.powerset := fun p hp => mem_powerset.mpr (hF p hp).1
  rw [prod_one_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (f := fun P => ∏ n ∈ P, w n) hsub (fun _ _ _ => prod_nonneg fun n _ => hw n))
    (pow_nonneg hz'.le K))
  rw [Finset.mul_sum]
  refine sum_le_sum fun P hp => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hz (hF P hp).2) (prod_nonneg fun n _ => hw n))
  unfold w
  rw [prod_div_distrib, prod_const, mul_div_cancel₀ _ (pow_ne_zero _ hz'.ne'),
    Real.finsetProd_rpow _ _ (fun i _ => by positivity), prod_div_distrib, prod_const]
  simp [load]

/-- The bound uses only the observed first-cut alphabet. K counts earlier roots.
There is no parameter for the length or size of the continuation. -/
def price (q Y K : ℕ) (A : Finset ℕ) (σ z : ℝ) : ℝ :=
  ((q : ℝ) / 12) ^ σ *
    ((A.filter (· ≤ Y)).card + (q : ℝ) / Y ^ 2 + 1) ^ (1 - σ) *
    (z ^ K * ∏ n ∈ A, (1 + (4 / (n : ℝ)) ^ σ / z))

theorem finite_count (hq : 0 < q) (hY : 0 < Y) (S : ℕ → Finset ℕ)
    (hP : ∀ i ∈ I, 0 < load (S i)) (hsm : ∀ i ∈ I, (i : ℚ) / q ≤ 1 / 12)
    (hc : ∀ i ∈ I, Cut ((i : ℚ) / q) q (S i) (X i))
    (hX : ∀ i ∈ I, X i ∈ A)
    {K : ℕ} (hS : ∀ i ∈ I, S i ⊆ A ∧ (S i).card ≤ K)
    {z σ : ℝ} (hz : 1 ≤ z) (hs : 0 ≤ σ) (ht : σ ≤ 1) :
    (I.card : ℝ) ≤ price q Y K A σ z := by
  have h := Rat.cast_le (K := ℝ) |>.mpr (count hq hY S hP hsm hc hX)
  simp only [Rat.cast_sum, Rat.cast_natCast, Rat.cast_min, Rat.cast_mul, Rat.cast_add,
    Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] at h
  have hF (P : Finset ℕ) (h : P ∈ I.image S) : P ⊆ A ∧ P.card ≤ K := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact hS _ hi
  unfold price
  refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (prefix_price (σ := σ) hz hF) (by positivity)))
  rw [Finset.mul_sum]
  refine sum_le_sum fun P hp => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  have hl : (0 : ℝ) < load (S i) := by exact_mod_cast hP i hi
  apply le_trans (interpolate hs ht (by positivity) (by positivity))
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact le_of_eq (by ring)

/-- Direct consequence for the set of distinct numerators with upstream hits.
The existential data can be fixed once for all choices of price parameters. -/
theorem upstream_count (hq : 0 < q) (hp : ∀ i ∈ I, 0 < i)
    (hsm : ∀ i ∈ I, (i : ℚ) / q ≤ 1 / 12)
    (hit : ∀ i ∈ I, ∃ t, greedyUnitFractionRem {d | IsSquare d} ((i : ℚ) / q) t = 0) :
    ∃ (w S : ℕ → Finset ℕ) (X : ℕ → ℕ),
      (∀ i ∈ I, Trace ((i : ℚ) / q) (w i) ∧ S i ⊆ w i ∧ X i ∈ w i ∧ X i ∉ S i ∧
        Cut ((i : ℚ) / q) q (S i) (X i)) ∧
      ∀ (A : Finset ℕ) (K Y : ℕ) (z σ : ℝ), 0 < Y → 1 ≤ z → 0 ≤ σ → σ ≤ 1 →
        (∀ i ∈ I, X i ∈ A ∧ S i ⊆ A ∧ (S i).card ≤ K) →
        (I.card : ℝ) ≤ price q Y K A σ z := by
  have hex (i : ℕ) (hi : i ∈ I) :
      ∃ (w S : Finset ℕ) (X : ℕ), Trace ((i : ℚ) / q) w ∧ S ⊆ w ∧ X ∈ w ∧ X ∉ S ∧
        Cut ((i : ℚ) / q) q S X := by
    obtain ⟨t, ht⟩ := hit i hi
    obtain ⟨w, hw⟩ := extract (by positivity) (hsm i hi) ht
    obtain ⟨S, X, h⟩ := hw.cut hq
      (div_le_div_of_nonneg_right (by exact_mod_cast hp i hi) (by positivity))
    exact ⟨w, S, X, hw, h⟩
  choose! w S X h using hex
  refine ⟨w, S, X, h, fun A K Y z σ hY hz hs ht hA =>
    finite_count hq hY S ?_ hsm (fun i hi => (h i hi).2.2.2.2)
      (fun i hi => (hA i hi).1) (fun i hi => (hA i hi).2) hz hs ht⟩
  intro i hi
  apply prod_pos
  intro n hn
  have hn' := (h i hi).1.roots n ((h i hi).2.1 hn)
  exact_mod_cast (show 0 < n by omega)

/-- The optimal cutoff exponent in the polylogarithmic support application. -/
theorem exponent {α : ℝ} (ha : 1 ≤ α) :
    let σ := 1 - 1 / α
    σ + (1 - σ) * (σ / (2 + σ)) = 1 - 2 / (3 * α - 1) ∧
      1 - 2 / (3 * α - 1) < 1 := by
  have h : 0 < 3 * α - 1 := by linarith
  have h' : 0 < α := by linarith
  dsimp only
  constructor
  · rw [show 2 + (1 - 1 / α) = (3 * α - 1) / α by field_simp; ring]
    generalize he : 3 * α - 1 = u at h ⊢
    field_simp
    nlinarith
  · exact sub_lt_self _ (by positivity)

end SquareProbe
