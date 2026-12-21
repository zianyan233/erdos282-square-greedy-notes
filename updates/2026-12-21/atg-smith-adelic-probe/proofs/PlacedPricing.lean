import SimAdelicMatrix

/-!
# Placed direct sums with integral blocks

We use the angular definition of W and the finite nonzero block rule from
Definition 1.2 of *Simultaneous adelic comparison*. The comparison here
constructs values for direct sums of matrix blocks. The argument is independent
of the existence of functionals on general tensors.
-/

open Finset Real
noncomputable section
namespace Placed

/-- A placement with at least one point. -/
structure Sites where
  pts : Finset (ℝ × ℝ)
  ne : pts.Nonempty

def projection (θ : ℝ) (p : ℝ × ℝ) := p.1 * cos θ + p.2 * sin θ

def support (S : Sites) (θ : ℝ) : ℝ := S.pts.sup' S.ne (projection θ)

/-- Normalized width, half the perimeter in the convention of Definition 1.2. -/
def width (S : Sites) := (∫ θ in (0 : ℝ)..2 * π, support S θ) / 2

theorem support_continuous (S : Sites) : Continuous (support S) := by
  apply Continuous.finset_sup'_apply (f := fun p θ => projection θ p) S.ne
  intro p _
  unfold projection
  fun_prop

theorem hull_le_support (S : Sites) (θ : ℝ) {x : ℝ × ℝ}
    (h : x ∈ convexHull ℝ (S.pts : Set (ℝ × ℝ))) : projection θ x ≤ support S θ := by
  have hlin : IsLinearMap ℝ (projection θ) := by
    constructor
    · intro u v
      simp [projection]
      ring
    · intro a v
      simp [projection]
      ring
  exact convexHull_min (t := {p | projection θ p ≤ support S θ})
    (fun _ hp => le_sup' (projection θ) (mem_coe.mp hp))
    (convex_halfSpace_le hlin _) h

theorem width_mono {S T : Sites}
    (h : convexHull ℝ (S.pts : Set (ℝ × ℝ)) ⊆ convexHull ℝ (T.pts : Set (ℝ × ℝ))) :
    width S ≤ width T := by
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  refine intervalIntegral.integral_mono_on (by positivity)
    ((support_continuous S).intervalIntegrable _ _)
    ((support_continuous T).intervalIntegrable _ _) ?_
  intro θ _
  exact (sup'_le_iff _ _).mpr fun p hp =>
    hull_le_support T θ (h (subset_convexHull ℝ _ (mem_coe.mpr hp)))

theorem width_hull {S T : Sites}
    (h : convexHull ℝ (S.pts : Set (ℝ × ℝ)) = convexHull ℝ (T.pts : Set (ℝ × ℝ))) :
    width S = width T := le_antisymm (width_mono h.le) (width_mono h.ge)

theorem width_single (p : ℝ × ℝ) : width ⟨{p}, singleton_nonempty p⟩ = 0 := by
  simp only [width, support, Finset.sup'_singleton, projection]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos, integral_sin]
  · simp
  · exact (by fun_prop : Continuous fun θ => p.1 * cos θ).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun θ => p.2 * sin θ).intervalIntegrable _ _

theorem width_nonneg (S : Sites) : 0 ≤ width S := by
  obtain ⟨p, hp⟩ := S.ne
  rw [← width_single p]
  apply width_mono
  apply convexHull_mono
  simpa using hp

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The zero-width branch is the largest block value. -/
def soft (w : ℝ) (a : ι → ℝ) :=
  if 0 < w then w * log (∑ i, exp (a i / w)) else univ.sup' univ_nonempty a

def law (u : ι → ℝ) : Prop := (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1

def entropy (u : ι → ℝ) := - ∑ i, u i * log (u i)

def score (w : ℝ) (a u : ι → ℝ) := (∑ i, u i * a i) + w * entropy u

theorem log_ratio {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  rcases hx.eq_or_lt with he | h
  · simp [← he, hy.le]
  rw [← log_div hy.ne' h.ne']
  have ht := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy h)) h.le
  rwa [mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at ht

variable {a b u : ι → ℝ} {w v : ℝ}

/-- Gibbs' variational upper bound, including zero probabilities and width zero. -/
theorem score_le (hw : 0 ≤ w) (hu : law u) (a : ι → ℝ) :
    score w a u ≤ soft w a := by
  unfold soft
  split
  next hp =>
    let Z := ∑ i, exp (a i / w)
    have hZ : 0 < Z := sum_pos (fun _ _ => exp_pos _) univ_nonempty
    have h (i : ι) :
        u i * a i - u i * (w * log Z) - w * (u i * log (u i)) ≤
          w * (exp (a i / w) / Z - u i) := by
      have hr := log_ratio (hu.1 i) (div_pos (exp_pos (a i / w)) hZ)
      rw [log_div (exp_pos _).ne' hZ.ne', log_exp] at hr
      apply le_trans _ (mul_le_mul_of_nonneg_left hr hw)
      apply le_of_eq
      field_simp
    have hsum := sum_le_sum (s := univ) (fun i _ => h i)
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_sub_distrib, ← sum_div, hu.2,
      show (∑ i, exp (a i / w)) = Z from rfl, div_self hZ.ne'] at hsum
    change score w a u ≤ w * log Z
    unfold score entropy
    linarith
  next hp =>
    have h0 := le_antisymm (not_lt.mp hp) hw
    rw [score, h0, zero_mul, add_zero]
    calc
      _ ≤ ∑ i, u i * univ.sup' univ_nonempty a :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_sup' a (mem_univ i)) (hu.1 i)
      _ = _ := by rw [← sum_mul, hu.2, one_mul]

/-- One choice of weights supports all local comparisons simultaneously. -/
theorem optimizer (hw : 0 ≤ w) (a : ι → ℝ) :
    ∃ u, law u ∧ score w a u = soft w a := by
  classical
  unfold soft
  split
  next hp =>
    let Z := ∑ i, exp (a i / w)
    have hZ : 0 < Z := sum_pos (fun _ _ => exp_pos _) univ_nonempty
    let u (i : ι) := exp (a i / w) / Z
    have hu : law u :=
      ⟨fun i => (div_pos (exp_pos _) hZ).le, by
        unfold u
        rw [← sum_div]
        exact div_self hZ.ne'⟩
    refine ⟨u, hu, ?_⟩
    have h (i : ι) : u i * a i - w * (u i * log (u i)) = u i * (w * log Z) := by
      have e : log (u i) = a i / w - log Z := by
        unfold u
        rw [log_div (exp_pos _).ne' hZ.ne', log_exp]
      rw [e]
      field_simp
      ring
    have hs := sum_congr (s₁ := univ) rfl (fun i _ => h i)
    rw [sum_sub_distrib, ← Finset.mul_sum, ← sum_mul, hu.2, one_mul] at hs
    unfold score entropy
    rw [mul_neg, ← sub_eq_add_neg]
    exact hs
  next hp =>
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' (univ_nonempty : (univ : Finset ι).Nonempty) a
    refine ⟨fun j => if j = i then 1 else 0, ⟨by intro j; dsimp; split <;> norm_num, by simp⟩, ?_⟩
    simp [score, le_antisymm (not_lt.mp hp) hw, hi]

theorem soft_constant (hw : 0 ≤ w) (c : ℝ) :
    soft w (fun _ : ι => c) = c + w * log (Fintype.card ι) := by
  unfold soft
  split
  next hp =>
    rw [sum_const, card_univ, nsmul_eq_mul, log_mul (by positivity) (exp_pos _).ne',
      log_exp]
    field_simp
    ring
  next hp =>
    simp [le_antisymm (not_lt.mp hp) hw]

theorem entropy_bounds (hu : law u) :
    0 ≤ entropy u ∧ entropy u ≤ log (Fintype.card ι) := by
  constructor
  · refine neg_nonneg.mpr (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos
      (hu.1 i) (Real.log_nonpos (hu.1 i) ?_))
    rw [← hu.2]
    exact single_le_sum (fun j _ => hu.1 j) (mem_univ i)
  · have h := score_le (by norm_num : (0 : ℝ) ≤ 1) hu (fun _ => 0)
    rw [soft_constant zero_le_one] at h
    simpa [score] using h

/-- Soft maximum price of copying the same label to a larger hull. -/
theorem tap (S T : Sites)
    (h : convexHull ℝ (S.pts : Set (ℝ × ℝ)) ⊆ convexHull ℝ (T.pts : Set (ℝ × ℝ)))
    (a : ι → ℝ) :
    0 ≤ soft (width T) a - soft (width S) a ∧
    soft (width T) a - soft (width S) a ≤ (width T - width S) * log (Fintype.card ι) := by
  obtain ⟨x, hx, ex⟩ := optimizer (width_nonneg S) a
  obtain ⟨y, hy, ey⟩ := optimizer (width_nonneg T) a
  have h₁ := score_le (width_nonneg T) hx a
  have h₂ := score_le (width_nonneg S) hy a
  have hm := sub_nonneg.mpr (width_mono h)
  have h₃ := mul_nonneg hm (entropy_bounds hx).1
  have h₄ := mul_le_mul_of_nonneg_left (entropy_bounds hy).2 hm
  unfold score at ex ey h₁ h₂
  constructor <;> linarith


theorem soft_mono (hw : 0 ≤ w) (h : ∀ i, a i ≤ b i) : soft w a ≤ soft w b := by
  obtain ⟨x, hx, he⟩ := optimizer hw a
  rw [← he]
  exact le_trans (add_le_add_left (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (hx.1 i)) _) (score_le hw hx b)

/-- The ordinary sum price. -/
theorem soft_upper (hw : 0 ≤ w) (a : ι → ℝ) :
    soft w a ≤ univ.sup' univ_nonempty a + w * log (Fintype.card ι) := by
  rw [← soft_constant hw]
  exact soft_mono hw fun i => le_sup' a (mem_univ i)

/-- A direct sum uses a single distribution on its blocks at *all* primes.
The right side retains the individual budgets. -/
theorem block_price (hw : 0 ≤ w) (a : ι → ℝ) :
    ∃ u, law u ∧ ∀ (P : Finset ℕ) (localVal : ℕ → ι → ℝ) (H : ι → ℝ),
      (∀ i, ∑ p ∈ P, (a i - localVal p i) ≤ H i) →
      ∑ p ∈ P, (soft w a - soft w (localVal p)) ≤ ∑ i, u i * H i := by
  obtain ⟨x, hx, he⟩ := optimizer hw a
  refine ⟨x, hx, fun P L H h => ?_⟩
  calc
    _ ≤ ∑ p ∈ P, ∑ i, x i * (a i - L p i) := by
      refine sum_le_sum fun p _ => ?_
      rw [← he]
      apply le_trans (sub_le_sub_left (score_le hw hx (L p)) _)
      simp only [score, mul_sub, sum_sub_distrib]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_comm]
      simp_rw [← Finset.mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hx.1 i)

open Adelic

/-- Placed diagonal of nonzero integral scalars, including a singleton hull.
The two sides are the trivial and the p-adic block values. -/
theorem diagonal_loss (S : Sites) {r : ℕ} [NeZero r] (d : Fin r → ℕ)
    (hd : ∀ i, d i ≠ 0) (P : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ p ∈ P, (width S * log r -
      soft (width S) (fun i => -(t * cost (d i) p))) ≤
      t * (log (∏ i, d i : ℕ) / r) := by
  have hr := NeZero.pos r
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  apply le_of_mul_le_mul_left _ hr'
  rw [mul_left_comm (r : ℝ) t, mul_div_cancel₀ _ hr'.ne', Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (total_cost_le d hd P) ht)
  rw [Finset.mul_sum]
  refine sum_le_sum fun p _ => ?_
  rcases (width_nonneg S).eq_or_lt with hz | h
  · rw [← hz, soft, if_neg (lt_irrefl _), zero_mul, zero_sub]
    have h₁ (i : Fin r) : -(univ.sup' univ_nonempty (fun i => -(t * cost (d i) p))) ≤
        t * cost (d i) p := by
      exact neg_le.mp (le_sup' (fun i => -(t * cost (d i) p)) (mem_univ i))
    simpa [← Finset.mul_sum] using sum_le_sum (s := univ) (fun i _ => h₁ i)
  · have hp := local_loss_le hr d (t / width S) p
    have hn : 0 < ∑ i, exp (-(t / width S * cost (d i) p)) :=
      sum_pos (fun _ _ => exp_pos _) univ_nonempty
    rw [loss, Real.log_div hr'.ne' hn.ne'] at hp
    rw [soft, if_pos h]
    simp_rw [show ∀ i, -(t * cost (d i) p) / width S = -(t / width S * cost (d i) p)
      from fun i => by ring]
    have hh := mul_le_mul_of_nonneg_left hp h.le
    rw [← mul_assoc (width S) (t / width S), mul_div_cancel₀ _ h.ne'] at hh
    linarith

/-- A direct sum of integral matrix blocks. The inner placements can vary
by block. Their Smith coefficients are directly shared on those sites. -/
theorem integral_blocks (S : Sites) (A : ι → Sites) {r : ι → ℕ} [∀ i, NeZero (r i)]
    {m n : Type*} [Fintype m] [Fintype n] (T : ι → Matrix m n ℤ)
    (d : ∀ i, Fin (r i) → ℕ) (s : ∀ i, Presentation (T i) (d i)) :
    ∃ u, law u ∧ ∀ (P : Finset ℕ) (t : ℝ), 0 ≤ t →
      ∑ p ∈ P, (soft (width S) (fun i => width (A i) * log (r i)) -
        soft (width S) (fun i => soft (width (A i)) (fun j => -(t * cost (d i j) p)))) ≤
      ∑ i, u i * (t * (log (frobenius (T i)) - log (r i) / 2)) := by
  obtain ⟨u, hu, h⟩ := block_price (width_nonneg S) (fun i => width (A i) * log (r i))
  refine ⟨u, hu, fun P t ht => h P _ _ (fun i => ?_)⟩
  refine (diagonal_loss (A i) (d i) (s i).nz P ht).trans (mul_le_mul_of_nonneg_left ?_ ht)
  rw [div_le_iff₀ (by exact_mod_cast (NeZero.pos (r i)) : (0 : ℝ) < r i), mul_comm]
  exact (s i).height (NeZero.pos _)

end Placed
