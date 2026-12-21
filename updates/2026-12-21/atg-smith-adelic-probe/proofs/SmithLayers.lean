import OutsideMass

/-!
# Individual Smith layers detected by a square probe

The matching may vary with the prime. It works for all valuation thresholds
and for all positive scales at that prime.
-/

open Finset Matrix Real
noncomputable section
namespace Adelic

variable {r : ℕ} {T : Matrix (Fin r) (Fin r) ℤ} {c d : Fin r → ℕ}

/-- A unit determinant has a permutation transversal of p-units. -/
theorem transversal (L : Matrix (Fin r) (Fin r) ℤ) (hL : L.det.natAbs = 1)
    {p : ℕ} (hp : p.Prime) :
    ∃ σ : Equiv.Perm (Fin r), ∀ j, ¬ p ∣ (L (σ j) j).natAbs := by
  by_contra! h
  have hdiv : (p : ℤ) ∣ L.det := by
    rw [det_apply']
    apply dvd_sum
    intro σ _
    obtain ⟨j, hj⟩ := h σ
    have hu : (p : ℤ) ∣ L (σ j) j := Int.natAbs_dvd_natAbs.mp (by simpa)
    exact dvd_mul_of_dvd_right (hu.trans (dvd_prod_of_mem (fun i => L (σ i) i) (mem_univ j))) _
  have hh := Int.natAbs_dvd_natAbs.mpr hdiv
  rw [hL, Int.natAbs_natCast] at hh
  exact hp.not_dvd_one hh

/-- A row divisor gives a lower bound for one Smith factor per row.
The use of the right adjugate avoids any denominators. -/
theorem match_rows (s : Presentation T d) (hD : (∏ i, d i) = T.det.natAbs)
    (hc : ∀ i, c i ≠ 0) (hrow : ∀ i j, (c i : ℤ) ∣ T i j)
    {p : ℕ} (hp : p.Prime) :
    ∃ σ : Equiv.Perm (Fin r), ∀ j,
      (c (σ j)).factorization p ≤ (d j).factorization p := by
  obtain ⟨L, R, he⟩ := s.expand
  have hLR : L.det.natAbs * R.det.natAbs = 1 := by
    apply mul_right_cancel₀ (show (∏ i, d i) ≠ 0 from prod_ne_zero_iff.mpr fun i _ => s.nz i)
    conv => rhs; rw [one_mul, hD, he, det_mul, det_mul, det_diagonal, ← Nat.cast_prod,
      Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
    rw [mul_right_comm]
  have hL : L.det.natAbs = 1 := Nat.dvd_one.mp ((dvd_mul_right _ _).trans (dvd_of_eq hLR))
  have hR : R.det.natAbs = 1 := by simpa only [hL, one_mul] using hLR
  obtain ⟨σ, hs⟩ := transversal L hL hp
  refine ⟨σ, fun j => ?_⟩
  have h : (c (σ j) : ℤ) ∣ (T * R.adjugate) (σ j) j := by
    rw [mul_apply]
    exact dvd_sum fun k _ => dvd_mul_of_dvd_left (hrow _ _) _
  rw [he, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal] at h
  have hh := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_mul, hR, one_mul, Int.natAbs_mul, Int.natAbs_natCast,
    Int.natAbs_natCast] at hh
  have hz : (L (σ j) j).natAbs ≠ 0 := fun e => hs j (by rw [e]; exact dvd_zero _)
  have hv := (Nat.factorization_le_iff_dvd (hc _) (mul_ne_zero hz (s.nz j))).mpr hh p
  rwa [Nat.factorization_mul hz (s.nz j), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (hs j), zero_add] at hv

theorem loss_of_matching (hr : 0 < r) {p : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∃ σ : Equiv.Perm (Fin r), ∀ j,
      (c (σ j)).factorization p ≤ (d j).factorization p) :
    loss c t p ≤ loss d t p := by
  obtain ⟨σ, hσ⟩ := h
  let : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  unfold loss
  apply Real.log_le_log (div_pos (by positivity) (sum_pos (fun _ _ => exp_pos _) univ_nonempty))
  apply div_le_div_of_nonneg_left (by positivity) (sum_pos (fun _ _ => exp_pos _) univ_nonempty)
  rw [← Equiv.sum_comp σ (fun i => exp (-(t * cost (c i) p)))]
  exact sum_le_sum fun j _ => Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hσ j) (log_nat_nonneg p)) ht))

end Adelic

namespace SquareProbe
open Adelic

variable {r q : ℕ} (f : Fin r → Block q)

/-- Forced row divisor, computed without factoring the determinant. -/
def rowGain (i : Fin r) := (f i).G * Nat.gcd (f i).G (f i).B ^ (r - 1)

theorem rowGain_pos (i : Fin r) : 0 < rowGain f i :=
  Nat.mul_pos (f i).G_pos (pow_pos (Nat.gcd_pos_of_pos_left _ (f i).G_pos) _)

theorem rowGain_dvd (i j : Fin r) : (rowGain f i : ℤ) ∣ probe f i j := by
  let b := f i
  let u := Nat.gcd b.G b.B
  have hg : (b.G : ℤ) ∣ (b.A : ℤ) := by exact_mod_cast b.gain_dvd
  have hu : (u : ℤ) ∣ (b.G : ℤ) := by exact_mod_cast Nat.gcd_dvd_left b.G b.B
  have hv : (u : ℤ) ∣ (b.B : ℤ) := by exact_mod_cast Nat.gcd_dvd_right b.G b.B
  have hj : j.val + j.rev.val = r - 1 := by
    change j.val + (r - (j.val + 1)) = r - 1
    omega
  rw [rowGain, Nat.cast_mul, Nat.cast_pow, probe, Matrix.diagonal_mul,
    Matrix.projVandermonde_apply, ← hj, pow_add]
  exact mul_dvd_mul hg (mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_sub (hu.trans hg) hv) _)
    (pow_dvd_pow_of_dvd hv _))

theorem row_depth (i : Fin r) (p : ℕ) :
    (rowGain f i).factorization p = (f i).G.factorization p +
      (r - 1) * min ((f i).G.factorization p) ((f i).B.factorization p) := by
  rw [rowGain, Nat.factorization_mul (f i).G_pos.ne'
    (pow_ne_zero _ (Nat.gcd_pos_of_pos_left _ (f i).G_pos).ne'),
    Nat.factorization_pow, Nat.factorization_gcd (f i).G_pos.ne' (f i).B_pos.ne',
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.inf_apply]

theorem whole_row_depth (i : Fin r) (hw : (f i).roots = (f i).word)
    {p : ℕ} (hq : ¬ p ∣ q) (hx : ¬ p ∣ (f i).first) :
    (rowGain f i).factorization p = 2 * r * (f i).L.factorization p := by
  have hb := congrArg (fun n : ℕ => n.factorization p) (f i).split_first
  simp only [Nat.factorization_mul (f i).B_pos.ne' (pow_ne_zero _ (f i).first_pos.ne'),
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hx, mul_zero, add_zero] at hb
  rw [row_depth, whole_depth hw hq, hb, min_self]
  have he := Nat.sub_add_cancel (show 1 ≤ r from lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
  calc
    _ = 2 * (r - 1 + 1) * (f i).L.factorization p := by ring
    _ = _ := by rw [he]

/-- A single diagonal. At each prime every row is matched to a Smith coefficient
at all depths, yielding the scale-dependent comparison before summation. -/
theorem smith_layers (hr : 0 < r) (h : distinctSlopes f) :
    ∃ d : Fin r → ℕ, Presentation (probe f) d ∧ (∏ j, d j) = (probe f).det.natAbs ∧
      (∀ p : ℕ, p.Prime → ∃ σ : Equiv.Perm (Fin r), ∀ j,
        (rowGain f (σ j)).factorization p ≤ (d j).factorization p) ∧
      ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ t : ℝ, 0 ≤ t →
        (∑ p ∈ P, loss (rowGain f) t p) ≤ ∑ p ∈ P, loss d t p ∧
        r * (∑ p ∈ P, loss d t p) ≤ t * log (arch f : ℝ) := by
  obtain ⟨d, s, he, _⟩ := smith_product f h
  have hm := fun (p : ℕ) (hp : p.Prime) =>
    match_rows s he (fun i => (rowGain_pos f i).ne') (rowGain_dvd f) hp
  refine ⟨d, s, he, hm, fun P hp t ht => ⟨sum_le_sum fun p hmem =>
    loss_of_matching hr ht (hm p (hp p hmem)), ?_⟩⟩
  rw [arch_eq, Rat.cast_natCast, ← he]
  exact total_loss_le hr d s.nz ht P


/-- No multiplicity residual for the outside part of the lcm. The prime
set P can include every prime of all the root lcms outside S. -/
theorem lcm_budget (hr : 0 < r) (h : distinctSlopes f)
    (hw : ∀ i, (f i).roots = (f i).word)
    (S P : Finset ℕ) (hd : Disjoint P S)
    (hp : ∀ p ∈ P, p.Prime) (hq : ∀ p ∈ P, ¬ p ∣ q)
    (hx : ∀ p ∈ P, ∀ i, ¬ p ∣ (f i).first) :
    2 * (r : ℝ) * (∑ i, ∑ p ∈ P, cost (f i).L p) ≤ remaining f S := by
  obtain ⟨d, s, he, hm, _⟩ := smith_layers f hr h
  have hh := partial_cost_le (probe f).det.natAbs (P ∪ S)
  rw [sum_union hd] at hh
  rw [remaining, arch_eq, Rat.cast_natCast, sum_comm, Finset.mul_sum]
  apply le_trans _ (le_sub_iff_add_le.mpr hh)
  refine sum_le_sum fun p hmem => ?_
  obtain ⟨σ, hσ⟩ := hm p (hp p hmem)
  rw [← he, Finset.mul_sum, ← Equiv.sum_comp σ (fun i =>
    2 * (r : ℝ) * cost (f i).L p)]
  have hd' (i : Fin r) (_ : i ∈ (univ : Finset (Fin r))) := s.nz i
  simp only [cost, Nat.factorization_prod hd', Finsupp.finsetSum_apply,
    Nat.cast_sum, Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (log_nat_nonneg p)
  have hv := hσ i
  rw [whole_row_depth f _ (hw _) (hq p hmem) (hx p hmem _)] at hv
  exact_mod_cast hv

/-- Sufficient finite threshold for forcing many small outside lcms,
including families where W(S) counts a prime arbitrarily often. -/
theorem lcm_fraction (hr : 0 < r) (h : distinctSlopes f)
    (hw : ∀ i, (f i).roots = (f i).word) (hQ : 1 < q)
    (S P : Finset ℕ) (hd : Disjoint P S)
    (hp : ∀ p ∈ P, p.Prime) (hq : ∀ p ∈ P, ¬ p ∣ q)
    (hx : ∀ p ∈ P, ∀ i, ¬ p ∣ (f i).first)
    {c d : ℝ} (hc : 0 < c) (hlt : d < c)
    (hsmall : remaining f S ≤ 2 * (r : ℝ) ^ 2 * (d * log q)) :
    0 < 1 - d / c ∧ (1 - d / c) * r ≤
      ((univ.filter fun i => (∑ p ∈ P, cost (f i).L p) ≤ c * log q).card : ℝ) := by
  refine budget_fraction (fun i => ∑ p ∈ P, cost (f i).L p) (log q) c d hc
    (Real.log_pos (by exact_mod_cast hQ : (1 : ℝ) < q)) hlt
    (fun _ => sum_nonneg fun _ _ => cost_nonneg _ _) ?_
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (r : ℝ) by positivity)
  refine (lcm_budget f hr h hw S P hd hp hq hx).trans (hsmall.trans ?_)
  exact le_of_eq (by ring)

end SquareProbe

