import BlockGain
import PlacedPricing

/-!
# Anchored projective Vandermonde on several square-greedy orbits

Each selected block gives an integral point (A - B, B), with G dividing A.
The extra row factor A records private primes even if no two words share them.
The pair divisor retains the mixed valuations of G and B.
-/

open Finset Matrix Adelic
noncomputable section
namespace SquareProbe

variable {q r : ℕ}

def cross (b c : Block q) : ℤ := (c.A : ℤ) * b.B - (b.A : ℤ) * c.B

def pairGain (b c : Block q) := Nat.gcd (c.G * b.B) (b.G * c.B)

theorem pair_pos (b c : Block q) : 0 < pairGain b c :=
  Nat.gcd_pos_of_pos_left _ (Nat.mul_pos c.G_pos b.B_pos)

theorem pair_dvd (b c : Block q) : (pairGain b c : ℤ) ∣ cross b c := by
  have h₁ : pairGain b c ∣ c.A * b.B := (Nat.gcd_dvd_left _ _).trans
    (Nat.mul_dvd_mul c.gain_dvd dvd_rfl)
  have h₂ : pairGain b c ∣ b.A * c.B := (Nat.gcd_dvd_right _ _).trans
    (Nat.mul_dvd_mul b.gain_dvd dvd_rfl)
  exact dvd_sub (by exact_mod_cast h₁) (by exact_mod_cast h₂)

theorem pair_depth (b c : Block q) (p : ℕ) :
    (pairGain b c).factorization p =
      min (c.G.factorization p + b.B.factorization p)
          (b.G.factorization p + c.B.factorization p) := by
  rw [pairGain, Nat.factorization_gcd (mul_ne_zero c.G_pos.ne' b.B_pos.ne')
    (mul_ne_zero b.G_pos.ne' c.B_pos.ne'), Nat.factorization_mul c.G_pos.ne' b.B_pos.ne',
    Nat.factorization_mul b.G_pos.ne' c.B_pos.ne', Finsupp.inf_apply, Finsupp.add_apply,
    Finsupp.add_apply]

theorem cross_eq (b c : Block q) :
    (cross b c : ℚ) = (b.B : ℚ) * c.B * (c.slope - b.slope) := by
  have hb := b.B_pos
  have hc := c.B_pos
  unfold cross Block.slope
  push_cast
  field_simp
  ring

theorem cross_ne {b c : Block q} (h : b.slope ≠ c.slope) : cross b c ≠ 0 := by
  have hb := b.B_pos
  have hc := c.B_pos
  have hq : (cross b c : ℚ) ≠ 0 := by
    rw [cross_eq]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr (Ne.symm h))
  exact fun hz => hq (by rw [hz, Int.cast_zero])

theorem abs_cross (b c : Block q) :
    ((cross b c).natAbs : ℚ) = (b.B : ℚ) * c.B * |c.slope - b.slope| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, cross_eq, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℚ) ≤ (b.B : ℚ) * c.B)]

/-- Exact separation after cancelling the greatest common divisor of the two
mixed terms. This is stronger than cancelling just gcd(G_b,G_c). -/
theorem spacing {b c : Block q} (h : b.slope ≠ c.slope) :
    (pairGain b c : ℚ) ≤ (b.B : ℚ) * c.B * |c.slope - b.slope| ∧
    |c.slope - b.slope| < max (4 / (b.first : ℚ)) (4 / (c.first : ℚ)) := by
  constructor
  · rw [← abs_cross]
    have hd := Int.natAbs_dvd_natAbs.mpr (pair_dvd b c)
    rw [Int.natAbs_natCast] at hd
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr (cross_ne h)) hd
  · have hb := b.slope_bounds
    have hc := c.slope_bounds
    rw [abs_lt]
    constructor
    · have hm := hb.2.trans_le (le_max_left _ (4 / (c.first : ℚ)))
      linarith
    · exact (sub_le_self _ hb.1).trans_lt (hc.2.trans_le (le_max_right _ _))

variable (f : Fin r → Block q)

/-- Center the rows at the first reciprocal square. -/
def probe : Matrix (Fin r) (Fin r) ℤ :=
  diagonal (fun i => ((f i).A : ℤ)) *
    projVandermonde (fun i => ((f i).A : ℤ) - (f i).B) (fun i => ((f i).B : ℤ))

/-- No factorization, sign choices, or prescribed prime set enter this product. -/
def bill : ℕ :=
  (∏ i, (f i).G) * ∏ i, ∏ j ∈ Ioi i, pairGain (f i) (f j)

def distinctSlopes := Function.Injective fun i => (f i).slope

theorem probe_det :
    (probe f).det = (∏ i, ((f i).A : ℤ)) * ∏ i, ∏ j ∈ Ioi i, cross (f i) (f j) := by
  rw [probe, det_mul, det_diagonal, det_projVandermonde]
  congr 1
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  unfold cross
  ring

theorem bill_dvd : (bill f : ℤ) ∣ (probe f).det := by
  rw [probe_det, bill]
  push_cast
  apply mul_dvd_mul
  · exact prod_dvd_prod_of_dvd _ _ fun i _ => by exact_mod_cast (f i).gain_dvd
  · exact prod_dvd_prod_of_dvd _ _ fun i _ =>
      prod_dvd_prod_of_dvd _ _ fun j _ => pair_dvd _ _

theorem bill_pos : 0 < bill f :=
  mul_pos (prod_pos fun i _ => (f i).G_pos)
    (prod_pos fun _ _ => prod_pos fun _ _ => pair_pos _ _)

theorem probe_ne (h : distinctSlopes f) : (probe f).det ≠ 0 := by
  rw [probe_det]
  apply mul_ne_zero
  · exact prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (f i).A_pos.ne'
  · refine prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj => ?_
    exact cross_ne (fun he => (mem_Ioi.mp hj).ne (h he))

theorem bill_dvd_abs : bill f ∣ (probe f).det.natAbs := by
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (bill_dvd f)

/-- Exact p-adic invoice, retaining the min of sums, even at repeated powers. -/
theorem bill_depth (p : ℕ) :
    (bill f).factorization p = (∑ i, (f i).G.factorization p) +
      ∑ i, ∑ j ∈ Ioi i, min ((f j).G.factorization p + (f i).B.factorization p)
        ((f i).G.factorization p + (f j).B.factorization p) := by
  have hG (i : Fin r) (_ : i ∈ (univ : Finset (Fin r))) := (f i).G_pos.ne'
  have hP (i j : Fin r) (_ : j ∈ Ioi i) := (pair_pos (f i) (f j)).ne'
  have hQ (i : Fin r) (_ : i ∈ (univ : Finset (Fin r))) := prod_ne_zero_iff.mpr (hP i)
  rw [bill, Nat.factorization_mul (prod_ne_zero_iff.mpr hG) (prod_ne_zero_iff.mpr hQ),
    Nat.factorization_prod hG, Nat.factorization_prod hQ, Finsupp.add_apply,
    Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.factorization_prod (hP i), Finsupp.finsetSum_apply]
  exact sum_congr rfl fun j _ => pair_depth _ _ _

/-- The archimedean side as an exact product of greedy slope differences. -/
def arch : ℚ := (∏ i, ((f i).A : ℚ)) * ∏ i, ∏ j ∈ Ioi i,
    ((f i).B : ℚ) * (f j).B * |(f j).slope - (f i).slope|

theorem arch_eq : arch f = ((probe f).det.natAbs : ℚ) := by
  rw [probe_det]
  rw [← Int.natAbsHom_apply]
  simp only [map_mul, map_prod]
  simp only [Int.natAbsHom_apply, Int.natAbs_natCast, Nat.cast_mul, Nat.cast_prod,
    abs_cross, arch]

theorem arch_bound (h : distinctSlopes f) : (bill f : ℚ) ≤ arch f := by
  rw [arch_eq]
  exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr (probe_ne f h)) (bill_dvd_abs f)

/-- Private and pair contributions, simultaneously at every prime. -/
theorem all_prime_price (h : distinctSlopes f) (hr : 0 < r) (P : Finset ℕ) :
    (∑ p ∈ P, cost (bill f) p) ≤ Real.log (arch f : ℝ) ∧
    Real.log (arch f : ℝ) ≤
      r * (Real.log (frobenius (probe f)) - Real.log (r : ℝ) / 2) := by
  rw [arch_eq, Rat.cast_natCast]
  constructor
  · apply (partial_cost_le _ _).trans
    apply Real.log_le_log (by exact_mod_cast bill_pos f : (0 : ℝ) < bill f)
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr (probe_ne f h)) (bill_dvd_abs f)
  · exact minor_height hr (probe f) (Function.Embedding.refl _) (Function.Embedding.refl _)
      (probe_ne f h) dvd_rfl

/-- Exact full-rank Smith product, proved by the two integral restrictions. -/
theorem smith_product (h : distinctSlopes f) :
    ∃ d : Fin r → ℕ, Presentation (probe f) d ∧
      (∏ i, d i) = (probe f).det.natAbs ∧ bill f ∣ ∏ i, d i := by
  obtain ⟨k, d, s⟩ := presentation_exists (probe f)
  have hdet : ((probe f).map (Int.castRingHom ℚ)).det ≠ 0 := by
    change ((probe f).map Int.cast : Matrix _ _ ℚ).det ≠ 0
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.mpr (probe_ne f h)
  have he : k = r := s.rational_rank.symm.trans
    ((rank_of_det_ne_zero hdet).trans (Fintype.card_fin _))
  subst k
  have h₁ : (∏ i, d i) ∣ (probe f).det.natAbs :=
    s.dvd_minor (Function.Embedding.refl _) (Function.Embedding.refl _)
  obtain ⟨U, V, hv⟩ := s.extract
  have h₂ := congrArg Matrix.det hv
  rw [det_mul, det_mul, det_diagonal, ← Nat.cast_prod] at h₂
  have h₃ : (probe f).det ∣ ((∏ i, d i : ℕ) : ℤ) := by
    rw [← h₂]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h₄ := Int.natAbs_dvd_natAbs.mpr h₃
  rw [Int.natAbs_natCast] at h₄
  have he := Nat.dvd_antisymm h₁ h₄
  exact ⟨d, s, he, he.symm ▸ bill_dvd_abs f⟩

/-- Each prime kills all rows whose gain it divides. -/
theorem rank_drop {p : ℕ} (hp : Nat.Prime p) :
    ((probe f).map (Int.castRingHom (ZMod p))).rank ≤
      (univ.filter fun i => ¬ p ∣ (f i).G).card := by
  let : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  have e : (diagonal (fun i => ((f i).A : ℤ))).map φ =
      diagonal (fun i => ((f i).A : ZMod p)) := by
    ext i j
    by_cases h : i = j <;> simp [φ, h]
  rw [probe, Matrix.map_mul, e]
  refine (rank_mul_le_left _ _).trans ?_
  rw [Matrix.rank_diagonal, Fintype.card_subtype]
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, fun hd => (mem_filter.mp hi).2 ?_⟩
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (hd.trans (f i).gain_dvd)

/-- A direct sum of the Smith entries of the probe, on any given placement. -/
theorem placed_price [NeZero r] (h : distinctSlopes f) :
    ∃ d : Fin r → ℕ, Presentation (probe f) d ∧
      ∀ (S : Placed.Sites) (P : Finset ℕ) (t : ℝ), 0 ≤ t →
      ∑ p ∈ P, (Placed.width S * Real.log r -
        Placed.soft (Placed.width S) (fun i => -(t * cost (d i) p))) ≤
        t * (Real.log (arch f : ℝ) / r) := by
  obtain ⟨d, s, he, _⟩ := smith_product f h
  refine ⟨d, s, fun S P t ht => ?_⟩
  rw [arch_eq, Rat.cast_natCast, ← he]
  exact Placed.diagonal_loss S d s.nz P ht

/-- Every family, including repeated slopes, pays every anchor and all
nonzero pair determinants. There is no penalty assigned to a zero minor. -/
theorem all_families (P : Finset ℕ) :
    (∑ p ∈ P, ((∑ i, cost (f i).G p) +
      ∑ i, ∑ j ∈ Ioi i with (f i).slope ≠ (f j).slope,
        cost (pairGain (f i) (f j)) p)) ≤
    (∑ i, Real.log (f i).A) +
      ∑ i, ∑ j ∈ Ioi i with (f i).slope ≠ (f j).slope,
        Real.log (((f i).B : ℝ) * (f j).B * |((f j).slope : ℝ) - (f i).slope|) := by
  rw [sum_add_distrib, sum_comm, sum_comm (s := P)]
  apply add_le_add
  · refine sum_le_sum fun i _ => (partial_cost_le _ _).trans (Real.log_le_log ?_ ?_)
    · exact_mod_cast (f i).G_pos
    · exact_mod_cast Nat.le_of_dvd (f i).A_pos (f i).gain_dvd
  · refine sum_le_sum fun i _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun j hj => (partial_cost_le _ _).trans (Real.log_le_log ?_ ?_)
    · exact_mod_cast pair_pos (f i) (f j)
    · exact_mod_cast (spacing (mem_filter.mp hj).2).1

end SquareProbe
