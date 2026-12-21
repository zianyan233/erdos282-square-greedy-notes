import OrbitProbe

/-!
# Height and cancellation for an arbitrary selected block

The exterior alone supplies the denominator R. After removing the
forced gains, a block enters through J = gcd(L²,R), its first root
and the known rational sum of the block.
-/

open Matrix Finset Adelic
noncomputable section
namespace SquareProbe

variable {q r : ℕ} (b c : Block q)

def Block.J := Nat.gcd (b.L ^ 2) b.R
def Block.K := b.A / b.G

theorem Block.split_scale : b.G * b.J = b.L ^ 2 := by
  apply mul_right_cancel₀ b.R_pos.ne'
  rw [mul_right_comm, Block.G, Nat.div_mul_cancel (Nat.dvd_lcm_right _ _),
    Block.J, mul_comm, Nat.gcd_mul_lcm]

theorem Block.split_anchor : b.G * b.K = b.A := Nat.mul_div_cancel' b.gain_dvd

theorem Block.split_first : b.B * b.first ^ 2 = b.L ^ 2 := by
  rw [Block.B, ← mul_pow, Nat.div_mul_cancel b.first_dvd]

theorem Block.known : (b.K : ℚ) =
    (b.J : ℚ) * ((b.a : ℚ) / q - value (b.word \ b.roots)) := by
  have hv : value (b.word \ b.roots) + value b.roots = (b.a : ℚ) / q :=
    (sum_sdiff b.sub).trans b.trace.total
  have hA : (b.A : ℚ) = (b.L : ℚ) ^ 2 * value b.roots := clear (b.pos b.sub)
  rw [← hv, add_sub_cancel_left]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr b.G_pos.ne' : (b.G : ℚ) ≠ 0)
  rw [← Nat.cast_mul, b.split_anchor, ← mul_assoc, ← Nat.cast_mul, b.split_scale, Nat.cast_pow]
  exact hA

def joint (b c : Block q) := b.J * c.first ^ 2

def common (b c : Block q) := Nat.gcd (joint b c) (joint c b)

theorem mixed_cancel :
    (c.G * b.B) * common b c = pairGain b c * joint b c := by
  have he : c.G * b.B * joint c b = b.G * c.B * joint b c := by
    unfold joint
    calc
      _ = (c.G * c.J) * (b.B * b.first ^ 2) := by ring
      _ = (b.G * b.J) * (c.B * c.first ^ 2) := by
        rw [b.split_scale, c.split_scale, b.split_first, c.split_first, mul_comm]
      _ = _ := by ring
  rw [common, ← Nat.gcd_mul_left, he, Nat.gcd_mul_right, pairGain]

/-- No division by a cross difference. Valid also on coincident slopes. -/
theorem normalized_cross :
    (common b c : ℤ) * cross b c = (pairGain b c : ℤ) *
      ((c.K : ℤ) * joint b c - (b.K : ℤ) * joint c b) := by
  have h₁ := mixed_cancel b c
  have h₂ := mixed_cancel c b
  rw [show common c b = common b c from Nat.gcd_comm _ _,
    show pairGain c b = pairGain b c from Nat.gcd_comm _ _] at h₂
  have e₁ : (c.G : ℤ) * b.B * common b c = (pairGain b c : ℤ) * joint b c :=
    by exact_mod_cast h₁
  have e₂ : (b.G : ℤ) * c.B * common b c = (pairGain b c : ℤ) * joint c b :=
    by exact_mod_cast h₂
  rw [cross, ← c.split_anchor, ← b.split_anchor, Nat.cast_mul, Nat.cast_mul]
  linear_combination (c.K : ℤ) * e₁ - (b.K : ℤ) * e₂

/-- Cancellation identity for the entire probe. -/
theorem normalized_det (f : Fin r → Block q) :
    (probe f).det * (∏ i, ∏ j ∈ Ioi i, (common (f i) (f j) : ℤ)) =
      (bill f : ℤ) * ((∏ i, ((f i).K : ℤ)) *
        ∏ i, ∏ j ∈ Ioi i, (((f j).K : ℤ) * joint (f i) (f j) -
          ((f i).K : ℤ) * joint (f j) (f i))) := by
  have h : (∏ i, ∏ j ∈ Ioi i, (common (f i) (f j) : ℤ) * cross (f i) (f j)) =
      ∏ i, ∏ j ∈ Ioi i, (pairGain (f i) (f j) : ℤ) *
        (((f j).K : ℤ) * joint (f i) (f j) - ((f i).K : ℤ) * joint (f j) (f i)) :=
    prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => normalized_cross _ _
  simp only [prod_mul_distrib] at h
  rw [probe_det, mul_assoc, mul_comm (∏ i, ∏ j ∈ Ioi i, cross (f i) (f j)), h, bill]
  simp only [← Block.split_anchor, Nat.cast_mul, Nat.cast_prod, prod_mul_distrib]
  ring

theorem Block.center :
    0 ≤ (b.A : ℝ) - b.B ∧ (b.A : ℝ) - b.B ≤ b.B := by
  have hf : (4 : ℚ) ≤ b.first := by
    exact_mod_cast b.trace.roots _ (b.sub b.first_mem)
  have hb : (0 : ℚ) < b.B := by exact_mod_cast b.B_pos
  have ht : b.slope < 1 := b.slope_bounds.2.trans_le
    ((div_le_one (by exact_mod_cast b.first_pos : (0 : ℚ) < b.first)).mpr hf)
  rw [Block.slope, sub_lt_iff_lt_add, div_lt_iff₀ hb] at ht
  have ha : (b.A : ℝ) < (1 + 1) * b.B := by exact_mod_cast ht
  exact ⟨sub_nonneg.mpr (by exact_mod_cast b.B_le_A), by linarith⟩

/-- The Frobenius height is controlled by the actual complementary squares. -/
theorem probe_energy (f : Fin r → Block q) :
    energy (probe f) ≤ r * ∑ i, (((f i).A : ℝ) * (f i).B ^ (r - 1)) ^ 2 := by
  rw [energy, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  let C := ((f i).A : ℝ) * (f i).B ^ (r - 1)
  have he : ∑ _ : Fin r, C ^ 2 = (r : ℝ) * C ^ 2 := by simp
  refine le_trans ?_ he.le
  refine sum_le_sum fun j _ => ?_
  rw [probe, Matrix.diagonal_mul, Matrix.projVandermonde_apply]
  push_cast
  have h := (f i).center
  apply pow_le_pow_left₀ (mul_nonneg (by positivity)
    (mul_nonneg (pow_nonneg h.1 _) (by positivity)))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hj : j.val + j.rev.val = r - 1 := by
    change j.val + (r - (j.val + 1)) = r - 1
    omega
  rw [← hj, pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 h.2 _) (by positivity)

end SquareProbe
