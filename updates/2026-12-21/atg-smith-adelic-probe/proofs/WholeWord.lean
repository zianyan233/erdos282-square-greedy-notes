import OrbitProbe

/-!
# Whole-word probe and its exact cancellation

For reduced inputs with a common first root, the ratio of the actual
determinant to the simultaneous forced divisor is independent of the later roots.
-/

open Finset Matrix Adelic Erdos282
noncomputable section
namespace SquareProbe

variable {q r : ℕ} {b c : Block q}

theorem whole_data (h : b.roots = b.word) (hc : b.a.Coprime q) :
    b.G * q = b.L ^ 2 ∧ b.A = b.G * b.a ∧ b.B * b.first ^ 2 = b.L ^ 2 := by
  have hq := b.qpos
  have he : b.A * q = b.L ^ 2 * b.a := by
    have hh : (b.A : ℚ) = (b.L : ℚ) ^ 2 * value b.roots := clear (b.pos b.sub)
    rw [h, b.trace.total, ← mul_div_assoc, eq_div_iff (by positivity)] at hh
    exact_mod_cast hh
  have hd : q ∣ b.L ^ 2 := hc.symm.dvd_of_dvd_mul_right (he ▸ dvd_mul_left _ _)
  have hR : b.R = q := by simp [Block.R, Block.E, h, scale]
  have hG : b.G * q = b.L ^ 2 := by
    rw [Block.G, hR, Nat.lcm_eq_left hd, Nat.div_mul_cancel hd]
  refine ⟨hG, ?_, ?_⟩
  · apply mul_right_cancel₀ hq.ne'
    rw [he, ← hG]
    ring
  · rw [Block.B, ← mul_pow, Nat.div_mul_cancel b.first_dvd]

theorem whole_cross (hb : b.roots = b.word) (hc : c.roots = c.word)
    (hbq : b.a.Coprime q) (hcq : c.a.Coprime q) (hf : b.first = c.first) :
    cross b c = (pairGain b c : ℤ) * ((c.a : ℤ) - b.a) := by
  obtain ⟨e₁, e₂, e₃⟩ := whole_data hb hbq
  obtain ⟨f₁, f₂, f₃⟩ := whole_data hc hcq
  have eq : c.G * b.B = b.G * c.B := by
    apply mul_right_cancel₀ b.qpos.ne'
    apply mul_right_cancel₀ (pow_ne_zero 2 c.first_pos.ne')
    rw [hf] at e₃
    calc
      _ = c.G * q * (b.B * c.first ^ 2) := by ring
      _ = b.G * q * (c.B * c.first ^ 2) := by rw [e₃, f₃, e₁, f₁, mul_comm]
      _ = _ := by ring
  have hi : (c.G : ℤ) * b.B = (b.G : ℤ) * c.B := by exact_mod_cast eq
  rw [cross, pairGain, eq, Nat.gcd_self, e₂, f₂]
  push_cast
  linear_combination (c.a : ℤ) * hi

variable (f : Fin r → Block q)

/-- Unconditional cancellation, including the sign of the Vandermonde. -/
theorem cancellation (hw : ∀ i, (f i).roots = (f i).word)
    (hc : ∀ i, (f i).a.Coprime q) (hf : ∀ i j, (f i).first = (f j).first) :
    (probe f).det = (bill f : ℤ) * ((∏ i, ((f i).a : ℤ)) *
      (vandermonde (fun i => ((f i).a : ℤ))).det) := by
  rw [probe_det, bill, det_vandermonde]
  have hA (i) := (whole_data (hw i) (hc i)).2.1
  have hC (i j) := whole_cross (hw i) (hw j) (hc i) (hc j) (hf i j)
  simp only [hA, hC, Nat.cast_mul, Nat.cast_prod, prod_mul_distrib]
  ring

theorem whole_injective (hw : ∀ i, (f i).roots = (f i).word)
    (hc : ∀ i, (f i).a.Coprime q) (hf : ∀ i j, (f i).first = (f j).first)
    (ha : Function.Injective fun i => (f i).a) : distinctSlopes f := by
  intro i j he
  change (f i).slope = (f j).slope at he
  have h₀ : (cross (f i) (f j) : ℚ) = 0 := by rw [cross_eq, he, sub_self, mul_zero]
  have h : cross (f i) (f j) = 0 := by exact_mod_cast h₀
  rw [whole_cross (hw i) (hw j) (hc i) (hc j) (hf i j)] at h
  have hn : (pairGain (f i) (f j) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pair_pos _ _).ne'
  exact ha (by exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)).symm)

/-- A family extracted directly from literal upstream hits. Every choice of
nonempty subwords gives the comparison, including duplicate projective points. -/
theorem from_hits (p : Fin r → ℕ) (hq : 0 < q) (hp : ∀ i, 0 < p i)
    (hs : ∀ i, (p i : ℚ) / q ≤ 1 / 12)
    (hit : ∀ i, ∃ t, greedyUnitFractionRem {d | IsSquare d} ((p i : ℚ) / q) t = 0) :
    ∃ g : Fin r → Block q, (∀ i, (g i).a = p i ∧ (g i).roots = (g i).word) ∧
      ∀ (S : Fin r → Finset ℕ) (sub : ∀ i, S i ⊆ (g i).word)
        (ne : ∀ i, (S i).Nonempty),
        let u i : Block q := { g i with roots := S i, sub := sub i, ne := ne i }
        (bill u : ℤ) ∣ (probe u).det ∧
          (distinctSlopes u → 0 < r → ∀ P : Finset ℕ,
            ∑ l ∈ P, cost (bill u) l ≤ Real.log (arch u : ℝ)) := by
  have hex (i : Fin r) : ∃ s, Trace ((p i : ℚ) / q) s ∧ s.Nonempty := by
    obtain ⟨t, ht⟩ := hit i
    have hi := hp i
    have hx : (0 : ℚ) < (p i : ℚ) / q := by positivity
    obtain ⟨s, h⟩ := extract hx.le (hs i) ht
    refine ⟨s, h, ?_⟩
    by_contra! he
    have hz := h.total
    rw [he] at hz
    exact hx.ne' (by simpa [value] using hz.symm)
  choose w hw hn using hex
  refine ⟨fun i => ⟨hq, p i, w i, hw i, w i, Subset.rfl, hn i⟩,
    fun _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨bill_dvd _, fun h hr P => (all_prime_price _ h hr P).1⟩⟩

end SquareProbe
