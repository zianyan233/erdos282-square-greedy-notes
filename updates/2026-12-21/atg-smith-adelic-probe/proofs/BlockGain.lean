import GreedyTrace

/-!
# The all-prime gain of a block of square-greedy roots

No prime set or factorization data are required to compute the gain.
Both the exterior roots and the input can carry smaller prime powers.
-/

open Finset
namespace SquareProbe

/-- Any selected nonempty subword of a terminating expansion at a/q. -/
structure Block (q : ℕ) where
  qpos : 0 < q
  a : ℕ
  word : Finset ℕ
  trace : Trace ((a : ℚ) / q) word
  roots : Finset ℕ
  sub : roots ⊆ word
  ne : roots.Nonempty

def scale (s : Finset ℕ) := s.lcm id

def normSum (s : Finset ℕ) := ∑ n ∈ s, (scale s / n) ^ 2

theorem clear {s : Finset ℕ} (hp : ∀ n ∈ s, 0 < n) :
    (normSum s : ℚ) = (scale s : ℚ) ^ 2 * value s := by
  unfold value normSum
  rw [Nat.cast_sum, Finset.mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hd : n ∣ scale s := dvd_lcm (f := id) hn
  rw [Nat.cast_pow, Nat.cast_div hd (Nat.cast_ne_zero.mpr (hp n hn).ne')]
  ring

variable {q : ℕ} (b : Block q)

def Block.first := b.roots.min' b.ne
def Block.L := scale b.roots
def Block.E := scale (b.word \ b.roots)
def Block.R := Nat.lcm q (b.E ^ 2)
def Block.G := Nat.lcm (b.L ^ 2) b.R / b.R
def Block.A := normSum b.roots
def Block.B := (b.L / b.first) ^ 2
def Block.slope : ℚ := (b.A : ℚ) / b.B - 1

theorem Block.pos {s : Finset ℕ} (h : s ⊆ b.word) : ∀ n ∈ s, 0 < n := by
  intro n hn
  exact lt_of_lt_of_le (by decide : 0 < 4) (b.trace.roots n (h hn))

theorem Block.first_mem : b.first ∈ b.roots := min'_mem _ _

theorem Block.first_pos : 0 < b.first := b.pos b.sub _ b.first_mem

theorem Block.L_pos : 0 < b.L :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun n hn => (b.pos b.sub n hn).ne')

theorem Block.E_pos : 0 < b.E :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun n hn => (b.pos sdiff_subset n hn).ne')

theorem Block.R_pos : 0 < b.R :=
  Nat.pos_of_ne_zero (Nat.lcm_ne_zero b.qpos.ne' (pow_ne_zero 2 b.E_pos.ne'))

theorem Block.G_pos : 0 < b.G :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.lcm_ne_zero
    (pow_ne_zero 2 b.L_pos.ne') b.R_pos.ne')) (Nat.dvd_lcm_right _ _)) b.R_pos

theorem Block.first_dvd : b.first ∣ b.L := dvd_lcm (f := id) b.first_mem

theorem Block.B_pos : 0 < b.B :=
  pow_pos (Nat.div_pos (Nat.le_of_dvd b.L_pos b.first_dvd) b.first_pos) _

theorem Block.B_le_A : b.B ≤ b.A :=
  single_le_sum (f := fun n => (b.L / n) ^ 2) (fun _ _ => Nat.zero_le _) b.first_mem

theorem Block.A_pos : 0 < b.A := b.B_pos.trans_le b.B_le_A

/-- Clearing by the lcm of the exterior squared roots and q, without overcharging
a prime common to those two denominators. -/
theorem Block.gain_dvd : b.G ∣ b.A := by
  have hq := b.qpos
  have he := b.E_pos
  have h₁ : (b.A : ℚ) = (b.L : ℚ) ^ 2 * value b.roots := clear (b.pos b.sub)
  have h₂ : (normSum (b.word \ b.roots) : ℚ) =
      (b.E : ℚ) ^ 2 * value (b.word \ b.roots) := clear (b.pos sdiff_subset)
  have hsum : value (b.word \ b.roots) + value b.roots = (b.a : ℚ) / q :=
    (sum_sdiff b.sub).trans b.trace.total
  have hqR : q ∣ b.R := Nat.dvd_lcm_left _ _
  have heR : b.E ^ 2 ∣ b.R := Nat.dvd_lcm_right _ _
  have e : b.L ^ 2 * ((b.R / b.E ^ 2) * normSum (b.word \ b.roots)) + b.R * b.A =
      b.L ^ 2 * ((b.R / q) * b.a) := by
    have h : (b.L : ℚ) ^ 2 * (↑(b.R / b.E ^ 2) * (normSum (b.word \ b.roots) : ℚ)) +
        (b.R : ℚ) * b.A = (b.L : ℚ) ^ 2 * (↑(b.R / q) * (b.a : ℚ)) := by
      rw [h₁, h₂, Nat.cast_div heR (by positivity), Nat.cast_pow,
        Nat.cast_div hqR (by positivity)]
      field_simp
      rw [div_eq_iff (by positivity : (q : ℚ) ≠ 0) |>.mp hsum.symm]
      ring
    exact_mod_cast h
  apply (Nat.div_dvd_iff_dvd_mul (Nat.dvd_lcm_right _ _) b.R_pos).mpr
  apply Nat.lcm_dvd _ (dvd_mul_right _ _)
  apply (Nat.dvd_add_right (dvd_mul_right (b.L ^ 2)
    (b.R / b.E ^ 2 * normSum (b.word \ b.roots)))).mp
  rw [e]
  exact dvd_mul_right _ _

/-- Exact gain at every prime, including primes dividing the input denominator. -/
theorem Block.depth (p : ℕ) :
    b.G.factorization p = 2 * b.L.factorization p -
      max (q.factorization p) (2 * b.E.factorization p) := by
  unfold Block.G
  rw [Nat.factorization_div (Nat.dvd_lcm_right _ _),
    Nat.factorization_lcm (pow_ne_zero _ b.L_pos.ne') b.R_pos.ne']
  unfold Block.R
  simp only [Nat.factorization_lcm b.qpos.ne' (pow_ne_zero 2 b.E_pos.ne'),
    Finsupp.tsub_apply, Finsupp.sup_apply, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul]
  omega

theorem Block.outside_depth {p : ℕ} (hp : ¬ p ∣ q) :
    b.G.factorization p = 2 * (b.L.factorization p - b.E.factorization p) := by
  rw [b.depth, Nat.factorization_eq_zero_of_not_dvd hp]
  omega

/-- The projective coordinate is the normalized remainder of the selected block. -/
theorem Block.slope_eq :
    b.slope = (b.first : ℚ) ^ 2 * value (b.roots.erase b.first) := by
  have hf := b.first_pos
  have hL := b.L_pos
  have h : (b.A : ℚ) = (b.L : ℚ) ^ 2 * value b.roots := clear (b.pos b.sub)
  have hs : value b.roots = value (b.roots.erase b.first) + 1 / (b.first : ℚ) ^ 2 :=
    (sum_erase_add _ _ b.first_mem).symm
  rw [Block.slope, h, hs, Block.B, Nat.cast_pow, Nat.cast_div b.first_dvd (by positivity)]
  field_simp
  ring

theorem Block.slope_bounds : 0 ≤ b.slope ∧ b.slope < 4 / b.first := by
  have hf := b.first_pos
  have hs : b.roots.erase b.first ⊆ b.word.filter (fun k => b.first < k) := by
    intro k hk
    obtain ⟨hne, hm⟩ := mem_erase.mp hk
    exact mem_filter.mpr ⟨b.sub hm, lt_of_le_of_ne (min'_le _ _ hm) (Ne.symm hne)⟩
  have hv : value (b.roots.erase b.first) ≤ value (b.word.filter fun k => b.first < k) :=
    sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
  rw [b.slope_eq, lt_div_iff₀ (by positivity : (0 : ℚ) < b.first)]
  constructor
  · unfold value
    positivity
  · apply lt_of_le_of_lt _ (b.trace.tail (b.sub b.first_mem))
    convert mul_le_mul_of_nonneg_right hv (by positivity : (0 : ℚ) ≤ (b.first : ℚ)^3)
      using 1
    ring

end SquareProbe
