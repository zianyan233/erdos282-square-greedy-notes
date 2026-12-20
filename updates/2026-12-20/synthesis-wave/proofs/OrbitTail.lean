import OrbitCheck
import Dyadic

/-! # Short suffix exclusions used by the large orbit certificates -/

namespace OMA.OrbitTail

open OMA.OrbitCheck OMA.TerminalLCM Finset

/-- The exceptional dyadic unit remains exceptional after multiplication
by any nonzero square, by descent on its root. -/
theorem no_three {u : ℕ} (hu : (u:ZMod 8) = 7)
    (w : ℕ) (hw : w ≠ 0) (x y z : ℕ) :
    x^2+y^2+z^2 ≠ u*w^2 := by
  induction w using Nat.strong_induction_on generalizing x y z with
  | h w ih =>
    intro he
    by_cases h2 : 2 ∣ w
    · have h4 : (x:ZMod 4)^2 + (y:ZMod 4)^2 + (z:ZMod 4)^2 = 0 := by
        have hd : 4 ∣ u*w^2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h2 2) u
        rw [← he] at hd
        simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
      have hzero : ∀ a b c : ZMod 4, a^2+b^2+c^2 = 0 →
          2*a = 0 ∧ 2*b = 0 ∧ 2*c = 0 := by decide
      have hdiv (a : ℕ) (h : 2*(a:ZMod 4) = 0) : 2 ∣ a := by
        have : 4 ∣ 2*a := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using h)
        omega
      obtain ⟨hx,hy,hz⟩ := hzero _ _ _ h4
      obtain ⟨x',rfl⟩ := hdiv x hx
      obtain ⟨y',rfl⟩ := hdiv y hy
      obtain ⟨z',rfl⟩ := hdiv z hz
      obtain ⟨w',rfl⟩ := h2
      exact ih w' (by omega) (by omega) x' y' z' (by linarith)
    · have h8 := congrArg (Nat.cast : ℕ → ZMod 8) he
      push_cast at h8
      rw [hu,Dyadic.odd_sq h2,mul_one] at h8
      exact (by decide : ∀ a b c : ZMod 8, a^2+b^2+c^2 ≠ 7) _ _ _ h8

/-- The raw numerator and denominator need not be coprime. -/
theorem four_of_unit {a b m u d : ℕ} {n : ℕ → ℕ}
    (hb : 0 < b) (hd : 0 < d) (hu : (u:ZMod 8) = 7)
    (hab : a*b = u*d^2) (hn : ∀ j < m, 0 < n j)
    (hsum : (a:ℚ)/b = ∑ j ∈ range m, 1/(n j:ℚ)^2) : 4 ≤ m := by
  let L := (range m).lcm n
  have hL : L ≠ 0 := lcm_ne_zero_iff.mpr fun j hj => (hn j (mem_range.mp hj)).ne'
  have he := TerminalLCM.clear hb.ne' hL (fun _ hi => dvd_lcm hi) hsum
  let f := fun j => b*(L/n j)
  have hs : (∑ j ∈ range m, (f j)^2) = u*(d*L)^2 := by
    calc
      _ = b^2*(∑ j ∈ range m, (L/n j)^2) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_pow _ _ _
      _ = (a*b)*L^2 := by rw [sq b, mul_assoc, he]; ring
      _ = _ := by rw [hab]; ring
  have h := no_three hu (d*L) (mul_ne_zero hd.ne' hL)
  by_contra! hlt
  interval_cases m
  · exact h 0 0 0 (by simpa using hs)
  · exact h (f 0) 0 0 (by simpa using hs)
  · exact h (f 0) (f 1) 0 (by simpa [sum_range_succ] using hs)
  · exact h (f 0) (f 1) (f 2) (by simpa [sum_range_succ] using hs)

/-- Concrete residue check for the half orbit at cut 49. -/
def halfEnd (a b : ℕ) : Bool :=
  decide (a % 2^84 = 7*2^81 ∧ b % 2^96 = 2^93)

theorem half_tail : Requires halfEnd 4 := by
  intro a b m n _ hb h hn hs
  obtain ⟨ha,hb'⟩ := of_decide_eq_true h
  have he : a*b = ((7+8*(a/2^84))*(1+8*(b/2^96)))*(2^87)^2 := by
    have h₁ := Nat.mod_add_div a (2^84)
    have h₂ := Nat.mod_add_div b (2^96)
    rw [ha] at h₁
    rw [hb'] at h₂
    conv_lhs => rw [← h₁, ← h₂]
    ring
  apply four_of_unit hb (by positivity) _ he hn hs
  push_cast
  simp [show (8:ZMod 8) = 0 by decide]

/-- A valuation witness for an unreduced integer. -/
theorem log_two {x e : ℕ} (h : x % (2*2^e) = 2^e) :
    x.factorization 2 = e := by
  let y := x/(2*2^e)
  have hx : x = 2^e*(1+2*y) := by
    have he := Nat.mod_add_div x (2*2^e)
    rw [h] at he
    unfold y
    linarith
  rw [hx,Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 1+2*y by omega),add_zero]

def powerEnd (a b : ℕ) : Bool :=
  decide (a % (2*2^84) = 2^84 ∧ b % (2*2^171) = 2^171)

/-- The denominator has odd dyadic exponent, impossible for a single square. -/
theorem power_tail : Requires powerEnd 2 := by
  intro a b m n ha hb h hn hs
  obtain ⟨ha',hb'⟩ := of_decide_eq_true h
  have hva := log_two ha'
  have hvb := log_two hb'
  by_contra! hsmall
  interval_cases m
  · simp only [range_zero,sum_empty] at hs
    exact (ne_of_gt (by positivity : 0 < (a:ℚ)/b)) hs
  · have hn0 := hn 0 (by decide)
    simp only [sum_range_one] at hs
    have he : a*(n 0)^2 = b := by
      have hc := (div_eq_div_iff (by positivity : (b:ℚ) ≠ 0)
        (by positivity : (n 0:ℚ)^2 ≠ 0)).mp hs
      rw [one_mul] at hc
      exact_mod_cast hc
    rw [← he,Nat.factorization_mul ha.ne' (pow_ne_zero 2 hn0.ne'),
      Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hvb
    omega

end OMA.OrbitTail
