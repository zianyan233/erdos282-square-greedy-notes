import Spectral
import FirstCut

/-!
# Wronskians of two affine forms

For lines x+uT and y+vT the determinant x v - y u is the numerator
of the difference of logarithmic derivatives at zero. FirstCut supplies
the exact modulus M t even when a factor M/t survives in the denominator.
-/

open Finset Erdos282 SqInertUpstream SqWitt SqSpectral
namespace SqWronskian

def wr (x y u v : ℕ) : ℤ := (x:ℤ)*v - (y:ℤ)*u

theorem log_derivative {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (u v : ℕ) :
    (v:ℚ)/y - (u:ℚ)/x = (wr x y u v : ℚ)/((x:ℚ)*y) := by
  unfold wr
  push_cast
  field_simp

variable {x y u v M d t : ℕ}

/-- Matching one slope modulo M fixes the sign at every prime.
The two norm conditions force the second digits to agree as well. -/
theorem lift_slope (ht : t ∣ M) (ho : M.Coprime 2) (hc : M.Coprime (y*u))
    (h₁ : M*t ∣ x^2+y^2) (h₂ : M*t ∣ u^2+v^2) (hs : x*v ≡ y*u [MOD M]) :
    (↑(M*t) : ℤ) ∣ wr x y u v := by
  have hsq : (x*v)^2 ≡ (y*u)^2 [MOD M*t] := by
    have a := (Nat.modEq_zero_iff_dvd.mpr h₁).mul_right (v^2)
    have b := (Nat.modEq_zero_iff_dvd.mpr h₂).mul_right (y^2)
    rw [zero_mul,add_mul,← mul_pow,← mul_pow] at a b
    rw [mul_comm u y,mul_comm v y] at b
    exact Nat.ModEq.add_right_cancel' _ (a.trans b.symm)
  have hsum : M.Coprime (x*v+y*u) := by
    apply Nat.coprime_of_dvd
    intro p hp hd hz
    have he := hs.add (Nat.ModEq.refl (n := M) (y*u))
    rw [← two_mul] at he
    have hh := ((ho.mul_right hc).of_dvd_left hd).gcd_eq_one
    rw [Nat.gcd_eq_left ((he.dvd_iff hd).mp hz)] at hh
    exact hp.ne_one hh
  have hcop := hsum.mul_left (hsum.of_dvd_left ht)
  have he : x*v ≡ y*u [MOD M*t] := by
    apply Nat.ModEq.cancel_right_of_coprime hcop.gcd_eq_one
    rw [show x*v*(x*v+y*u) = (x*v)^2 + x*v*(y*u) by ring,
      show y*u*(x*v+y*u) = (y*u)^2 + x*v*(y*u) by ring]
    exact hsq.add (Nat.ModEq.refl _)
  simpa [wr] using Nat.modEq_iff_dvd.mp he.symm

/-- The nonparallel case gives a separation in logarithmic derivatives. -/
theorem separation (hx : 0 < x) (hy : 0 < y)
    (hd : (↑(M*t) : ℤ) ∣ wr x y u v) (hne : wr x y u v ≠ 0) :
    (↑(M*t) : ℚ)/((x:ℚ)*y) ≤ |(v:ℚ)/y - (u:ℚ)/x| := by
  rw [log_derivative hx hy, abs_div, abs_of_pos (by positivity : 0 < (x:ℚ)*y)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Int.le_abs_of_dvd hne hd

theorem pair_height {ι : Type*} {s : Finset ι} {n : ι → ℕ} {a q V : ℕ}
    (hM : 0 < M) (hV : 0 < V) (hx : 0 < x) (hy : 0 < y) (hq : 0 < q)
    (hm : M = d*t) (hc : M.Coprime q) (hv : M.Coprime V) (ho : M.Coprime 2)
    (hn : ∀ i ∈ s, n i ∣ V)
    (he : (a:ℚ)/((d*q:ℕ):ℚ) =
      1/((M*x:ℕ):ℚ)^2 + 1/((M*y:ℕ):ℚ)^2 + ∑ i ∈ s, 1/(n i:ℚ)^2)
    (hu : M.Coprime (y*u)) (href : M*t ∣ u^2+v^2) (hs : x*v ≡ y*u [MOD M]) :
    (↑(M*t) : ℤ) ∣ wr x y u v ∧
      (wr x y u v = 0 ∨ (↑(M*t) : ℚ)/((x:ℚ)*y) ≤ |(v:ℚ)/y - (u:ℚ)/x|) := by
  have hd := OMA.FirstCut.pair hM hV hx hy hq hm hc hv hn he
  have h := lift_slope (show t ∣ M from hm ▸ dvd_mul_left _ _) ho hu hd href hs
  exact ⟨h, or_iff_not_imp_left.mpr (separation hx hy h)⟩

/-- A single vector also has a first-order obstruction. The affine
forms have coefficients r and b, and specialize at P. If every
Wronskian in a row vanishes modulo P then the constant norm already
vanishes modulo P², provided that row starts with a unit. -/
theorem row_obstruction {ι : Type*} {s : Finset ι} {i : ι} {r b : ι → ℕ}
    {P : ℕ} (hu : P.Coprime (r i))
    (hz : P^2 ∣ value s (fun j => r j + P*b j))
    (hw : ∀ j ∈ s, (P:ℤ) ∣ wr (r i) (r j) (b i) (b j)) :
    P^2 ∣ value s r := by
  have hco : (P^2).Coprime ((r i + P*b i)^2) := by
    apply Nat.Coprime.pow
    rw [Nat.coprime_add_mul_left_right]
    exact hu
  apply hco.dvd_of_dvd_mul_left
  have he : (r i + P*b i)^2 * value s r ≡ (r i)^2 *
      value s (fun j => r j + P*b j) [MOD P^2] := by
    unfold value
    rw [mul_sum,mul_sum]
    apply Nat.ModEq.sum
    intro j hj
    rw [← mul_pow,← mul_pow]
    apply Nat.ModEq.pow
    rw [Nat.modEq_iff_dvd]
    obtain ⟨w,he⟩ := hw j hj
    refine ⟨w,?_⟩
    unfold wr at he
    push_cast
    linear_combination (P:ℤ)*he
  exact (he.dvd_iff (dvd_refl _)).mpr (dvd_mul_of_dvd_right hz _)

theorem nonzero_row {ι : Type*} {s : Finset ι} {i : ι} {r b : ι → ℕ}
    {P : ℕ} (hu : P.Coprime (r i))
    (hz : P^2 ∣ value s (fun j => r j + P*b j))
    (hpos : 0 < value s r) (hsmall : value s r < P^2) :
    ∃ j ∈ s, ¬ (P:ℤ) ∣ wr (r i) (r j) (b i) (b j) := by
  by_contra! h
  exact hsmall.not_ge (Nat.le_of_dvd hpos (row_obstruction hu hz h))

end SqWronskian
