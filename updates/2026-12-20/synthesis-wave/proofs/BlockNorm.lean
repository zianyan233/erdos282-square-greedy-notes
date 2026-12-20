import SlopePacking

/-!
# Two blocks of a finite reciprocal-square expansion

Fix the ratios inside each block. Both blocks carry a common factor M.
The rest of the expansion, its denominator and even its length may vary.
The resulting bound counts distinct primitive pairs of block multipliers.
-/

namespace OMA.BlockNorm

open Finset

variable {ι κ : Type*} {s : Finset ι} {t : Finset κ}
  {a : ι → ℕ} {b : κ → ℕ} {U M V x y p q X Y : ℕ}

/-- Integer complementary squares on a block. -/
def coeff (s : Finset ι) (a : ι → ℕ) (U : ℕ) := ∑ i ∈ s, (U / a i)^2

theorem scaled {k z L : ℕ} (hL : 0 < L) (he : L = k*U*z)
    (hd : ∀ i ∈ s, a i ∣ U) :
    (L:ℚ)^2 * (∑ i ∈ s, 1/((k*a i:ℕ):ℚ)^2) = ((coeff s a U * z^2:ℕ):ℚ) := by
  unfold coeff
  rw [mul_sum, sum_mul, Nat.cast_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hm : L = k*a i*(U/a i*z) := by
    rw [he, ← mul_assoc (k*a i), mul_assoc k (a i) (U/a i),
      Nat.mul_div_cancel' (hd i hi)]
  have hne : k*a i ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hm
    exact hL.ne' hm
  have hne' : ((k*a i:ℕ):ℚ) ≠ 0 := by exact_mod_cast hne
  rw [hm, Nat.cast_mul (k*a i), mul_pow, mul_assoc, mul_comm _ (1 / _),
    ← mul_assoc, mul_one_div, div_self (pow_ne_zero 2 hne'), one_mul, ← Nat.cast_pow, mul_pow]

/-- The variable outer sum only needs to clear at U*V with V prime to M.
This allows primes of M to occur below the joint maximum outside the blocks. -/
theorem norm {τ : Type*} {r : Finset τ} {n : τ → ℕ}
    (hq : 0 < q) (hU : 0 < U) (hM : 0 < M) (hV : 0 < V)
    (hx : 0 < x) (hy : 0 < y) (hc : M.Coprime q) (hv : M.Coprime V)
    (ha : ∀ i ∈ s, a i ∣ U) (hb : ∀ j ∈ t, b j ∣ U)
    (hd : ∀ k ∈ r, n k ∣ U*V)
    (heq : (p:ℚ)/q = (∑ i ∈ s, 1/((M*y*a i:ℕ):ℚ)^2) +
      (∑ j ∈ t, 1/((M*x*b j:ℕ):ℚ)^2) + ∑ k ∈ r, 1/(n k:ℚ)^2) :
    M^2 ∣ coeff s a U * x^2 + coeff t b U * y^2 := by
  let L := M*U*V*x*y
  have hL : 0 < L := by unfold L; positivity
  have h₁ := scaled hL (show L = M*y*U*(x*V) by unfold L; ring) ha
  have h₂ := scaled hL (show L = M*x*U*(y*V) by unfold L; ring) hb
  have h₃ := scaled hL (show L = 1*(U*V)*(M*x*y) by unfold L; ring) hd
  simp only [one_mul] at h₃
  have he : p*L^2 = q*(coeff s a U * (x*V)^2 + coeff t b U * (y*V)^2 +
      coeff r n (U*V) * (M*x*y)^2) := by
    have hh := congrArg (fun z : ℚ => (L:ℚ)^2*z) heq
    rw [mul_add, mul_add, h₁, h₂, h₃, ← mul_div_assoc,
      div_eq_iff (show (q:ℚ) ≠ 0 by positivity), mul_comm _ (p:ℚ), mul_comm _ (q:ℚ)] at hh
    exact_mod_cast hh
  have hp : M^2 ∣ p*L^2 :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (show M ∣ L from
      ⟨U*V*x*y, by unfold L; ring⟩) 2) _
  rw [he] at hp
  have hcut := (hc.pow_left 2).dvd_of_dvd_mul_left hp
  have hr : M^2 ∣ coeff r n (U*V) * (M*x*y)^2 :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (show M ∣ M*x*y from
      ⟨x*y, mul_assoc ..⟩) 2) _
  have ht := (Nat.dvd_add_left hr).mp hcut
  rw [mul_pow, mul_pow y, ← mul_assoc, ← mul_assoc, ← add_mul] at ht
  exact (hv.pow 2 2).dvd_of_dvd_mul_right ht

/-- Test membership without storing a common exterior word. The existential
data can be different for every multiplier pair. -/
def Possible (s : Finset ι) (a : ι → ℕ) (t : Finset κ) (b : κ → ℕ)
    (U M x y : ℕ) : Prop :=
  ∃ (p q V m : ℕ) (n : ℕ → ℕ), 0 < q ∧ 0 < V ∧ M.Coprime q ∧ M.Coprime V ∧
    (∀ k ∈ range m, n k ∣ U*V) ∧
    (p:ℚ)/q = (∑ i ∈ s, 1/((M*y*a i:ℕ):ℚ)^2) +
      (∑ j ∈ t, 1/((M*x*b j:ℕ):ℚ)^2) + ∑ k ∈ range m, 1/(n k:ℚ)^2

/-- Uniform finite count for expansions of any length. -/
theorem count (w : Finset (ℕ × ℕ)) (hU : 0 < U) (hM : 0 < M) (ho : M.Coprime 2)
    (hY : 0 < Y) (ha : ∀ i ∈ s, a i ∣ U) (hb : ∀ j ∈ t, b j ∣ U)
    (hc : M.Coprime (coeff s a U))
    (hw : ∀ z ∈ w, 0 < z.1 ∧ z.1 ≤ X ∧ Y ≤ z.2 ∧ z.2 ≤ 2*Y ∧
      z.1.Coprime z.2 ∧ M.Coprime z.1 ∧ M.Coprime z.2 ∧ Possible s a t b U M z.1 z.2) :
    w.card ≤ 2^M.primeFactors.card * (4*X*Y/M^2+1) := by
  apply SlopePacking.count (B := coeff t b U) w hM ho hY hc
  intro z hz
  obtain ⟨hx,hx',hy,hy',hc',hxM,hyM,p,q,V,m,n,hq,hV,hqM,hv,hd,he⟩ := hw z hz
  exact ⟨hx,hx',hy,hy',hc',hxM,hyM,norm hq hU hM hV hx (hY.trans_le hy) hqM hv ha hb hd he⟩

end OMA.BlockNorm
