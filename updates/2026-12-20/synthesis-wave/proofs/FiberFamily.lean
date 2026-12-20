import GreedyDebt

/-! # Size of the fiber over a terminal record

The weighted mask estimate is used for the upper bound. The lower
family varies an earlier divisor while keeping the denominator and
terminal pair fixed.
-/

namespace OMA.FiberFamily

open Finset

/-- A root that can use at most k out of the tagged prime occurrences. -/
theorem masks {ι : Type*} (s : Finset ι) (k : ℕ) {z : ℝ}
    (hz : 0 < z) (hz' : z ≤ 1) :
    ((s.powerset.filter fun t => t.card ≤ k).card : ℝ) * z^k ≤ (1+z)^s.card := by
  let f := s.powerset.filter fun t => t.card ≤ k
  calc
    _ = ∑ _t ∈ f, z^k := by simp [f]
    _ ≤ ∑ t ∈ f, z^t.card :=
      sum_le_sum fun t ht => pow_le_pow_of_le_one hz.le hz' (mem_filter.mp ht).2
    _ ≤ ∑ t ∈ s.powerset, z^t.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => by positivity
    _ = _ := by simpa [add_comm] using sum_pow_mul_eq_add_pow z (1:ℝ) s

/-- A convenient sufficient growth inequality for the backward construction. -/
theorem gap {a b : ℕ} {r : ℚ} (ha : 4 ≤ a) (hb : a^3 < b^2)
    (hc : r ≤ 2/(b:ℚ)^2) :
    1/(a:ℚ)^2+r < 1/((a:ℚ)-1)^2 ∧ 1/(a:ℚ)^2+r ≤ 2/(a:ℚ)^2 := by
  have h4 : 4 ≤ (a:ℚ) := by exact_mod_cast ha
  have h : (a:ℚ)^3 < (b:ℚ)^2 := by exact_mod_cast hb
  have h1 : 0 < (a:ℚ)-1 := by linarith
  have h2 : 0 < (a:ℚ) := by linarith
  have hu : r < 2/(a:ℚ)^3 := hc.trans_lt
    (div_lt_div_of_pos_left (by decide) (by positivity) h)
  constructor
  · apply (add_lt_add_right hu _).trans
    field_simp
    nlinarith
  · apply (add_lt_add_right hu _).le.trans
    field_simp
    linarith

theorem square_part {W m : ℕ} (hW : 0 < W) (hd : m^2 ∣ W) :
    W ∣ (W/m)^2 := by
  have hm : m ≠ 0 := fun he => by simp [he,hW.ne'] at hd
  obtain ⟨k,hk⟩ := hd
  have hq : W/m = m*k := Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero hm)
    (by rw [hk]; ring)
  rw [hq]
  exact ⟨k,by rw [hk]; ring⟩

/-- Reduce the five complementary squares by the factor 9.
The three last roots all have one factor 3. -/
theorem reduced {W m t A B : ℕ} (hW : 0 < W) (hm : m^2 ∣ W) (ht : t^2 ∣ W)
    (hA : W ∣ A^2) (hB : W ∣ B^2)
    (h9 : 9 ∣ A^2+B^2+1) :
    ∃ p : ℕ, p.Coprime (W^2) ∧ 9*p = (3*(W/m))^2+(3*(W/t))^2+(A^2+B^2+1) := by
  obtain ⟨k,hk⟩ := h9
  let p := (W/m)^2 + (W/t)^2 + k
  have he : 9*p = (3*(W/m))^2+(3*(W/t))^2+(A^2+B^2+1) := by
    rw [hk]; unfold p; ring
  refine ⟨p,?_,he⟩
  apply Nat.Coprime.pow_right
  apply Nat.coprime_of_dvd
  intro r hr hp hrW
  have hc : r ∣ 9*p := dvd_mul_of_dvd_right hp _
  rw [he, ← add_assoc] at hc
  have h₁ : r ∣ (3*(W/m))^2 := by
    rw [mul_pow]
    exact dvd_mul_of_dvd_right (hrW.trans (square_part hW hm)) _
  have h₂ : r ∣ (3*(W/t))^2 := by
    rw [mul_pow]
    exact dvd_mul_of_dvd_right (hrW.trans (square_part hW ht)) _
  exact hr.not_dvd_one ((Nat.dvd_add_right (dvd_add (dvd_add h₁ h₂)
    (dvd_add (hrW.trans hA) (hrW.trans hB)))).mp hc)

/-- The denominator and normalized final pair are constant as d varies.
Use M = 8^k and V equal to the sixth power of an integer prime to 3. -/
theorem family {M V d : ℕ} (hM : 0 < M) (hV : 0 < V) (hd : d^2 ∣ V)
    (he : 2 ∣ M) (hm : (M:ZMod 9)^2 = 1) (hv : (V:ZMod 9)^2 = 1) :
    let W := 2*M^16*V
    ∃ p : ℕ, p.Coprime (W^2) ∧
      (p:ℚ)/(W:ℚ)^2 = 1/(4:ℚ)^2 + 1/((M:ℚ)*d)^2 +
      (1/(3*(M:ℚ)^4)^2 + 1/(3*(M:ℚ)^8)^2 + 1/(3*(W:ℚ))^2) := by
  let W := 2*M^16*V
  let A := 2*M^12*V
  let B := 2*M^8*V
  have hW : 0 < W := by unfold W; positivity
  have hd0 := ne_zero_of_dvd_ne_zero hV.ne' hd
  have hd' : d ≠ 0 := by intro h; simp [h] at hd0
  have h4 : 4^2 ∣ W := by
    have ht : 2^4 ∣ M^16 := (pow_dvd_pow_of_dvd he 4).trans
      (pow_dvd_pow M (by decide : 4 ≤ 16))
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht _) _
  have ht : (M*d)^2 ∣ W := by
    rw [mul_pow]
    exact mul_dvd_mul (dvd_mul_of_dvd_right (pow_dvd_pow M (by decide : 2 ≤ 16)) _) hd
  have h9 : 9 ∣ A^2+B^2+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    unfold A B
    push_cast
    rw [show (M:ZMod 9)^12 = ((M:ZMod 9)^2)^6 by ring,
        show (M:ZMod 9)^8 = ((M:ZMod 9)^2)^4 by ring, hm]
    simp only [one_pow,mul_one,mul_pow,hv]
    decide
  obtain ⟨p,hp,hp'⟩ := reduced hW h4 ht
    (show W ∣ A^2 from ⟨2*M^8*V, by unfold W A; ring⟩)
    (show W ∣ B^2 from ⟨2*V, by unfold W B; ring⟩) h9
  refine ⟨p,hp,?_⟩
  have hq : 9*(p:ℚ) = (3*((W/4:ℕ):ℚ))^2+(3*((W/(M*d):ℕ):ℚ))^2+
      ((A:ℚ)^2+(B:ℚ)^2+1) := by exact_mod_cast hp'
  have hm4 : 4 ∣ W := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h4
  have hmt : M*d ∣ W := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans ht
  rw [Nat.cast_div hm4 (by norm_num : (4:ℚ) ≠ 0),
      Nat.cast_div hmt (by positivity : ((M*d:ℕ):ℚ) ≠ 0)] at hq
  change (p:ℚ)/(W:ℚ)^2 = _
  rw [show (p:ℚ) = (9*p:ℚ)/9 by ring,hq]
  unfold W A B
  push_cast
  field_simp
  ring

end OMA.FiberFamily
