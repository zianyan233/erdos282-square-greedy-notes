import DebtOverlap

/-! # A stronger two-root residue test

Combine the overlap constraints with the residue bound of
`refs/lab-D/r2/Gate.lean`. The argument accepts any common divisor D
of both historical gcds which is coprime to the new quotient. In
particular the full solitary debt D₂ always qualifies.
-/

namespace OMA.DebtGate
open OMA.InertDebt OMA.DebtOverlap Finset

/-- Arithmetic form of the strengthened gate. The least positive residue
estimate follows `Gate.lower_cost` in the supplied lab-D workspace. -/
theorem gate {D T g j u v a : ℕ} (hg : 0 < g) (hu : 0 < u) (hv : 0 < v)
    (hT : 0 < T) (hDg : D ∣ g) (hDj : D ∣ j) (hDv : D.Coprime v)
    (hTv : T.Coprime v) (hH : g*u = j*T) (ha : u^2 + T^2 = a*v^2) :
    (D*T)^2 ∣ g^2 * (u^2).gcd a ∧
      D^2 * (v^2 - u^2 % v^2) ≤ g^2 * (u^2).gcd a := by
  have h₁ : (D*T)^2 ∣ g^2*u^2 := by
    rw [← mul_pow, hH]
    exact pow_dvd_pow_of_dvd (mul_dvd_mul hDj (dvd_refl _)) 2
  have h₂ : (D*T)^2 ∣ g^2*T^2 := by
    rw [← mul_pow]
    exact pow_dvd_pow_of_dvd (mul_dvd_mul hDg (dvd_refl _)) 2
  have h₃ : (D*T)^2 ∣ g^2*a := by
    apply ((hDv.mul_left hTv).pow 2 2).dvd_of_dvd_mul_right
    rw [mul_assoc, ← ha, mul_add]
    exact dvd_add h₁ h₂
  have hd : (D*T)^2 ∣ g^2 * (u^2).gcd a := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd h₁ h₃
  have ht := pow_pos hT 2
  have hdiv : u^2 / v^2 < a := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
  have hmul := Nat.mul_le_mul_left (v^2) (show u^2 / v^2 + 1 ≤ a from hdiv)
  rw [mul_add, mul_one, mul_comm (v^2) a] at hmul
  have hmod := Nat.mod_add_div (u^2) (v^2)
  have hres : v^2 - u^2 % v^2 ≤ T^2 := by omega
  have hpos := Nat.gcd_pos_of_pos_left a (pow_pos hu 2)
  refine ⟨hd, le_trans (Nat.mul_le_mul_left _ hres) ?_⟩
  rw [← mul_pow]
  exact Nat.le_of_dvd (Nat.mul_pos (pow_pos hg 2) hpos) hd

theorem scale_one {H N g u v : ℕ} (hg : 0 < g) (hv : 0 < v)
    (hN : N = g*v) (hH : H = g*u) :
    (H:ℚ)^2 * (1/(N:ℚ)^2) * v^2 = u^2 := by
  rw [hN,hH]
  push_cast
  field_simp

/-- No minimality condition on H. The existential a is uniquely determined
by the scaled incoming remainder. -/
theorem terminal {ι : Type*} [DecidableEq ι] {s : Finset ι} {n : ι → ℕ}
    {i j : ι} {P q H : ℕ} (hij : i ≠ j) (hdisj : Disjoint s {i,j})
    (hq : q ≠ 0) (hH : H ≠ 0) (hqH : q ∣ H^2) (hs : s.lcm n ∣ H)
    (hn : ∀ h ∈ s ∪ {i,j}, n h ≠ 0)
    (heq : (P:ℚ)/q = ∑ h ∈ s ∪ {i,j}, 1/(n h:ℚ)^2) :
    let D := D₂ q s n
    let g := (n i).gcd H
    let u := H / g
    let v := n i / g
    let T := H / (n j).gcd H
    ∃ a : ℕ, (H:ℚ)^2 * (1/(n i:ℚ)^2 + 1/(n j:ℚ)^2) = a ∧
      (D*T)^2 ∣ g^2 * (u^2).gcd a ∧
      D^2 * (v^2 - u^2 % v^2) ≤ g^2 * (u^2).gcd a := by
  obtain ⟨v,u,T,hv,hN,hK,hu,hT,hdiv,hsplit,_,hD,_⟩ :=
    joint hij hdisj hq hH hqH hs hn heq
  let g := (n i).gcd H
  let k := (n j).gcd H
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hH)
  have hk : 0 < k := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hH)
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hu; contradiction)
  have hT0 : 0 < T := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hT; contradiction)
  have hTv : T.Coprime v := by
    apply Nat.Coprime.symm
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_of_mul_eq_mul_left hk
    rw [mul_one, ← Nat.gcd_mul_left]
    exact congrArg₂ Nat.gcd hK.symm hT.symm
  have hDg := hD.trans (Nat.gcd_dvd_left _ _)
  have hDk := hD.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨a, ha⟩ := hdiv
  rw [mul_comm (v^2) a] at ha
  have hgate := gate hg hu0 hv hT0 hDg hDk (coprime_debt _ _ _ _ hsplit)
    hTv (hu.symm.trans hT) ha
  have hv' : n i / g = v := Nat.div_eq_of_eq_mul_right hg hN
  have hu' : H / g = u := Nat.div_eq_of_eq_mul_right hg hu
  have hT' : H / k = T := Nat.div_eq_of_eq_mul_right hk hT
  change ∃ a : ℕ, _ ∧ (D₂ q s n * (H / k))^2 ∣ g^2 * ((H / g)^2).gcd a ∧
      D₂ q s n ^ 2 * ((n i / g)^2 - (H / g)^2 % (n i / g)^2) ≤ g^2 * ((H / g)^2).gcd a
  rw [hv', hu', hT']
  refine ⟨a, ?_, hgate⟩
  apply mul_right_cancel₀ (show (v:ℚ)^2 ≠ 0 by positivity)
  rw [mul_add, add_mul, scale_one hg hv hN hu, scale_one hk hv hK hT]
  exact_mod_cast ha

end OMA.DebtGate
