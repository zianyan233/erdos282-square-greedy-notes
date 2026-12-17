import FormalConjectures.ErdosProblems.«282»

/-!
# Exceptional supports and pair congruences for square Egyptian fractions

For a terminating sum p/q with common root multiple L, let w i = L / n i.
The resulting certificate is q times the sum of squares of the w i equals p L².
If d divides L and all but two weights, the two exceptional weights satisfy a
quadratic congruence modulo d² / gcd(d²,q). When one weight is a unit, at most
as many residue classes as the divisor count of the modulus survive.

No upstream conjecture is used as a proof.
-/

namespace OMA.PairMod

/-- The input denominator q reduces the modulus d² by exactly gcd(d²,q). -/
def reduced (d q : ℕ) := d^2 / (d^2).gcd q

/-- Clear the common square denominator in an arbitrary finite representation. -/
theorem clear {ι : Type*} {s : Finset ι} {n : ι → ℕ} {p q L : ℕ}
    (hq : 0 < q) (hL : 0 < L) (hdiv : ∀ i ∈ s, n i ∣ L)
    (heq : (p:ℚ)/q = ∑ i ∈ s, 1/(n i:ℚ)^2) :
    q * (∑ i ∈ s, (L / n i)^2) = p * L^2 := by
  have hscale : (∑ i ∈ s, ((L / n i : ℕ):ℚ)^2) = (L:ℚ)^2 * ((p:ℚ)/q) := by
    rw [heq, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hd := hdiv i hi
    have hni : 0 < n i := Nat.pos_of_ne_zero (by intro h; rw [h,zero_dvd_iff] at hd; omega)
    rw [Nat.cast_div hd (by positivity : (n i:ℚ) ≠ 0)]
    ring
  have hcast : (q:ℚ) * (∑ i ∈ s, ((L / n i : ℕ):ℚ)^2) = p * (L:ℚ)^2 := by
    rw [hscale]
    field_simp
  exact_mod_cast hcast

/-- All weights outside t vanish modulo d after clearing the common root. -/
theorem exceptional_dvd {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    {w : ι → ℕ} {p q L d : ℕ} (ht : t ⊆ s) (hd : 0 < d) (hdL : d ∣ L)
    (heq : q * (∑ i ∈ s, (w i)^2) = p * L^2)
    (hvan : ∀ i ∈ s, i ∉ t → d ∣ w i) :
    d^2 ∣ q * (∑ i ∈ t, (w i)^2) ∧ reduced d q ∣ ∑ i ∈ t, (w i)^2 := by
  have hsmall : d^2 ∣ ∑ i ∈ s \ t, (w i)^2 := by
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨hs,ht'⟩ := Finset.mem_sdiff.mp hi
    exact pow_dvd_pow_of_dvd (hvan i hs ht') 2
  have hfull : d^2 ∣ q * (∑ i ∈ t, (w i)^2) := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right hsmall q)).mp
    rw [← mul_add, Finset.sum_sdiff ht, heq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdL 2) p
  refine ⟨hfull, ?_⟩
  have hm : q * (∑ i ∈ t, (w i)^2) ≡ q * 0 [MOD d^2] := by
    rw [mul_zero]
    exact Nat.modEq_zero_iff_dvd.mpr hfull
  exact Nat.modEq_zero_iff_dvd.mp (hm.cancel_left_div_gcd (by positivity))

/-- Two exceptional indices give a sum-of-two-squares congruence. -/
theorem pair_dvd {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {w : ι → ℕ} {p q L d : ℕ} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) (hd : 0 < d) (hdL : d ∣ L)
    (heq : q * (∑ k ∈ s, (w k)^2) = p * L^2)
    (hvan : ∀ k ∈ s, k ≠ i → k ≠ j → d ∣ w k) :
    d^2 ∣ q * ((w i)^2 + (w j)^2) ∧ reduced d q ∣ (w i)^2 + (w j)^2 := by
  have hsub : ({i,j} : Finset ι) ⊆ s := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact hi
    · exact hj
  have h := exceptional_dvd hsub hd hdL heq (by
    intro k hk hne'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne'
    exact hvan k hk hne'.1 hne'.2)
  simpa [hne] using h

/-- Representatives for square roots of −1 modulo m. -/
def roots (m : ℕ) := (Finset.range m).filter (fun z => m ∣ z^2 + 1)

/-- If y is a unit, x/y reduces a two-term congruence to a square root of −1. -/
theorem unit_ratio {x y m : ℕ} (hm : 0 < m) (hy : y.Coprime m) (h : m ∣ x^2+y^2) :
    ∃ z ∈ roots m, x ≡ z*y [MOD m] := by
  let : NeZero m := ⟨hm.ne'⟩
  let u := ZMod.unitOfCoprime y hy
  let z : ZMod m := x * (↑u⁻¹ : ZMod m)
  have hz : z*(y:ZMod m) = x := by
    change (x:ZMod m) * (↑u⁻¹ : ZMod m) * ↑u = _
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hsq : (x:ZMod m)^2 + (y:ZMod m)^2 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr h
  have hs : z^2 + 1 = 0 := by
    apply ((u.isUnit).pow 2).mul_left_cancel
    change (y:ZMod m)^2 * (z^2+1) = (y:ZMod m)^2 * 0
    rw [mul_add, mul_one, mul_zero, mul_comm _ (z^2), ← mul_pow, hz, hsq]
  refine ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt z), ?_⟩, ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff]
    simpa using hs
  · rw [← ZMod.natCast_eq_natCast_iff]
    simpa using hz.symm

/-- A root of −1 rules out a multiple of four as modulus. -/
theorem four_not_dvd {m z : ℕ} (hz : m ∣ z^2+1) : ¬ 4 ∣ m := by
  intro hd
  have h := hd.trans hz
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod] at h
  have hlt := Nat.mod_lt z (show 0 < 4 by decide)
  interval_cases z % 4 <;> norm_num at h

/-- Each root x determines complementary coprime parts a,b of m. Relative to
a fixed reference root z, x is −z modulo a and z modulo b. -/
theorem root_split {m x z : ℕ} (hm : 0 < m) (hx : m ∣ x^2+1) (hz : m ∣ z^2+1) :
    (m.gcd (x+z)).Coprime (m / m.gcd (x+z)) ∧ x ≡ z [MOD m / m.gcd (x+z)] := by
  have hs : x^2 ≡ z^2 [MOD m] := Nat.ModEq.add_right_cancel' 1
    ((Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hz).symm)
  have hmul : (x+z)*x ≡ (x+z)*z [MOD m] := by
    rw [show (x+z)*x = x^2+x*z by ring, show (x+z)*z = z^2+x*z by ring]
    exact hs.add_right _
  have hb := hmul.cancel_left_div_gcd hm
  refine ⟨?_,hb⟩
  apply Nat.coprime_of_dvd
  intro p hp hpa hpb
  have hpm := hpa.trans (Nat.gcd_dvd_left m (x+z))
  have hpzz : p ∣ z+z := ((hb.of_dvd hpb).add_right z).dvd_iff (dvd_refl _) |>.mp
    (hpa.trans (Nat.gcd_dvd_right _ _))
  rw [← two_mul] at hpzz
  rcases hp.dvd_mul.mp hpzz with hp2|hpz
  · have hptwo : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    have hp4 := Nat.mul_dvd_mul hpa hpb
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), hptwo] at hp4
    exact four_not_dvd hz hp4
  · exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow hpz two_ne_zero)).mp (hpm.trans hz))

/-- Mapping x to gcd(m,x+z) injects the roots into the divisors of m.
This uniform bound is enough for the usual subpower divisor-count estimate. -/
theorem roots_card_le (m : ℕ) (hm : 0 < m) : (roots m).card ≤ m.divisors.card := by
  rcases (roots m).eq_empty_or_nonempty with h|⟨z,hz⟩
  · simp [h]
  have hzr := (Finset.mem_filter.mp hz).2
  apply Finset.card_le_card_of_injOn (fun x => m.gcd (x+z))
  · intro x _
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hm.ne'⟩
  intro x hx y hy heq
  change m.gcd (x+z) = m.gcd (y+z) at heq
  obtain ⟨hxl,hxr⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyl,hyr⟩ := Finset.mem_filter.mp hy
  obtain ⟨hcop,hx'⟩ := root_split hm hxr hzr
  have hy' := (root_split hm hyr hzr).2
  rw [← heq] at hy'
  have ha : x ≡ y [MOD m.gcd (x+z)] := by
    apply Nat.ModEq.add_right_cancel' z
    apply (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right _ _)).trans
    apply Nat.ModEq.symm
    rw [heq]
    exact Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hxy := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨ha,hx'.trans hy'.symm⟩
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hxy
  exact hxy.eq_of_lt_of_lt (Finset.mem_range.mp hxl) (Finset.mem_range.mp hyl)

/-- The form needed for simple pair labels in an LCM. Write L=d V, n_i=d a
and n_j=d b, with d coprime to V. Division by d is exact in the two selected
roots. The final congruence involves only a and b and the reduced modulus. -/
theorem pair_label {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {n : ι → ℕ} {p q L d V a b : ℕ} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) (hd : 0 < d)
    (hL : 0 < L) (hq : 0 < q) (hLV : L = d*V) (hc : d.Coprime V)
    (hni : n i = d*a) (hnj : n j = d*b) (hdiv : ∀ k ∈ s, n k ∣ L)
    (heq : (p:ℚ)/q = ∑ k ∈ s, 1/(n k:ℚ)^2)
    (hvan : ∀ k ∈ s, k ≠ i → k ≠ j → d ∣ L / n k) :
    reduced d q ∣ a^2 + b^2 := by
  have hclear := clear hq hL hdiv heq
  have hpair := (pair_dvd (w := fun k => L / n k) hi hj hne hd ⟨V,hLV⟩ hclear hvan).2
  have hia : (L / n i)*a = V := by
    apply Nat.mul_left_cancel hd
    calc
      _ = L / n i * n i := by rw [hni]; ring
      _ = L := Nat.div_mul_cancel (hdiv i hi)
      _ = _ := hLV
  have hjb : (L / n j)*b = V := by
    apply Nat.mul_left_cancel hd
    calc
      _ = L / n j * n j := by rw [hnj]; ring
      _ = L := Nat.div_mul_cancel (hdiv j hj)
      _ = _ := hLV
  have hcop : (reduced d q).Coprime (V^2) :=
    Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) (hc.pow 2 2)
  apply hcop.dvd_of_dvd_mul_left
  have cross : V^2 * (a^2+b^2) = ((L/n i)^2+(L/n j)^2)*(a*b)^2 := by
    calc
      _ = ((L/n j)*b)^2 * a^2 + ((L/n i)*a)^2 * b^2 := by rw [hia,hjb]; ring
      _ = _ := by ring
  rw [cross]
  exact dvd_mul_of_dvd_left hpair _

/-- A linear unit coefficient and a unit right side still allow at most
τ(m) classes of a free factor Z modulo m. -/
theorem pivot_card_le {m a b : ℕ} (hm : 0 < m) (ha : a.Coprime m) (hb : b.Coprime m) :
    ((Finset.range m).filter (fun Z => m ∣ (a*Z)^2+b^2)).card ≤ m.divisors.card := by
  let t := (Finset.range m).filter (fun Z => m ∣ (a*Z)^2+b^2)
  have hget : ∀ x ∈ t, ∃ z ∈ roots m, a*x ≡ z*b [MOD m] :=
    fun _ hx => unit_ratio hm hb (Finset.mem_filter.mp hx).2
  choose! f hf hmod using hget
  apply le_trans _ (roots_card_le m hm)
  apply Finset.card_le_card_of_injOn f (fun x hx => hf x hx)
  intro x hx y hy hxy
  have h := hmod x hx
  rw [hxy] at h
  have heq := (h.trans (hmod y hy).symm).cancel_left_of_coprime ha.symm.gcd_eq_one
  exact heq.eq_of_lt_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
    (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)

/-- Pairwise coprime positive moduli combine without loss. -/
theorem product_dvd {ι : Type*} {s : Finset ι} {m : ι → ℕ} {x : ℕ}
    (hc : (s : Set ι).Pairwise (fun i j => (m i).Coprime (m j)))
    (h : ∀ i ∈ s, m i ∣ x) : (∏ i ∈ s, m i) ∣ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hsub : ∀ j ∈ s, j ∈ insert i s := fun _ hj => Finset.mem_insert_of_mem hj
    have hmem := Finset.mem_insert_self i s
    have hcop : (m i).Coprime (∏ j ∈ s, m j) := by
      apply Nat.Coprime.prod_right
      intro j hj
      exact hc hmem (hsub j hj) (fun he => hi (he.symm ▸ hj))
    apply hcop.mul_dvd_of_dvd_of_dvd (h _ hmem)
    apply ih _ (fun j hj => h _ (hsub j hj))
    exact fun _ hj _ hk hne => hc (hsub _ hj) (hsub _ hk) hne

/-- A simultaneous system of unit-coefficient pair congruences has at most
τ(M) solutions modulo the full product M. The proof uses CRT once for each
coefficient and a single injection into the divisors of M. -/
theorem simultaneous_card_le {ι : Type*} (s : Finset ι) (m a b : ι → ℕ)
    (hm : ∀ i ∈ s, 0 < m i)
    (hc : (s : Set ι).Pairwise (fun i j => (m i).Coprime (m j)))
    (ha : ∀ i ∈ s, (a i).Coprime (m i)) (hb : ∀ i ∈ s, (b i).Coprime (m i)) :
    let M := ∏ i ∈ s, m i
    ((Finset.range M).filter (fun Z => ∀ i ∈ s, m i ∣ (a i*Z)^2+(b i)^2)).card ≤
      M.divisors.card := by
  classical
  intro M
  have hM : 0 < M := Finset.prod_pos hm
  have hm' : ∀ i ∈ s, m i ≠ 0 := fun i hi => (hm i hi).ne'
  obtain ⟨A,hA⟩ := Nat.chineseRemainderOfFinset a m s hm' hc
  obtain ⟨B,hB⟩ := Nat.chineseRemainderOfFinset b m s hm' hc
  have hAc : A.Coprime M := Nat.Coprime.prod_right fun i hi =>
    Nat.coprime_iff_gcd_eq_one.mpr ((hA i hi).gcd_eq.trans (ha i hi).gcd_eq_one)
  have hBc : B.Coprime M := Nat.Coprime.prod_right fun i hi =>
    Nat.coprime_iff_gcd_eq_one.mpr ((hB i hi).gcd_eq.trans (hb i hi).gcd_eq_one)
  apply le_trans _ (pivot_card_le hM hAc hBc)
  apply Finset.card_le_card
  intro Z hZ
  obtain ⟨hZ0,hcond⟩ := Finset.mem_filter.mp hZ
  refine Finset.mem_filter.mpr ⟨hZ0, product_dvd hc ?_⟩
  intro i hi
  have hres := (((hA i hi).mul_right Z).pow 2).add ((hB i hi).pow 2)
  exact (hres.dvd_iff (dvd_refl _)).mpr (hcond i hi)

end OMA.PairMod
