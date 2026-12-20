import FinalFive

/-!
# Three roots remaining

Separate old solitary powers missed by the first root from newly raised
inert powers, and charge the latter three times even after removing the
last pair's common split quotient.
-/

namespace OMA.TripleDebt
open Finset OMA.InertDebt

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {n : ι → ℕ}
    {x i j : ι} {p q H g u v T G J : ℕ}

/-- No effect on the count at an old maximum that the new root misses. -/
theorem missed (hn : ∀ k ∈ insert x s, n k ≠ 0)
    (hx : (n x).factorization p < level s n p) :
    level (insert x s) n p = level s n p ∧
      count (insert x s) n p = count s n p := by
  have hs : ∀ k ∈ s, n k ≠ 0 := fun _ hk => hn _ (mem_insert_of_mem hk)
  have hl : level (insert x s) n p = level s n p := by
    unfold level at *
    rw [factorization_lcm hs p] at hx
    rw [factorization_lcm hn, sup_insert, sup_of_le_right hx.le, factorization_lcm hs]
  refine ⟨hl, ?_⟩
  unfold count copies
  rw [hl,filter_insert,if_neg (not_le.mpr hx)]

/-- The portion of D not removed by gcd with X still divides the new
solitary product, including the case of a submaximal occurrence. -/
theorem carry (q : ℕ) (hn : ∀ k ∈ insert x s, n k ≠ 0) :
    D₂ q s n / (D₂ q s n).gcd (n x) ∣ D₂ q (insert x s) n := by
  have hD : D₂ q s n ≠ 0 := debt_ne _ _ _ _
  have hX := hn x (mem_insert_self ..)
  have hd := Nat.gcd_dvd_left (D₂ q s n) (n x)
  have hz : D₂ q s n / (D₂ q s n).gcd (n x) ≠ 0 :=
    fun h => hD (by simpa [h] using (Nat.mul_div_cancel' hd).symm)
  apply (Nat.factorization_prime_le_iff_dvd hz (debt_ne _ _ _ _)).mp
  intro p hp
  rw [Nat.factorization_div hd, Nat.factorization_gcd hD hX, Finsupp.tsub_apply,
    Finsupp.inf_apply, debt_exp _ _ _ _ hp, debt_exp _ _ _ _ hp]
  by_cases hm : (n x).factorization p < level s n p
  · obtain ⟨hl,hc⟩ := missed hn hm
    rw [hl,hc]
    exact Nat.sub_le _ _
  split_ifs <;> omega

/-- A prime of v is raised strictly above the original clearing root. -/
theorem excess {X : ℕ} (hH : H ≠ 0) (hX : X ≠ 0)
    (h₁ : H = g*u) (h₂ : X = g*v) (hc : u.Coprime v)
    (hp : p.Prime) (hd : p ∣ v) :
    X.factorization p = H.factorization p + v.factorization p ∧
    H.factorization p < X.factorization p := by
  have hg : g ≠ 0 := fun h => hH (by rw [h₁,h,zero_mul])
  have hu : u ≠ 0 := fun h => hH (by rw [h₁,h,mul_zero])
  have hv : v ≠ 0 := fun h => hX (by rw [h₂,h,mul_zero])
  have hn : ¬ p ∣ u := fun h => hp.not_dvd_one (hc ▸ Nat.dvd_gcd h hd)
  have hpos := (hp.dvd_iff_one_le_factorization hv).mp hd
  rw [h₁,h₂,Nat.factorization_mul hg hu,Nat.factorization_mul hg hv,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn]
  omega

/-- T is any inert part of v coprime to the input denominator.
At its primes the new debt contains the entire exponent of X. -/
theorem raised (hn : ∀ k ∈ insert x s, n k ≠ 0) (hH : H ≠ 0) (hl : s.lcm n ∣ H)
    (h₁ : H = g*u) (h₂ : n x = g*v) (hc : u.Coprime v)
    (hT : T ∣ v) (hin : ∀ p : ℕ, p.Prime → p ∣ T → p%4 = 3 ∧ ¬ p ∣ q)
    (hp : p.Prime) (hd : p ∣ T) :
    H.factorization p + T.factorization p ≤ (n x).factorization p ∧
      (n x).factorization p ≤ (D₂ q (insert x s) n).factorization p := by
  have hX := hn x (mem_insert_self ..)
  have hv : v ≠ 0 := fun h => hX (by rw [h₂,h,mul_zero])
  have ht := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hv hT) hv).mpr hT p
  obtain ⟨hval,hlt⟩ := excess hH hX h₁ h₂ hc hp (hd.trans hT)
  have hs : ∀ k ∈ s, n k ≠ 0 := fun _ hk => hn _ (mem_insert_of_mem hk)
  have hh : level s n p ≤ H.factorization p :=
    (Nat.factorization_le_iff_dvd (lcm_ne_zero_iff.mpr hs) hH).mpr hl p
  obtain ⟨h3,hpq⟩ := hin p hp hd
  have hd' := (reset_debt hn (hh.trans_lt hlt) hp h3 hpq).1
  exact ⟨by omega,(hp.pow_dvd_iff_le_factorization (debt_ne _ _ _ _)).mp hd'⟩

/-- Both old and newly acquired powers pass to BOTH remaining roots. -/
theorem combined (hn : ∀ k ∈ insert x s, n k ≠ 0) (hH : H ≠ 0) (hl : s.lcm n ∣ H)
    (h₁ : H = g*u) (h₂ : n x = g*v) (hc : u.Coprime v)
    (hT : T ∣ v) (hin : ∀ p : ℕ, p.Prime → p ∣ T → p%4 = 3 ∧ ¬ p ∣ q) :
    D₂ q s n / (D₂ q s n).gcd (n x) * T ∣ D₂ q (insert x s) n := by
  have hX := hn x (mem_insert_self ..)
  have hv : v ≠ 0 := fun h => hX (by rw [h₂,h,mul_zero])
  have ht := ne_zero_of_dvd_ne_zero hv hT
  have hD : D₂ q s n ≠ 0 := debt_ne _ _ _ _
  have hr := carry q hn
  have hR := ne_zero_of_dvd_ne_zero (debt_ne _ _ _ _) hr
  apply (Nat.factorization_prime_le_iff_dvd (mul_ne_zero hR ht) (debt_ne _ _ _ _)).mp
  intro p hp
  rw [Nat.factorization_mul hR ht,Finsupp.add_apply]
  by_cases hd : p ∣ T
  · obtain ⟨ha,hb⟩ := raised hn hH hl h₁ h₂ hc hT hin hp hd
    have hs : ∀ k ∈ s, n k ≠ 0 := fun _ hk => hn _ (mem_insert_of_mem hk)
    have hh : level s n p ≤ H.factorization p :=
      (Nat.factorization_le_iff_dvd (lcm_ne_zero_iff.mpr hs) hH).mpr hl p
    apply le_trans _ (ha.trans hb)
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
      debt_exp _ _ _ _ hp]
    split_ifs <;> omega
  rw [Nat.factorization_eq_zero_of_not_dvd hd,add_zero]
  exact (Nat.factorization_le_iff_dvd hR (debt_ne _ _ _ _)).mpr hr p

/-- Old obligations and the new excess have additive exponent costs. -/
theorem cubic (hn : ∀ k ∈ insert x s, n k ≠ 0) (hH : H ≠ 0) (hl : s.lcm n ∣ H)
    (h₁ : H = g*u) (h₂ : n x = g*v) (hc : u.Coprime v)
    (hT : T ∣ v) (hin : ∀ p : ℕ, p.Prime → p ∣ T → p%4 = 3 ∧ ¬ p ∣ q)
    (hG : G ≠ 0) (hJ : J ≠ 0)
    (hpaid : D₂ q (insert x s) n ∣ G.gcd J)
    (hold : D₂ q s n ^ 2 * D₁ q s n ∣ n x * G * J) :
    D₂ q s n ^ 2 * D₁ q s n * T^3 ∣ n x * G * J := by
  have hX := hn x (mem_insert_self ..)
  have hv : v ≠ 0 := fun h => hX (by rw [h₂,h,mul_zero])
  have ht := ne_zero_of_dvd_ne_zero hv hT
  have hd := mul_ne_zero (mul_ne_zero hX hG) hJ
  have h₀ := ne_zero_of_dvd_ne_zero hd hold
  apply (Nat.factorization_prime_le_iff_dvd (mul_ne_zero h₀ (pow_ne_zero 3 ht)) hd).mp
  intro p hp
  rw [Nat.factorization_mul h₀ (pow_ne_zero 3 ht), Finsupp.add_apply, Nat.factorization_pow T,
    Finsupp.smul_apply,smul_eq_mul]
  by_cases hpt : p ∣ T
  · have hs : ∀ k ∈ s, n k ≠ 0 := fun _ hk => hn _ (mem_insert_of_mem hk)
    have hh : level s n p ≤ H.factorization p :=
      (Nat.factorization_le_iff_dvd (lcm_ne_zero_iff.mpr hs) hH).mpr hl p
    obtain ⟨ha,hb⟩ := raised hn hH hl h₁ h₂ hc hT hin hp hpt
    have hg := (Nat.factorization_le_iff_dvd (debt_ne _ _ _ _) hG).mpr
      (hpaid.trans (Nat.gcd_dvd_left ..)) p
    have hj := (Nat.factorization_le_iff_dvd (debt_ne _ _ _ _) hJ).mpr
      (hpaid.trans (Nat.gcd_dvd_right ..)) p
    have hgx := hb.trans hg
    have hjx := hb.trans hj
    have hD : D₂ q s n ≠ 0 := debt_ne _ _ _ _
    have hE : D₁ q s n ≠ 0 := debt_ne _ _ _ _
    rw [Nat.factorization_mul (pow_ne_zero 2 hD) hE,
      Nat.factorization_mul (mul_ne_zero hX hG) hJ, Nat.factorization_mul hX hG]
    simp only [Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
      debt_exp _ _ _ _ hp]
    split_ifs <;> omega
  rw [Nat.factorization_eq_zero_of_not_dvd hpt,mul_zero,add_zero]
  exact (Nat.factorization_le_iff_dvd h₀ hd).mpr hold p

end OMA.TripleDebt
