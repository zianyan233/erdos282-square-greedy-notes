import InertDebt

/-! # Coupling the inert debt law to the two-root overlap test

For any common clearing root H, the two final roots N,K have the same
quotient after taking the gcd with H. That quotient has only prime factors
congruent to 1 modulo 4. Every solitary or paired debt is paid entirely by
the two gcds. This version allows H to be smaller than a running product.
-/

namespace OMA.DebtOverlap
open OMA.InertDebt Finset

/-- The split-prime argument from `refs/lab-B/proofs/OverlapGap.lean`,
`OMA.OverlapGap.prime_one`. -/
theorem prime_one {q b c p : ℕ} (hc : b.Coprime c)
    (hs : q^2 ∣ b^2+c^2) (hp : p.Prime) (hd : p ∣ q) : p%4=1 := by
  have hz := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime rfl hc
  have h2 := ZMod.isSquare_neg_one_of_dvd ((pow_dvd_pow_of_dvd hd 2).trans hs) hz
  have hne : p ≠ 2 := by
    intro h
    subst p
    exact (show ¬ ∃ x : ZMod 4, -1 = x*x by decide) h2
  let : Fact p.Prime := ⟨hp⟩
  have h3 := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mp
    (ZMod.isSquare_neg_one_of_dvd (dvd_pow_self p (by decide : 2 ≠ 0)) h2)
  have he := hp.eq_two_or_odd
  omega

/-- Every prime factor of Q splits even if the two squares share factors,
provided Q is coprime to one of the bases. -/
theorem split_of_norm {Q b c p : ℕ} (hc : Q.Coprime b)
    (hs : Q^2 ∣ b^2+c^2) (hp : p.Prime) (hd : p ∣ Q) : p%4=1 := by
  obtain ⟨u,v,huv,hu,hv⟩ := Nat.exists_coprime b c
  have hcop := Nat.Coprime.of_dvd_right (Nat.gcd_dvd_left b c) hc
  apply prime_one huv _ hp hd
  apply (hcop.pow 2 2).dvd_of_dvd_mul_right
  rw [add_mul, ← mul_pow, ← mul_pow, ← hu, ← hv]
  exact hs

/-- Clear the prefix with H². -/
theorem pair_integral {ι : Type*} {s : Finset ι} {n : ι → ℕ}
    {a q H N K : ℕ} (hq : q ≠ 0) (hH : H ≠ 0) (hqH : q ∣ H^2)
    (hn : ∀ j ∈ s, n j ∣ H)
    (heq : (a:ℚ)/q = (∑ j ∈ s, 1/(n j:ℚ)^2) + (1/(N:ℚ)^2 + 1/(K:ℚ)^2)) :
    ∃ r : ℕ, (H:ℚ)^2 * (1/(N:ℚ)^2 + 1/(K:ℚ)^2) = r := by
  let z := ∑ j ∈ s, (H / n j)^2
  have hz : (z:ℚ) = (H:ℚ)^2 * ∑ j ∈ s, 1/(n j:ℚ)^2 := by
    unfold z
    rw [Nat.cast_sum, mul_sum]
    refine sum_congr rfl ?_
    intro j hj
    have hd := hn _ hj
    have hnj : n j ≠ 0 := by intro h; rw [h,zero_dvd_iff] at hd; contradiction
    rw [Nat.cast_pow, Nat.cast_div hd (by positivity : (n j:ℚ) ≠ 0)]
    ring
  obtain ⟨d,hd⟩ := hqH
  have hcast : (H:ℚ)^2 = (q:ℚ) * d := by exact_mod_cast hd
  have hi : ((a*d:ℕ):ℚ) = (H:ℚ)^2 * ((a:ℚ)/q) := by
    rw [Nat.cast_mul, hcast]
    field_simp
  rw [heq, mul_add, ← hz] at hi
  have hle : z ≤ a*d := by
    exact_mod_cast (show (z:ℚ) ≤ ((a*d:ℕ):ℚ) by rw [hi]; exact le_add_of_nonneg_right (by positivity))
  exact ⟨a*d-z, by rw [Nat.cast_sub hle, hi, add_sub_cancel_left]⟩

/-- Reduction on each root separately exposes a common missing quotient and
a square divisibility test on the complementary factors of H. -/
theorem shared {N K H r : ℕ} (hn : 0 < N) (hk : 0 < K)
    (hint : (H:ℚ)^2 * (1/(N:ℚ)^2 + 1/(K:ℚ)^2) = r) :
    ∃ Q b c : ℕ, 0 < Q ∧ N = N.gcd H * Q ∧ K = K.gcd H * Q ∧
      H = N.gcd H * b ∧ H = K.gcd H * c ∧ Q.Coprime b ∧ Q.Coprime c ∧
      Q^2 ∣ b^2 + c^2 ∧ ∀ p : ℕ, p.Prime → p ∣ Q → p%4=1 := by
  obtain ⟨u,b,hub,hN,hb⟩ := Nat.exists_coprime N H
  obtain ⟨v,c,hvc,hK,hc⟩ := Nat.exists_coprime K H
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hN; omega)
  have hv : 0 < v := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hK; omega)
  have hrn : (H:ℚ)^2 * (1/(N:ℚ)^2) = (b:ℚ)^2 / u^2 := by
    have he : (H:ℚ) * u = (b:ℚ) * N := by
      exact_mod_cast (show H * u = b * N by
        calc
          _ = b * N.gcd H * u := congrArg (· * u) hb
          _ = b * (u * N.gcd H) := by ring
          _ = _ := congrArg (b * ·) hN.symm)
    field_simp
    linear_combination ((H:ℚ)*u + b*N)*he
  have hrk : (H:ℚ)^2 * (1/(K:ℚ)^2) = (c:ℚ)^2 / v^2 := by
    have he : (H:ℚ) * v = (c:ℚ) * K := by
      exact_mod_cast (show H * v = c * K by
        calc
          _ = c * K.gcd H * v := congrArg (· * v) hc
          _ = c * (v * K.gcd H) := by ring
          _ = _ := congrArg (c * ·) hK.symm)
    field_simp
    linear_combination ((H:ℚ)*v + c*K)*he
  rw [mul_add, hrn, hrk] at hint
  have he : b^2 * v^2 + c^2 * u^2 = r * (u^2*v^2) := by
    have he' : (b:ℚ)^2 * v^2 + c^2 * u^2 = r * ((u:ℚ)^2*v^2) := by
      field_simp at hint
      linarith only [hint]
    exact_mod_cast he'
  have huv : u ∣ v := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    apply (hub.pow 2 2).dvd_of_dvd_mul_left
    apply (Nat.dvd_add_left (dvd_mul_left (u^2) (c^2))).mp
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hvu : v ∣ u := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    apply (hvc.pow 2 2).dvd_of_dvd_mul_left
    apply (Nat.dvd_add_right (dvd_mul_left (v^2) (b^2))).mp
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have huv' := Nat.dvd_antisymm huv hvu
  subst v
  have hnorm : u^2 ∣ b^2 + c^2 := by
    refine ⟨r, ?_⟩
    apply Nat.eq_of_mul_eq_mul_right (show 0 < u^2 by positivity)
    rw [add_mul, he]
    ring
  exact ⟨u,b,c,hu,hN.trans (mul_comm _ _),hK.trans (mul_comm _ _),
    hb.trans (mul_comm _ _),hc.trans (mul_comm _ _),hub,hvc,hnorm,
    fun _ hp hd => split_of_norm hub hnorm hp hd⟩

variable {ι : Type*} {s : Finset ι} {n : ι → ℕ} {a q H Q : ℕ}

/-- The new quotient cannot pay any of the old debts. -/
theorem coprime_debt (k q : ℕ) (s : Finset ι) (n : ι → ℕ)
    (hsplit : ∀ p : ℕ, p.Prime → p ∣ Q → p%4=1) :
    (debt k q s n).Coprime Q := by
  apply Nat.coprime_of_dvd
  intro p hp hd hpQ
  have h₁ := hsplit _ hp hpQ
  have h₂ := (hp.dvd_iff_one_le_factorization (debt_ne k q s n)).mp hd
  rw [debt_exp _ _ _ _ hp] at h₂
  split_ifs at h₂ <;> omega

/-- Joint necessary conditions at a terminal pair. Here H can be the
least common multiple of the prefix roots and any square-denominator
root of the input. -/
theorem joint [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (hdisj : Disjoint s {i,j}) (hq : q ≠ 0) (hH : H ≠ 0)
    (hqH : q ∣ H^2) (hs : s.lcm n ∣ H)
    (hn : ∀ h ∈ s ∪ {i,j}, n h ≠ 0)
    (heq : (a:ℚ)/q = ∑ h ∈ s ∪ {i,j}, 1/(n h:ℚ)^2) :
    ∃ Q b c : ℕ, 0 < Q ∧ n i = (n i).gcd H * Q ∧ n j = (n j).gcd H * Q ∧
      H = (n i).gcd H * b ∧ H = (n j).gcd H * c ∧ Q^2 ∣ b^2 + c^2 ∧
      (∀ p : ℕ, p.Prime → p ∣ Q → p%4=1) ∧
      D₂ q s n * Q ∣ (n i).gcd (n j) ∧
      D₂ q s n ∣ ((n i).gcd H).gcd ((n j).gcd H) ∧
      D₂ q s n ^ 2 * D₁ q s n ∣ (n i).gcd H * (n j).gcd H := by
  obtain ⟨h₂,hd⟩ := last_two hij hq hn heq
  have hi := Nat.pos_of_ne_zero (hn i (by simp))
  have hj := Nat.pos_of_ne_zero (hn j (by simp))
  rw [sum_union hdisj, sum_pair hij] at heq
  obtain ⟨r,hr⟩ := pair_integral hq hH hqH (fun _ h => (dvd_lcm h).trans hs) heq
  obtain ⟨Q,b,c,hQ,hN,hK,hb,hc,_,_,hnorm,hsplit⟩ := shared hi hj hr
  have hc₂ := coprime_debt 1 q s n hsplit
  have hc₁ := coprime_debt 2 q s n hsplit
  have hNi : D₂ q s n ∣ (n i).gcd H :=
    hc₂.dvd_of_dvd_mul_right (h₂.trans ((Nat.gcd_dvd_left _ _).trans (dvd_of_eq hN)) :
      D₂ q s n ∣ (n i).gcd H * Q)
  have hKj : D₂ q s n ∣ (n j).gcd H :=
    hc₂.dvd_of_dvd_mul_right (h₂.trans ((Nat.gcd_dvd_right _ _).trans (dvd_of_eq hK)) :
      D₂ q s n ∣ (n j).gcd H * Q)
  refine ⟨Q,b,c,hQ,hN,hK,hb,hc,hnorm,hsplit,
    Nat.dvd_gcd ?_ ?_, Nat.dvd_gcd hNi hKj, ?_⟩
  · exact dvd_trans (mul_dvd_mul hNi (dvd_refl Q)) (dvd_of_eq hN.symm)
  · exact dvd_trans (mul_dvd_mul hKj (dvd_refl Q)) (dvd_of_eq hK.symm)
  · apply (((hc₂.pow_left 2).mul_left hc₁).pow_right 2).dvd_of_dvd_mul_right
    rw [hN,hK] at hd
    rw [pow_two Q, mul_mul_mul_comm]
    exact hd

end OMA.DebtOverlap
