import DebtOverlap

/-! # Rigidity of a terminal pair with a large solitary inert debt -/

namespace OMA.FinalFive

open OMA.InertDebt Finset

/-- The open upper end of the ordinary greedy cylinder for N. -/
def Gap (N K : ℕ) : Prop :=
  N^2*(N^2+1)+K^2 < 2*N*(N^2+K^2)

/-- Clearing the ordinary real-place inequality. -/
theorem gap {N K : ℕ} (hn : 1 < N) (hk : 0 < K)
    (h : 1/(N:ℚ)^2 + 1/(K:ℚ)^2 < 1/((N:ℚ)-1)^2) : Gap N K := by
  have hn' : 1 < (N:ℚ) := by exact_mod_cast hn
  have hpos : 0 < (N:ℚ)-1 := by linarith
  field_simp at h
  unfold Gap
  have he : (N:ℚ)^2*((N:ℚ)^2+1)+K^2 < 2*(N:ℚ)*(N^2+(K:ℚ)^2) := by
    linarith
  exact_mod_cast he

/-- Exact scaled gap. The loss factor s is the product of two divisors of W. -/
theorem scaled {N K W s : ℕ} (hn : 1 < N) (hs : 0 < s)
    (h : Gap N K) (he : K*s = N*W) :
    (2*N-3)*s^2 < 4*W^2 := by
  have h₁ : (N^2+1)*s^2 + W^2 < 2*N*(s^2+W^2) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (N^2))
    unfold Gap at h
    have e : K^2*s^2 = N^2*W^2 := by rw [← mul_pow, he, mul_pow]
    linarith only [Nat.mul_lt_mul_of_pos_right h (pow_pos hs 2), e,
      congrArg (fun z : ℕ => 2*N*z) e]
  have hu : 3 ≤ 2*N := by omega
  zify [hu] at h₁ ⊢
  have hN : 1 < (N:ℤ) := by exact_mod_cast hn
  apply lt_of_mul_lt_mul_left _ (show (0:ℤ) ≤ 2*N-1 by omega)
  linarith only [h₁, sq_nonneg (s:ℤ)]

/-- Final pair classification. For W = H / D the entire pair, after
removing D, is determined by two divisors of W and a square divisor of
their norm. In the upper range only the norm W²+1 remains. -/
theorem rigid {ι : Type*} [DecidableEq ι] {s : Finset ι} {n : ι → ℕ}
    {i j : ι} {P q H W : ℕ} (hij : i ≠ j) (hdisj : Disjoint s {i,j})
    (hq : q ≠ 0) (hH : H ≠ 0) (hqH : q ∣ H^2) (hl : s.lcm n ∣ H)
    (hn : ∀ h ∈ s ∪ {i,j}, n h ≠ 0)
    (heq : (P:ℚ)/q = ∑ h ∈ s ∪ {i,j}, 1/(n h:ℚ)^2)
    (hW : H = D₂ q s n * W) (hi : 1 < n i) (hgap : Gap (n i) (n j)) :
    let D := D₂ q s n
    ∃ a b c Q : ℕ, 0 < a ∧ 0 < c ∧ 0 < Q ∧ W = a*b ∧ c ∣ W ∧
      n i = D*a*Q ∧ n j*c = H*Q ∧ Q^2 ∣ b^2+c^2 ∧
      (∀ p : ℕ, p.Prime → p ∣ Q → p%4=1) ∧
      (2*n i-3)*(a*c)^2 < 4*W^2 ∧ n i ≤ 2*W^2+1 ∧
      (W^2+2 < 2*n i → a = 1 ∧ c = 1 ∧ n i = D*Q ∧ n j = H*Q ∧ Q^2 ∣ W^2+1) := by
  let D := D₂ q s n
  have hD : 0 < D := Nat.pos_of_ne_zero (debt_ne _ _ _ _)
  obtain ⟨Q,b,c,hQ,hN,hK,hb,hc,hqdiv,hsplit,_,hd,_⟩ :=
    DebtOverlap.joint hij hdisj hq hH hqH hl hn heq
  obtain ⟨a,ha⟩ := hd.trans (Nat.gcd_dvd_left _ _)
  obtain ⟨d,hd'⟩ := hd.trans (Nat.gcd_dvd_right _ _)
  rw [ha] at hN hb
  rw [hd'] at hK hc
  have hab : W = a*b := Nat.eq_of_mul_eq_mul_left hD (by rw [← mul_assoc, ← hb, ← hW])
  have hdc : W = d*c := Nat.eq_of_mul_eq_mul_left hD (by rw [← mul_assoc, ← hc, ← hW])
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun hz => hH (by rw [hb,hz]; simp)
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun hz => hH (by rw [hc,hz]; simp)
  have hKc : n j*c = H*Q := by rw [hK,hc]; ring
  have hrel : n j*(a*c) = n i*W := by
    calc
      _ = n j*c*a := by ring
      _ = _ := by rw [hKc, hW, hN]; ring
  have hsc := scaled hi (Nat.mul_pos ha0 hc0) hgap hrel
  have ht := (Nat.mul_le_mul_left (2*n i-3)
    (show 1 ≤ (a*c)^2 from pow_pos (Nat.mul_pos ha0 hc0) 2)).trans_lt hsc
  rw [mul_one] at ht
  refine ⟨a,b,c,Q,ha0,hc0,hQ,hab,hdc.symm ▸ dvd_mul_left c d,hN,hKc,
    hqdiv,hsplit,hsc,by omega,?_⟩
  intro hbig
  have h1 : a*c = 1 := by
    have hpos := Nat.mul_pos ha0 hc0
    by_contra hne
    have ht' := (Nat.mul_le_mul_left (2*n i-3)
      (show 4 ≤ (a*c)^2 from Nat.pow_le_pow_left (by omega : 2 ≤ a*c) 2)).trans_lt hsc
    omega
  have ha1 : a = 1 := by nlinarith
  have hc1 : c = 1 := by nlinarith
  subst a c
  simp only [one_mul, mul_one, one_pow] at hab hN hKc hqdiv
  exact ⟨rfl,rfl,hN,hKc,hab.symm ▸ hqdiv⟩

/-- Sieve condition on an old prime. At the clearing scale L = H*Q,
b and c are the two complementary divisors. Only one earlier term
is a unit. The pair norm must be a nonsquare, including exclusion of zero. -/
theorem character {ι : Type*} [DecidableEq ι] {s : Finset ι} {n : ι → ℕ}
    {i j : ι} {P q L p b c : ℕ} (hij : i ≠ j) (hdisj : Disjoint s {i,j})
    (hq : q ≠ 0) (hL : L ≠ 0)
    (hd : ∀ h ∈ s ∪ {i,j}, n h ∣ L)
    (heq : (P:ℚ)/q = ∑ h ∈ s ∪ {i,j}, 1/(n h:ℚ)^2)
    (hb : L = n i*b) (hc : L = n j*c)
    (hp : p.Prime) (h3 : p % 4 = 3) (hpq : ¬ p ∣ q) (hpl : p ∣ L)
    (hsol : (TerminalLCM.maxima s n L p).card = 1) :
    ¬ IsSquare ((b:ZMod p)^2 + (c:ZMod p)^2) := by
  let : Fact p.Prime := ⟨hp⟩
  have hs := TerminalLCM.clear hq hL hd heq
  have hz := TerminalLCM.cancelled hp hq hL hs (by
    rw [Nat.factorization_eq_zero_of_not_dvd hpq]
    have := (hp.dvd_iff_one_le_factorization hL).mp hpl
    omega)
  have hi : 0 < n i := Nat.pos_of_ne_zero (fun h => hL (by rw [hb,h,zero_mul]))
  have hj : 0 < n j := Nat.pos_of_ne_zero (fun h => hL (by rw [hc,h,zero_mul]))
  rw [sum_union hdisj, sum_pair hij, Nat.div_eq_of_eq_mul_right hi hb,
      Nat.div_eq_of_eq_mul_right hj hc] at hz
  have he : (∑ h ∈ TerminalLCM.maxima s n L p, (↑(L / n h : ℕ) : ZMod p)^2)
      + ((b:ZMod p)^2 + (c:ZMod p)^2) = 0 := by
    unfold TerminalLCM.maxima
    rw [sum_filter]
    have he' : (∑ h ∈ s, (↑(L / n h : ℕ) : ZMod p)^2)
        + ((b:ZMod p)^2 + (c:ZMod p)^2) = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hz
    refine Eq.trans (congrArg (· + ((b:ZMod p)^2 + (c:ZMod p)^2)) ?_) he'
    refine sum_congr rfl fun h _ => ?_
    by_cases hx : p ∣ L / n h
    · simp [hx, (ZMod.natCast_eq_zero_iff _ _).mpr hx]
    · simp [hx]
  obtain ⟨k,hk⟩ := card_eq_one.mp hsol
  have hk' : k ∈ TerminalLCM.maxima s n L p := by rw [hk]; simp
  rw [hk, sum_singleton] at he
  rintro ⟨w,hw⟩
  rw [hw, ← pow_two] at he
  exact (mem_filter.mp hk').2 ((ZMod.natCast_eq_zero_iff _ _).mp
    (TerminalLCM.binary hp h3 he))

end OMA.FinalFive
