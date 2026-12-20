import FormalConjectures.ErdosProblems.«282»

/-!
# A parity obstruction for inverse telescopes in Erdős 282

For an incoming remainder `1 / (n² - u²)` set `d = 2n / u`.
The ordinary greedy test gives `u < d`.  This file excludes an infinite
strict chain with both `u` and `d` integral, even when the parameters
are chosen independently at every step.
-/

namespace OMA.HalfIntegral

/-- `n = u*d/2` is integral. All implications use the strict greedy cut. -/
structure Valid (u d : ℤ) : Prop where
  pos : 0 < u
  large : 2 < d
  cut : u < d
  parity : Even (u*d)

/-- The exact transfer, with denominators cleared. -/
def Link (u d v e : ℤ) : Prop :=
  4*v^2*(e^2 - 4) = u^2*d^2*(d^2 - 4)

variable {u d v e : ℤ}

/-- The two possible rounded values of four times the next root. -/
theorem rounding (h : Valid u d) (g : Valid v e) (a : Link u d v e) :
    2*v*e = u*(d^2-2) ∨ 2*v*e = u*(d^2-2)+2 := by
  let x := u*(d^2-2)
  have hu := h.pos
  have hd := h.large
  have hv := g.pos
  have he := g.large
  have hv' : v^2 + 1 < v*e := by
    rcases eq_or_lt_of_le (show 1 ≤ v by omega) with rfl | h1
    · linarith
    · nlinarith only [show v+1 ≤ e from g.cut, hv, h1]
  have hx : u^2 + 1 < x := by
    have hd' : u+2 ≤ d^2-2 := by nlinarith [h.cut]
    dsimp [x]
    nlinarith
  have H : (2*v*e)^2 - 16*v^2 = x^2 - 4*u^2 := by
    dsimp [x]
    unfold Link at a
    linarith only [a]
  have lo : x - 2 < 2*v*e := by
    by_contra! hc
    have hs : (2*v*e)^2 ≤ (x-2)^2 := by gcongr
    nlinarith only [H, hs, hx, sq_nonneg v]
  have hi : 2*v*e < x + 4 := by
    by_contra! hc
    have hx0 : 0 ≤ x := by nlinarith [sq_nonneg u]
    have hs : x^2 ≤ (2*v*e-4)^2 := by gcongr; linarith
    nlinarith only [hs, H, hv', sq_nonneg u]
  have hxev : Even x := by
    obtain ⟨z,hz⟩ := h.parity
    refine ⟨z*d-u, ?_⟩
    dsimp [x]
    linear_combination d * hz
  rw [Int.even_iff] at hxev
  have hg := Int.even_iff.mp g.parity
  rw [mul_assoc] at lo hi ⊢
  change 2*(v*e) = x ∨ 2*(v*e) = x+2
  omega

/-- The non-halving branch satisfies an exact congruence and a sharp size bound. -/
theorem small_reset (h : Valid u d) (hv : 0 < v)
    (a : 4*v^2 = u*d^2+(u-1)^2) (b : 2*v*(2*v-e) = u^2-1) :
    2*v-e = 0 ∨ 2*v-e = 1 := by
  let k := 2*v-e
  change k = 0 ∨ k = 1
  change 2*v*k = u^2-1 at b
  have hu := h.pos
  have hd := h.large
  have hp : 0 ≤ k := by nlinarith [show 1 ≤ u^2 by nlinarith]
  have hmul : 4*v^2*k^2 = (u^2-1)^2 := by rw [← b]; ring
  have hgt : u^3 < 4*v^2 := by
    have hd' : u^2 < d^2 := by nlinarith [h.cut]
    nlinarith only [a, sq_nonneg (u-1), mul_lt_mul_of_pos_left hd' hu]
  have hk : k^2 < u := by
    by_contra! hc
    have hlt := mul_lt_mul_of_pos_right hgt hu
    have hle := mul_le_mul_of_nonneg_left hc (show 0 ≤ 4*v^2 by positivity)
    nlinarith only [hlt, hle, hmul, show 1 ≤ u^2 by nlinarith]
  have hdvd : u ∣ k^2 - 1 := by
    refine ⟨u^3-2*u - (d^2+u-2)*k^2, ?_⟩
    linear_combination hmul - k^2 * a
  by_contra! hn
  have hpos : 0 < k^2-1 := by nlinarith [show 2 ≤ k by omega]
  have := Int.le_of_dvd hpos hdvd
  omega

/-- Only three types of transition can preserve the half-integral parameters.
An odd output in the last case forces an eventual parity contradiction. -/
theorem classify (h : Valid u d) (g : Valid v e) (a : Link u d v e) :
    (2*v = u ∧ e = d^2-2) ∨
    (u = 1 ∧ 2*v = d ∧ e = d) ∨
    (Even d ∧ e = 2*v-1) := by
  have hu := h.pos
  have hd := h.large
  have hv := g.pos
  have H : (2*v*e)^2 - 16*v^2 = (u*(d^2-2))^2 - 4*u^2 := by
    unfold Link at a
    linarith only [a]
  rcases rounding h g a with h0 | h2
  · left
    rw [h0] at H
    have hvu : 2*v = u := by nlinarith
    exact ⟨hvu, by rw [hvu] at h0; exact mul_left_cancel₀ hu.ne' h0⟩
  rw [h2] at H
  have hA : 4*v^2 = u*d^2+(u-1)^2 := by linarith only [H]
  have hB : 2*v*(2*v-e) = u^2-1 := by linarith only [hA,h2]
  right
  rcases small_reset h hv hA hB with hk | hk
  · left
    rw [hk, mul_zero] at hB
    have : u = 1 := by nlinarith
    subst u
    have : 2*v = d := by nlinarith
    exact ⟨rfl, this, by omega⟩
  · right
    refine ⟨?_, by omega⟩
    have hE : Even (u*d^2) := by simpa only [sq, mul_assoc] using h.parity.mul_right d
    have hF : Even ((u-1)^2) := by
      rw [Int.even_iff] at hE ⊢
      omega
    have hG := (Int.even_pow.mp hF).1
    rw [Int.even_iff] at hG
    rcases Int.even_mul.mp h.parity with ha|ha
    · rw [Int.even_iff] at ha
      omega
    · exact ha

/-- There is no infinite chain of these elementary transfers. -/
theorem no_chain (U D : ℕ → ℤ) (h : ∀ i, Valid (U i) (D i))
    (a : ∀ i, Link (U i) (D i) (U (i+1)) (D (i+1))) : False := by
  classical
  have br (i : ℕ) := classify (h i) (h (i+1)) (a i)
  have descend (P : ℕ → Prop) (hP : ∃ i, P i)
      (step : ∀ i, P i → P (i+1) ∧ U (i+1) < U i) : False := by
    have hex : ∃ n : ℕ, ∃ i, P i ∧ (U i).toNat = n := by
      obtain ⟨i, hi⟩ := hP
      exact ⟨_, i, hi, rfl⟩
    obtain ⟨i,hi,heq⟩ := Nat.find_spec hex
    obtain ⟨hp,hlt⟩ := step i hi
    have hle := Nat.find_min' hex (m := (U (i+1)).toNat) ⟨i+1,hp,rfl⟩
    have := (h (i+1)).pos
    omega
  have allEven (i : ℕ) : Even (D i) := by
    by_contra hh
    apply descend (fun j => ¬Even (D j)) ⟨i,hh⟩
    intro j hj
    have hw := (h j).pos
    rcases br j with ⟨ha,hb⟩ | ⟨ha,_,_⟩ | ⟨ha,_⟩
    · have ht : ¬Even (D j ^ 2) := fun hq => hj (Int.even_pow.mp hq).1
      rw [Int.even_iff] at ht ⊢
      omega
    · have ht := (h j).parity
      rw [ha,one_mul] at ht
      exact (hj ht).elim
    · exact (hj ha).elim
  have br' (i : ℕ) :
      (2*U (i+1) = U i ∧ D (i+1) = D i ^ 2 - 2) ∨
      (U i = 1 ∧ 2*U (i+1) = D i ∧ D (i+1) = D i) := by
    have he := Int.even_iff.mp (allEven (i+1))
    rcases br i with ha|ha|⟨_,ha⟩
    · exact .inl ha
    · exact .inr ha
    · omega
  have noOdd (i : ℕ) (ho : 1 < U i) : Even (U i) := by
    rw [Int.even_iff]
    rcases br' i with ⟨ha,_⟩|⟨ha,_,_⟩ <;> omega
  have noOne (i : ℕ) (ha : U i = 1) : D i % 4 = 0 := by
    have hd := (h i).large
    rcases br' i with ⟨hb,_⟩ | ⟨_,hb,_⟩
    · omega
    · have hs := Int.even_iff.mp (noOdd (i+1) (by omega))
      omega
  have div4 (i : ℕ) : D i % 4 = 0 := by
    by_contra hh
    apply descend (fun j => D j % 4 ≠ 0) ⟨i,hh⟩
    intro j hj
    have hw := (h j).pos
    obtain ⟨r,hr⟩ := allEven j
    have ht : D j ^ 2 = 4 * r^2 := by rw [hr]; ring
    rcases br' j with ⟨ha,hb⟩ | ⟨ha,_,_⟩
    · omega
    · exact (hj (noOne j ha)).elim
  have allOne (i : ℕ) : U i = 1 := by
    have hw := div4 (i+1)
    obtain ⟨r,hr⟩ := allEven i
    have ht : D i ^ 2 = 4 * r^2 := by rw [hr]; ring
    rcases br' i with ⟨_,ha⟩ | ⟨ha,_,_⟩ <;> omega
  have h0 := allOne 0
  have h1 := allOne (0+1)
  have hd := (h 0).large
  rcases br' 0 with ⟨ha,_⟩ | ⟨_,ha,_⟩ <;> omega

/-- The integer transfer is forced by the exact rational remainder law. -/
theorem link_of_remainders {n m : ℤ} (h : Valid u d) (g : Valid v e)
    (hn : 2*n = u*d) (hm : 2*m = v*e)
    (tx : 1/((n:ℚ)^2-u^2) - 1/(n:ℚ)^2 = 1/((m:ℚ)^2-v^2)) :
    Link u d v e := by
  have hu := h.pos
  have hv := g.pos
  have hd := h.large
  have he := g.large
  have hnu : u < n := by nlinarith
  have hmv : v < m := by nlinarith
  have hn0 : 0 < (n:ℚ) := by exact_mod_cast hu.trans hnu
  have hs : 0 < (n:ℚ)^2-u^2 := by
    exact_mod_cast (show 0 < n^2-u^2 by nlinarith)
  have ht : 0 < (m:ℚ)^2-v^2 := by
    exact_mod_cast (show 0 < m^2-v^2 by nlinarith)
  have hx : u^2 * (m^2-v^2) = n^2*(n^2-u^2) := by
    suffices hq : (u:ℚ)^2 * (m^2-v^2) = n^2*((n:ℚ)^2-u^2) by exact_mod_cast hq
    field_simp at tx
    linarith only [tx]
  unfold Link
  apply mul_left_cancel₀ (show u^2 ≠ 0 by positivity)
  have hns : 4*n^2 = u^2*d^2 := by rw [show 4*n^2 = (2*n)^2 by ring, hn]; ring
  have hms : 4*m^2 = v^2*e^2 := by rw [show 4*m^2 = (2*m)^2 by ring, hm]; ring
  linear_combination 16 * hx - 4*u^2 * hms + (4*n^2+u^2*d^2-4*u^2) * hns

/-- An infinite strict inverse series with integer square gaps must have
an index where the square root of the gap does not divide twice the root. -/
theorem escape (N U : ℕ → ℤ)
    (hu : ∀ i, 0 < U i) (hn : ∀ i, U i < N i)
    (cut : ∀ i, (N i - 1)^2 < N i ^ 2 - U i ^ 2)
    (tx : ∀ i, 1/((N i:ℚ)^2-U i^2) - 1/(N i:ℚ)^2 =
      1/((N (i+1):ℚ)^2-U (i+1)^2)) :
    ∃ i, ¬U i ∣ 2*N i := by
  by_contra! hall
  choose D hd using hall
  have valid (i : ℕ) : Valid (U i) (D i) := by
    refine ⟨hu i, ?_, ?_, ⟨N i, by linarith only [hd i]⟩⟩
    · apply lt_of_mul_lt_mul_left _ (hu i).le
      linarith only [hn i, hd i]
    · apply lt_of_mul_lt_mul_left _ (hu i).le
      linarith only [cut i, hd i]
  exact no_chain U D valid fun i =>
    link_of_remainders (valid i) (valid (i+1)) (hd i) (hd (i+1)) (tx i)

end OMA.HalfIntegral

#print axioms OMA.HalfIntegral.rounding
#print axioms OMA.HalfIntegral.small_reset
#print axioms OMA.HalfIntegral.classify
#print axioms OMA.HalfIntegral.no_chain
#print axioms OMA.HalfIntegral.link_of_remainders
#print axioms OMA.HalfIntegral.escape
