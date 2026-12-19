import FormalConjectures.ErdosProblems.«282»

/-!
# Quadratic reciprocity on the incidence graph of a reciprocal-square sum

If a prime sees exactly two nonzero cleared weights and cancels in the
sum of squares, it couples those two weights by a quadratic character.
For a set of such primes, quadratic reciprocity makes the interactions
between labels cancel. This leaves an identity on the stripped weights.
-/

namespace OMA.PairFlux

variable {ι : Type*} [DecidableEq ι] {V : Finset ι} {s : Finset ℕ} {w : ι → ℕ}

/-- For the cleared weight vector, the support modulo a prime. -/
def edge (V : Finset ι) (w : ι → ℕ) (p : ℕ) : Finset ι :=
  V.filter fun i => ¬ p ∣ w i

/-- Remove one copy of each selected prime that divides a weight. -/
def stripped (s : Finset ℕ) (w : ι → ℕ) (i : ι) : ℕ :=
  w i / ∏ p ∈ s.filter (fun p => p ∣ w i), p

/-- Product of the endpoint symbols with the selected labels removed. -/
def boundary (V : Finset ι) (s : Finset ℕ) (w : ι → ℕ) : ℤ :=
  ∏ p ∈ s, jacobiSym (↑(∏ i ∈ edge V w p, stripped s w i) : ℤ) p

theorem weight_eq (hpr : ∀ p ∈ s, Nat.Prime p) {i : ι} (hi : i ∈ V) :
    w i = stripped s w i * ∏ p ∈ s.filter (fun p => i ∉ edge V w p), p := by
  have he : s.filter (fun p => i ∉ edge V w p) = s.filter (fun p => p ∣ w i) := by
    ext p
    simp [edge, hi]
  rw [he, stripped]
  symm
  apply Nat.div_mul_cancel
  by_cases hz : w i = 0
  · simp [hz]
  apply dvd_trans _ (Nat.prod_primeFactors_dvd (w i))
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hp', hd⟩ := Finset.mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hpr p hp', hd, hz⟩

omit [DecidableEq ι] in
private theorem edge_square_zero {p : ℕ} (hcancel : p ∣ ∑ i ∈ V, w i ^ 2) :
    ∑ i ∈ edge V w p, (w i : ZMod p)^2 = 0 := by
  have h : ∑ i ∈ V, (w i : ZMod p)^2 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hcancel
  rw [edge, Finset.sum_filter]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases hdiv : p ∣ w i
  · simp [hdiv, (ZMod.natCast_eq_zero_iff _ _).mpr hdiv]
  · simp [hdiv]

private theorem edge_split {p : ℕ} (hp : Nat.Prime p) (ho : Odd p)
    (hsize : (edge V w p).card = 2) (hcancel : p ∣ ∑ i ∈ V, w i ^ 2) :
    p % 4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hsum := edge_square_zero hcancel
  obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp hsize
  have hj : j ∈ edge V w p := by rw [he]; simp
  have hj' : (w j : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Finset.mem_filter.mp hj).2
  rw [he, Finset.sum_pair hij] at hsum
  have heq : IsSquare (-1 : ZMod p) := by
    refine ⟨(w i : ZMod p) / w j, ?_⟩
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hj')]
    linear_combination -hsum
  have hn := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp heq
  have hm := Nat.odd_iff.mp ho
  omega

/-- On a two-element support, twice the product of the two nonzero
weights is the square of their sum modulo the canceling prime. -/
theorem edge_symbol {p : ℕ} (hp : Nat.Prime p) (hsplit : p % 4 = 1)
    (hsize : (edge V w p).card = 2) (hcancel : p ∣ ∑ i ∈ V, w i ^ 2) :
    jacobiSym 2 p = jacobiSym (↑(∏ i ∈ edge V w p, w i) : ℤ) p := by
  let : Fact p.Prime := ⟨hp⟩
  have hsum := edge_square_zero hcancel
  have hunit (i) (hi : i ∈ edge V w p) : (w i : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Finset.mem_filter.mp hi).2
  obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp hsize
  have hi := hunit i (by rw [he]; simp)
  have hj := hunit j (by rw [he]; simp)
  simp only [he, Finset.sum_pair hij, Finset.prod_pair hij] at hsum ⊢
  have ht : (2 : ZMod p) ≠ 0 := by
    have : ¬ p ∣ 2 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      have := hp.two_le
      omega
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff _ _).mp this
  have hmul : jacobiSym (2 * ↑(w i * w j : ℕ)) p = 1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    apply (legendreSym.eq_one_iff p (by push_cast; exact mul_ne_zero ht (mul_ne_zero hi hj))).mpr
    refine ⟨(w i : ZMod p) + w j, ?_⟩
    push_cast
    linear_combination -hsum
  rw [jacobiSym.mul_left] at hmul
  rcases jacobiSym.trichotomy 2 p with h | h | h <;> rw [h] at hmul ⊢ <;> linarith

private theorem paired_product (f : ℕ → ℕ → ℤ) (s : Finset ℕ)
    (hd : ∀ p ∈ s, f p p = 1) (ht : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → f p q * f q p = 1) :
    (∏ p ∈ s, ∏ q ∈ s, f p q) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hsub : s ⊆ insert p s := Finset.subset_insert _ _
    have hind := ih (fun q hq => hd q (hsub hq))
      (fun q hq r hr => ht q (hsub hq) r (hsub hr))
    simp only [Finset.prod_insert hp, hd p (Finset.mem_insert_self _ _),
      one_mul, Finset.prod_mul_distrib, hind, mul_one]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun q hq =>
      ht p (Finset.mem_insert_self _ _) q (hsub hq) (by rintro rfl; contradiction)

private theorem local_product (s : Finset ℕ) (f : ℕ → ℕ) (p : ℕ) :
    jacobiSym (↑(∏ q ∈ s, f q) : ℤ) p = ∏ q ∈ s, jacobiSym (f q) p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq, Nat.cast_mul, jacobiSym.mul_left, ih]

private theorem product_symbol (s : Finset ℕ) (hpr : ∀ p ∈ s, Nat.Prime p) :
    jacobiSym 2 (∏ p ∈ s, p) = ∏ p ∈ s, jacobiSym 2 p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    have hpr' : ∀ p ∈ s, Nat.Prime p := fun p hp => hpr p (Finset.mem_insert_of_mem hp)
    have hn : (∏ p ∈ s, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hpr' p hp).ne_zero
    rw [Finset.prod_insert hq, Finset.prod_insert hq,
      jacobiSym.mul_right' _ (hpr q (Finset.mem_insert_self _ _)).ne_zero hn, ih hpr']

theorem weight_product (hpr : ∀ p ∈ s, Nat.Prime p) (p : ℕ) :
    (∏ i ∈ edge V w p, w i) =
      (∏ i ∈ edge V w p, stripped s w i) *
      ∏ q ∈ s, q ^ (edge V w p \ edge V w q).card := by
  calc
    _ = ∏ i ∈ edge V w p, stripped s w i * ∏ q ∈ s, (if i ∉ edge V w q then q else 1) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [← Finset.prod_filter]
      exact weight_eq hpr (Finset.mem_filter.mp hi).1
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_comm (s := edge V w p) (t := s)]
      simp only [← Finset.prod_filter, ← Finset.sdiff_eq_filter, Finset.prod_const]

/-- The total endpoint sign is forced by the product of the selected primes.
This is valid on every subset, including any component defined by labels
sharing a vertex. -/
theorem jacobi_boundary (hpr : ∀ p ∈ s, Nat.Prime p) (hsplit : ∀ p ∈ s, p % 4 = 1)
    (hsize : ∀ p ∈ s, (edge V w p).card = 2) (hcancel : ∀ p ∈ s, p ∣ ∑ i ∈ V, w i ^ 2) :
    jacobiSym 2 (∏ p ∈ s, p) = boundary V s w := by
  let f := fun (p q : ℕ) => jacobiSym (q : ℤ) p ^ (edge V w p \ edge V w q).card
  have htotal : (∏ p ∈ s, ∏ q ∈ s, f p q) = 1 := by
    apply paired_product
    · intro p _
      simp [f]
    intro p hp q hq hpq
    have hc : (edge V w p \ edge V w q).card = (edge V w q \ edge V w p).card :=
      Finset.card_sdiff_comm ((hsize p hp).trans (hsize q hq).symm)
    have hodd : Odd p := Nat.odd_iff.mpr (by have := hsplit p hp; omega)
    have hg : (p : ℤ).gcd q = 1 := by
      simpa [Int.gcd_eq_natAbs] using ((Nat.coprime_primes (hpr p hp) (hpr q hq)).mpr hpq).gcd_eq_one
    dsimp only [f]
    rw [hc, jacobiSym.quadratic_reciprocity_one_mod_four (hsplit q hq) hodd,
      ← mul_pow, ← sq, jacobiSym.sq_one hg, one_pow]
  rw [product_symbol s hpr, boundary, ← mul_one (∏ p ∈ s, jacobiSym (↑(∏ i ∈ edge V w p, stripped s w i) : ℤ) p), ← htotal,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro p hp
  rw [edge_symbol (hpr p hp) (hsplit p hp) (hsize p hp) (hcancel p hp),
    weight_product hpr p, Nat.cast_mul, jacobiSym.mul_left, local_product]
  simp only [Nat.cast_pow, jacobiSym.pow_left, f]

omit [DecidableEq ι] in
/-- Clear a reciprocal-square sum using any common multiple of the roots. -/
theorem square_clear {q L a : ℕ} {n : ι → ℕ}
    (hq : q ≠ 0) (hL : L ≠ 0) (hdiv : ∀ i ∈ V, n i ∣ L)
    (hsum : (a : ℚ) / q = ∑ i ∈ V, 1 / (n i : ℚ)^2) :
    q * (∑ i ∈ V, (L / n i)^2) = a * L^2 := by
  have hrat : (q : ℚ) * (∑ i ∈ V, (↑(L / n i : ℕ) : ℚ)^2) = (a : ℚ) * L^2 := by
    have ha : (a : ℚ) = q * ∑ i ∈ V, 1 / (n i : ℚ)^2 := by rw [← hsum]; field_simp
    rw [ha, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hd := hdiv i hi
    have hn : n i ≠ 0 := by intro h; rw [h,zero_dvd_iff] at hd; contradiction
    rw [Nat.cast_div hd (by positivity : (n i:ℚ) ≠ 0)]
    ring
  exact_mod_cast hrat

omit [DecidableEq ι] in
/-- If a common square denominator L² contains an additional factor p
beyond the denominator q of the sum, the cleared weights cancel modulo p. -/
theorem square_cancellation {q L a p : ℕ} {n : ι → ℕ}
    (hq : q ≠ 0) (hL : L ≠ 0) (hdiv : ∀ i ∈ V, n i ∣ L)
    (hsum : (a : ℚ) / q = ∑ i ∈ V, 1 / (n i : ℚ)^2) (hc : q * p ∣ L^2) :
    p ∣ ∑ i ∈ V, (L / n i)^2 := by
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hq)
  rw [square_clear hq hL hdiv hsum]
  exact hc.trans (dvd_mul_left _ _)

/-- The reciprocal-square version, independent of the ordering or length
of the word. In particular it applies to finite greedy tails. -/
theorem terminal_boundary {q L a : ℕ} {n : ι → ℕ}
    (hq : q ≠ 0) (hL : L ≠ 0) (hdiv : ∀ i ∈ V, n i ∣ L)
    (hsum : (a : ℚ) / q = ∑ i ∈ V, 1 / (n i : ℚ)^2)
    (hpr : ∀ p ∈ s, Nat.Prime p) (hsplit : ∀ p ∈ s, p % 4 = 1)
    (hsize : ∀ p ∈ s, (edge V (fun i => L / n i) p).card = 2)
    (hc : ∀ p ∈ s, q * p ∣ L^2) :
    jacobiSym 2 (∏ p ∈ s, p) = boundary V s (fun i => L / n i) :=
  jacobi_boundary hpr hsplit hsize fun p hp =>
    square_cancellation hq hL hdiv hsum (hc p hp)

#print axioms weight_eq
#print axioms edge_symbol
#print axioms weight_product
#print axioms jacobi_boundary
#print axioms square_clear
#print axioms square_cancellation
#print axioms terminal_boundary

end OMA.PairFlux



/-
A dyadic congruence for reciprocal-square sums after clearing denominators.
The local term at two detects the product of the quadratic characters on the
selected odd factors. The factors may be composite in this identity.
-/

namespace OMA.PairDyadic

variable {ι : Type*} [DecidableEq ι]

private def delta (n : ℕ) : ZMod 32 := (n : ZMod 32) ^ 2 - 1

private lemma delta_oct {n : ℕ} (h : Odd n) : ∃ a : ZMod 32, delta n = 8 * a := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨a, ha⟩ := Nat.two_dvd_mul_add_one k
  have h' : (k : ZMod 32) * (k + 1) = 2 * a := by
    simpa using congrArg (fun n : ℕ => (n : ZMod 32)) ha
  refine ⟨a, ?_⟩
  unfold delta
  push_cast
  linear_combination 4 * h'

private lemma delta_orthogonal {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    delta m * delta n = 0 := by
  obtain ⟨a, ha⟩ := delta_oct hm
  obtain ⟨b, hb⟩ := delta_oct hn
  rw [ha, hb, mul_mul_mul_comm, show (8 : ZMod 32) * 8 = 0 by decide, zero_mul]

private lemma delta_mul {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    delta (m * n) = delta m + delta n := by
  have h := delta_orthogonal hm hn
  unfold delta at *
  push_cast
  linear_combination h

private lemma delta_prod {s : Finset ℕ} (h : ∀ p ∈ s, Odd p) :
    Odd (∏ p ∈ s, p) ∧ delta (∏ p ∈ s, p) = ∑ p ∈ s, delta p := by
  induction s using Finset.induction_on with
  | empty => simp [delta]
  | @insert a s ha ih =>
    obtain ⟨h₁, h₂⟩ := ih fun p hp => h p (Finset.mem_insert_of_mem hp)
    have ho := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, delta_mul ho h₁, h₂]
    exact ⟨ho.mul h₁, rfl⟩

private lemma delta_jacobi {n : ℕ} (h : Odd n) :
    2 * delta n = 8 * (1 - (jacobiSym 2 n : ZMod 32)) := by
  have hsmall : ∀ m : Fin 32, (m : ℕ) % 2 = 1 →
      2 * delta m = 8 * (1 - (ZMod.χ₈ (m : ℕ) : ZMod 32)) := by decide
  have hr : n % 32 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd n (by decide : 2 ∣ 32), Nat.odd_iff.mp h]
  have hred := hsmall ⟨n % 32, Nat.mod_lt _ (by decide)⟩ hr
  unfold delta at *
  simp only [ZMod.natCast_mod, ZMod.χ₈_nat_eq_if_mod_eight,
    Nat.mod_mod_of_dvd n (by decide : 8 ∣ 32), Nat.mod_mod_of_dvd n (by decide : 2 ∣ 32)] at hred
  rw [jacobiSym.at_two h, ZMod.χ₈_nat_eq_if_mod_eight]
  exact hred

private lemma row {s : Finset ℕ} {w v : ℕ} {e : ℕ → Finset ι} {i : ι}
    (hodd : ∀ p ∈ s, Odd p)
    (hend : ∀ p ∈ s, i ∈ e p → Odd w)
    (hw : w = v * ∏ p ∈ s.filter (fun p => i ∉ e p), p) :
    ((∏ p ∈ s, p : ℕ) : ZMod 32) ^ 2 * (v : ZMod 32) ^ 2 - (w : ZMod 32) ^ 2 =
      ∑ p ∈ s, if i ∈ e p then delta p else 0 := by
  have hprod : (∏ p ∈ s, p) * v = w * ∏ p ∈ s.filter (fun p => i ∈ e p), p := by
    rw [hw, ← Finset.prod_filter_mul_prod_filter_not s (fun p => i ∈ e p) (fun p => p)]
    ring
  rw [← mul_pow, ← Nat.cast_mul, hprod, Nat.cast_mul, mul_pow, ← mul_sub_one]
  change (w : ZMod 32) ^ 2 * delta _ = _
  rw [(delta_prod (s := s.filter (fun p => i ∈ e p)) fun p hp =>
    hodd p (Finset.mem_filter.mp hp).1).2, Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hs, he⟩ := Finset.mem_filter.mp hp
  have hd := delta_orthogonal (hend p hs he) (hodd p hs)
  unfold delta at *
  linear_combination hd

/-- Remove each selected factor from all weights except two odd endpoints.
The discrepancy of sums of squares is an explicit character modulo 32. -/
theorem dyadic_transfer {V : Finset ι} {s : Finset ℕ} {w v : ι → ℕ} {e : ℕ → Finset ι}
    (hodd : ∀ p ∈ s, Odd p) (hsub : ∀ p ∈ s, e p ⊆ V)
    (hsize : ∀ p ∈ s, (e p).card = 2)
    (hend : ∀ p ∈ s, ∀ i ∈ e p, Odd (w i))
    (hw : ∀ i ∈ V, w i = v i * ∏ p ∈ s.filter (fun p => i ∉ e p), p) :
    (∑ i ∈ V, (w i : ZMod 32) ^ 2) =
      ((∏ p ∈ s, p : ℕ) : ZMod 32) ^ 2 * (∑ i ∈ V, (v i : ZMod 32) ^ 2) -
      8 * (1 - (jacobiSym 2 (∏ p ∈ s, p) : ZMod 32)) := by
  obtain ⟨h₁, h₂⟩ := delta_prod hodd
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, ← delta_jacobi h₁, h₂,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  symm
  calc
    _ = ∑ i ∈ V, ∑ p ∈ s, if i ∈ e p then delta p else 0 := by
      refine Finset.sum_congr rfl fun i hi => row (e := e) (i := i) hodd ?_ (hw i hi)
      exact fun p hp h => hend p hp i h
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub p hp),
        Finset.sum_const, hsize p hp, nsmul_eq_mul, Nat.cast_ofNat]

private lemma sq_three {n : ℕ} (h : Nat.Coprime 96 n) : (n : ZMod 3) ^ 2 = 1 := by
  have hn : ¬ 3 ∣ n := Nat.prime_three.coprime_iff_not_dvd.mp
    (h.of_dvd_left (by decide : 3 ∣ 96))
  have hne : n % 3 ≠ 0 := fun ht => hn (Nat.dvd_of_mod_eq_zero ht)
  have hc : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [← ZMod.natCast_mod n 3]
  rcases hc with h₁ | h₂
  · rw [h₁]; decide
  · rw [h₂]; decide

/-- A pure graph with trivial character forces the length modulo 96.
Here the input is a/b, the common root multiple is the product of s, and
w is the vector of cleared weights. The hypothesis about the character
is supplied by quadratic reciprocity for a cancelling split-prime graph. -/
theorem length_mod_ninety_six {V : Finset ι} {s : Finset ℕ} {w : ι → ℕ}
    {e : ℕ → Finset ι} {a b : ℕ}
    (hcop : ∀ p ∈ s, Nat.Coprime 96 p) (hsub : ∀ p ∈ s, e p ⊆ V)
    (hsize : ∀ p ∈ s, (e p).card = 2)
    (hw : ∀ i ∈ V, w i = ∏ p ∈ s.filter (fun p => i ∉ e p), p)
    (hjac : jacobiSym 2 (∏ p ∈ s, p) = 1)
    (hsum : b * (∑ i ∈ V, w i ^ 2) = a * (∏ p ∈ s, p) ^ 2) :
    a ≡ b * V.card [MOD 96] := by
  have hc : Nat.Coprime 96 (∏ p ∈ s, p) := Nat.coprime_prod_right_iff.mpr hcop
  have hcw (i) (hi : i ∈ V) : Nat.Coprime 96 (w i) := by
    rw [hw i hi]
    exact Nat.coprime_prod_right_iff.mpr fun p hp => hcop p (Finset.mem_filter.mp hp).1
  have hodd {n : ℕ} (h : Nat.Coprime 96 n) : Odd n :=
    Nat.coprime_two_left.mp (h.of_dvd_left (by decide : 2 ∣ 96))
  have he := dyadic_transfer (w := w) (v := fun _ => 1)
    (fun p hp => hodd (hcop p hp)) hsub hsize
    (fun p hp i hi => hodd (hcw i (hsub p hp hi))) (by simpa using hw)
  have h32 : (∑ i ∈ V, w i ^ 2) ≡ (∏ p ∈ s, p) ^ 2 * V.card [MOD 32] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa [hjac] using he
  have h3 : (∑ i ∈ V, w i ^ 2) ≡ (∏ p ∈ s, p) ^ 2 * V.card [MOD 3] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_pow, sq_three hc, one_mul,
      Nat.cast_sum]
    calc
      _ = ∑ _i ∈ V, (1 : ZMod 3) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Nat.cast_pow, sq_three (hcw i hi)]
      _ = _ := by simp
  have hc96 : (∑ i ∈ V, w i ^ 2) ≡ (∏ p ∈ s, p) ^ 2 * V.card [MOD 96] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 32 3)).mp ⟨h32, h3⟩
  apply Nat.ModEq.cancel_left_of_coprime (hc.pow_right 2)
  rw [mul_comm _ a, ← hsum, mul_left_comm]
  exact hc96.mul_left b

#print axioms dyadic_transfer
#print axioms length_mod_ninety_six

end OMA.PairDyadic

namespace OMA.PairFlux

variable {ι : Type*} [DecidableEq ι] {V : Finset ι} {s : Finset ℕ} {w : ι → ℕ}

/-- The discrepancy at two after stripping split cancelling primes is
determined by the endpoint symbols on the stripped weights. -/
theorem dyadic_boundary (hpr : ∀ p ∈ s, Nat.Prime p) (hsplit : ∀ p ∈ s, p % 4 = 1)
    (hsize : ∀ p ∈ s, (edge V w p).card = 2) (hcancel : ∀ p ∈ s, p ∣ ∑ i ∈ V, w i ^ 2)
    (hend : ∀ p ∈ s, ∀ i ∈ edge V w p, Odd (w i)) :
    (∑ i ∈ V, (w i : ZMod 32) ^ 2) =
      ((∏ p ∈ s, p : ℕ) : ZMod 32) ^ 2 * (∑ i ∈ V, (stripped s w i : ZMod 32) ^ 2) -
      8 * (1 - (boundary V s w : ZMod 32)) := by
  rw [← jacobi_boundary hpr hsplit hsize hcancel]
  apply PairDyadic.dyadic_transfer (e := edge V w) _ _ hsize hend (fun _ hi => weight_eq hpr hi)
  · exact fun p hp => Nat.odd_iff.mpr (by have := hsplit p hp; omega)
  · exact fun _ _ => Finset.filter_subset _ _

private theorem split_coprime {p : ℕ} (hp : Nat.Prime p) (hs : p % 4 = 1) :
    Nat.Coprime 96 p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hmin := hp.two_le
  rw [show 96 = 2 ^ 5 * 3 by decide] at hd
  rcases hp.dvd_mul.mp hd with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega

/-- For a reciprocal-square word with squarefree common root multiple
and no factors left after stripping, the input determines the length
modulo 96. No upper bound on the roots or the length is needed. -/
theorem terminal_length {q L a : ℕ} {n : ι → ℕ}
    (hq : q ≠ 0) (hL : L ≠ 0) (hdiv : ∀ i ∈ V, n i ∣ L)
    (hsum : (a : ℚ) / q = ∑ i ∈ V, 1 / (n i : ℚ)^2)
    (hpr : ∀ p ∈ s, Nat.Prime p) (hsplit : ∀ p ∈ s, p % 4 = 1)
    (hsize : ∀ p ∈ s, (edge V (fun i => L / n i) p).card = 2)
    (hc : ∀ p ∈ s, q * p ∣ L^2)
    (hprod : L = ∏ p ∈ s, p)
    (hpure : ∀ i ∈ V, stripped s (fun j => L / n j) i = 1) :
    a ≡ q * V.card [MOD 96] := by
  let w := fun i => L / n i
  have hj := terminal_boundary hq hL hdiv hsum hpr hsplit hsize hc
  have hb : boundary V s w = 1 := by
    refine Finset.prod_eq_one fun p _ => ?_
    have he : (∏ i ∈ edge V w p, stripped s w i) = 1 :=
      Finset.prod_eq_one fun i hi => hpure i (Finset.mem_filter.mp hi).1
    simp [he]
  refine PairDyadic.length_mod_ninety_six (w := w) (e := edge V w)
    (fun p hp => split_coprime (hpr p hp) (hsplit p hp)) (fun _ _ => Finset.filter_subset _ _)
    hsize ?_ (hj.trans hb) ?_
  · intro i hi
    have hr := weight_eq (w := w) hpr hi
    rw [hpure i hi, one_mul] at hr
    exact hr
  · rw [← hprod]
    exact square_clear hq hL hdiv hsum

/-- If all roots and the input denominator divide the same odd squarefree L,
and every prime of L sees exactly two nonzero cleared weights, the input
fixes the number of terms modulo 96. -/
theorem terminal_squarefree {q L a : ℕ} {n : ι → ℕ}
    (hq : q ≠ 0) (ho : Odd L) (hs : Squarefree L) (hqL : q ∣ L)
    (hdiv : ∀ i ∈ V, n i ∣ L)
    (hsum : (a : ℚ) / q = ∑ i ∈ V, 1 / (n i : ℚ)^2)
    (hsize : ∀ p ∈ L.primeFactors, (edge V (fun i => L / n i) p).card = 2) :
    a ≡ q * V.card [MOD 96] := by
  have hpr : ∀ p ∈ L.primeFactors, Nat.Prime p := fun _ hp => (Nat.mem_primeFactors.mp hp).1
  have hc (p) (hp : p ∈ L.primeFactors) : q * p ∣ L ^ 2 := by
    rw [sq]
    exact Nat.mul_dvd_mul hqL (Nat.mem_primeFactors.mp hp).2.1
  have hsplit (p) (hp : p ∈ L.primeFactors) : p % 4 = 1 :=
    edge_split (hpr p hp) (ho.of_dvd_nat (Nat.mem_primeFactors.mp hp).2.1)
      (hsize p hp) (square_cancellation hq hs.ne_zero hdiv hsum (hc p hp))
  refine terminal_length hq hs.ne_zero hdiv hsum hpr hsplit hsize hc
    (Nat.prod_primeFactors_of_squarefree hs).symm ?_
  intro i hi
  have hd : L / n i ∣ L := Nat.div_dvd_of_dvd (hdiv i hi)
  have hs' := Squarefree.squarefree_of_dvd hd hs
  have he : L.primeFactors.filter (fun p => p ∣ L / n i) = (L / n i).primeFactors := by
    ext p
    rw [Finset.mem_filter]
    exact ⟨fun h => Nat.mem_primeFactors.mpr ⟨hpr p h.1, h.2, hs'.ne_zero⟩,
      fun h => ⟨Nat.primeFactors_mono hd hs.ne_zero h, (Nat.mem_primeFactors.mp h).2.1⟩⟩
  unfold stripped
  rw [he, Nat.prod_primeFactors_of_squarefree hs', Nat.div_self (Nat.pos_of_ne_zero hs'.ne_zero)]

#print axioms dyadic_boundary
#print axioms terminal_length
#print axioms terminal_squarefree

end OMA.PairFlux

namespace OMA.PairFlux

open Erdos282

/-- Four greedy roots realize the hypotheses of terminal_squarefree.
The analogous congruence with 192 in place of 96 fails. -/
theorem sharp_graph :
    let L : ℕ := 274689818914457
    let V : Finset ℕ := {89, 8741, 353094893, L}
    Odd L ∧ Squarefree L ∧ (∀ n ∈ V, n ∣ L) ∧ V.card = 4 ∧
    (∀ p ∈ L.primeFactors, (edge V (fun n => L / n) p).card = 2) ∧
    (34682274500 : ℚ) / L = (∑ n ∈ V, 1 / (n : ℚ)^2) ∧
    34682274500 ≡ L * V.card [MOD 96] ∧ ¬ 34682274500 ≡ L * V.card [MOD 192] := by
  intro L V
  let s : Finset ℕ := {89, 8689, 8741, 40637}
  have hpr : ∀ p ∈ s, Nat.Prime p := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton]
    rintro p (rfl|rfl|rfl|rfl) <;> norm_num
  have hprod : L = ∏ p ∈ s, p := by norm_num [s,L]
  have hs : Squarefree L := by
    rw [hprod]
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp => (hpr p hp).squarefree
    intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hpr p hp) (hpr q hq)).mpr hne)
  have hfac : L.primeFactors = s := by rw [hprod, Nat.primeFactors_prod hpr]
  refine ⟨Nat.odd_iff.mpr (by norm_num [L]), hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [V,L]
  · norm_num [V,L]
  · rw [hfac]
    simp only [s, Finset.mem_insert, Finset.mem_singleton]
    rintro p (rfl|rfl|rfl|rfl) <;> norm_num [V,L,edge,Finset.filter_insert,Finset.filter_singleton]
  · norm_num [V,L]
  · norm_num [V,L,Nat.ModEq]
  · norm_num [V,L,Nat.ModEq]

private lemma square_digit {A : Set ℕ} {x : ℚ} (k : ℕ)
    (ha : A ⊆ {n | IsSquare n}) (hm : k^2 ∈ A)
    (hl : ((k - 1 : ℕ) : ℚ)^2 < 1/x) (hu : 1/x ≤ (k : ℚ)^2) :
    sInf {n : ℕ | n ∈ A ∧ 1/x ≤ (n : ℚ)} = k^2 := by
  apply IsLeast.csInf_eq
  refine ⟨⟨hm, by simpa using hu⟩, ?_⟩
  rintro n ⟨hn, ht⟩
  obtain ⟨j, rfl⟩ := ha hn
  have hh : (k - 1)^2 < j * j := by exact_mod_cast hl.trans_le ht
  rw [← sq] at hh ⊢
  apply Nat.pow_le_pow_left
  by_contra! h
  exact (not_le_of_gt hh) (Nat.pow_le_pow_left (by omega) _)

/-- The sharpness example follows the upstream least-unused-square rule.
Every intermediate remainder is specified. -/
theorem sharp_greedy :
    let r : ℚ := 34682274500 / 274689818914457
    let g := greedyUnitFractionRem {d | IsSquare d} r
    g 0 = r - 1/89^2 ∧ g 1 = r - 1/89^2 - 1/8741^2 ∧
    g 2 = 1/274689818914457^2 ∧ g 3 = 0 := by
  let A : Set ℕ := {d | IsSquare d}
  let B := A \ {89^2}
  let C := B \ {8741^2}
  let D := C \ {353094893^2}
  let r : ℚ := 34682274500/274689818914457
  let t := r - 1/89^2
  let u := t - 1/8741^2
  let v := u - 1/353094893^2
  have h₁ := square_digit (A := A) (x := r) 89 Set.Subset.rfl
    ⟨89, pow_two _⟩ (by norm_num [r]) (by norm_num [r])
  have h₂ := square_digit (A := B) (x := t) 8741 (fun _ h => h.1)
    ⟨⟨8741, pow_two _⟩, by norm_num⟩ (by norm_num [t,r]) (by norm_num [t,r])
  have h₃ := square_digit (A := C) (x := u) 353094893 (fun _ h => h.1.1)
    ⟨⟨⟨353094893, pow_two _⟩, by norm_num⟩, by norm_num⟩
    (by norm_num [u,t,r]) (by norm_num [u,t,r])
  have h₄ := square_digit (A := D) (x := v) 274689818914457 (fun _ h => h.1.1.1)
    ⟨⟨⟨⟨274689818914457, pow_two _⟩, by norm_num⟩, by norm_num⟩, by norm_num⟩
    (by norm_num [v,u,t,r]) (by norm_num [v,u,t,r])
  have hr : 0 < r := by norm_num [r]
  have ht : 0 < t := by norm_num [t,r]
  have hu : 0 < u := by norm_num [u,t,r]
  have hv : 0 < v := by norm_num [v,u,t,r]
  have hv' : v = 1/274689818914457^2 := by norm_num [v,u,t,r]
  change greedyUnitFractionRem A r 0 = t ∧ greedyUnitFractionRem A r 1 = u ∧
    greedyUnitFractionRem A r 2 = 1/274689818914457^2 ∧ greedyUnitFractionRem A r 3 = 0
  dsimp only [D,C,B,v,u,t] at h₂ h₃ h₄ ht hu hv hv' ⊢
  simp only [greedyUnitFractionRem, if_neg hr.not_ge, h₁, Nat.cast_pow, Nat.cast_ofNat,
    if_neg ht.not_ge, h₂, if_neg hu.not_ge, h₃, if_neg hv.not_ge, h₄]
  norm_num [r]

#print axioms sharp_graph
#print axioms sharp_greedy

end OMA.PairFlux
