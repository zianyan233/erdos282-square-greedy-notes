import FormalConjectures.ErdosProblems.«282»

/-!
# An exact three-root classification for greedy reciprocal squares

For roots ab, ac, bc the sum has denominator dividing abc precisely when
a² + b² + c² = kabc for a natural number k. Vieta descent bounds k, while
the two ordinary greedy cuts squeeze the conjugate d = kab - c from
opposite sides. This yields complete classifications under three denominator
conditions, including the squarefree reduced case (only 3/10, 3/65 and
3/442). Trace uses the exact upstream greedy recursion with deletions.
-/

namespace OMA.Markov

variable {a b c k : ℕ}

/-- Vieta descent on the sum of the three coordinates. -/
theorem coefficient_le_three (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (h : a^2 + b^2 + c^2 = k*a*b*c) : k ≤ 3 := by
  by_contra! hk
  suffices aux : ∀ n : ℕ, ∀ x y z : ℕ, x+y+z = n → 0 < x → x ≤ y → y ≤ z →
      x^2 + y^2 + z^2 = k*x*y*z → False from aux _ _ _ _ rfl ha hab hbc h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y z hn hx hxy hyz heq
    have hlt : z < k*x*y := by
      apply Nat.lt_of_mul_lt_mul_right (a := z)
      nlinarith
    let d := k*x*y - z
    have hs : z + d = k*x*y := by dsimp [d]; omega
    have hd : 0 < d := by dsimp [d]; omega
    have hp : z*d = x^2 + y^2 := by
      linarith only [heq, congrArg (fun u => u*z) hs]
    have hdy : d < y := by
      by_contra! hyd
      have hkx : 4 ≤ k*x := by nlinarith
      have ht := Nat.mul_le_mul_right (y^2) hkx
      have hy2 := Nat.pow_le_pow_left hxy 2
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hyz
      obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hyd
      rw [hu, hv] at hp hs
      nlinarith only [ht, hp, hy2, congrArg (fun w => w*y) hs,
        Nat.zero_le (u*v), show 0 < y^2 from pow_pos (by omega) _]
    have hnew : x^2 + y^2 + d^2 = k*x*y*d := by
      linarith only [hp, congrArg (fun u => u*d) hs]
    rcases le_total d x with hdx | hxd
    · exact ih (d+x+y) (by omega) d x y rfl hd hdx hxy (by linarith only [hnew])
    · exact ih (x+d+y) (by omega) x d y rfl hx hxd hdy.le (by linarith only [hnew])

private theorem pred_square {x : ℕ} (hx : 0 < x) : (x-1)^2 + 2*x = x^2 + 1 := by
  cases x with
  | zero => omega
  | succ n => rw [Nat.succ_sub_one]; ring

/-- An exact sum with both ordinary greedy upper cuts after clearing
denominators. The lower cuts hold automatically by positivity. -/
def Cuts (a b c k : ℕ) : Prop :=
  a^2 + b^2 + c^2 = k*a*b*c ∧
  k*(a*b-1)^2 < a*b*c ∧
  (a^2+b^2)*(a*c-1)^2 < (a*b*c)^2

/-- The conjugate to the largest coordinate has small size at a greedy stop. -/
theorem squeeze (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : Cuts a b c k) :
    ∃ d : ℕ, c + d = k*a*b ∧ c*d = a^2 + b^2 ∧ a^3 < 2*d ∧ d < 2*k := by
  obtain ⟨heq, hfirst, hsecond⟩ := hc
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hlt : c < k*a*b := by
    apply Nat.lt_of_mul_lt_mul_right (a := c)
    nlinarith
  let d := k*a*b - c
  have hs : c + d = k*a*b := by dsimp [d]; omega
  have hp : c*d = a^2 + b^2 := by
    linarith only [heq, congrArg (fun u => u*c) hs]
  refine ⟨d, hs, hp, ?_, ?_⟩
  · have hsmall : d*(a*c-1)^2 < a^2*b^2*c := by
      apply Nat.lt_of_mul_lt_mul_left (a := c)
      rw [← mul_assoc, hp]
      linarith only [hsecond]
    apply Nat.lt_of_mul_lt_mul_right (a := a*c)
    linarith only [hsmall, Nat.zero_le d, congrArg (fun u => d*u) (pred_square (Nat.mul_pos ha hc)),
      congrArg (fun u => u*a^2*c) hp]
  · apply Nat.lt_of_mul_lt_mul_right (a := a*b)
    linarith only [hfirst, Nat.zero_le k, congrArg (fun u => k*u) (pred_square (Nat.mul_pos ha hb)),
      congrArg (fun u => u*a*b) hs]

/-- Ordered edge labels and numerator for the four candidate triples. -/
def Catalogue (a b c k : ℕ) : Prop :=
  k = 3 ∧ ((a = 1 ∧ b = 2 ∧ c = 5) ∨
           (a = 1 ∧ b = 5 ∧ c = 13) ∨
           (a = 1 ∧ b = 13 ∧ c = 34) ∨
           (a = 2 ∧ b = 29 ∧ c = 169))

private theorem bounded_table :
    ∀ x : Fin 3, ∀ y : Fin 31, ∀ d : Fin 6,
    0 < x.val → x.val < y.val → x.val^3 < 2*d.val → y.val + d.val < 3*x.val*y.val →
    x.val^2 + y.val^2 + d.val^2 = 3*x.val*y.val*d.val →
    Catalogue x.val y.val (3*x.val*y.val-d.val) 3 := by
  unfold Catalogue
  decide +kernel

/-- Exhaustion of the integral points selected by the two greedy cuts. -/
theorem cuts_iff (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    Cuts a b c k ↔ Catalogue a b c k := by
  constructor
  · intro hc
    have hk := coefficient_le_three ha hab.le hbc.le hc.1
    obtain ⟨d, hs, hp, hdlo, hdhi⟩ := squeeze ha hab hbc hc
    have ha' : a < 3 := by
      by_contra! h
      have := Nat.pow_le_pow_left h 3
      norm_num at this
      omega
    have hnew : a^2 + b^2 + d^2 = k*a*b*d := by
      linarith only [hp, congrArg (fun u => u*d) hs]
    have hk3 : k = 3 := by
      by_contra h
      have ha1 : a = 1 := by
        by_contra h'
        have h2 : a = 2 := by omega
        rw [h2] at hdlo
        norm_num at hdlo
        omega
      rw [ha1] at hnew
      have h2 : k ≤ 2 := by omega
      nlinarith only [hnew, Nat.mul_le_mul_right (b*d) h2, two_mul_le_add_sq b d]
    subst k
    have hb' : b < 31 := by
      have hb : b ≤ 3*a*d := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
        nlinarith
      have hd : d ≤ 5 := by omega
      have ha2 : a ≤ 2 := by omega
      nlinarith only [hb, Nat.mul_le_mul ha2 hd]
    have ht := bounded_table ⟨a, ha'⟩ ⟨b, hb'⟩ ⟨d, by omega⟩ ha hab hdlo (by dsimp; omega) hnew
    change Catalogue a b (3*a*b-d) 3 at ht
    rwa [show 3*a*b-d = c by omega] at ht
  · rintro ⟨rfl, ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩ <;>
      norm_num [Cuts]

#print axioms coefficient_le_three
#print axioms squeeze
#print axioms cuts_iff


variable {m n r g t K : ℕ}

/-- Rational root test for the monic quadratic of nr/m. -/
private theorem monic_dvd {x y : ℕ} (hm : 0 < m)
    (h : x^2 + m^2*y = K*m*x) : m ∣ x := by
  obtain ⟨u,v,hcop,hu,hv⟩ := Nat.exists_coprime m x
  generalize he : m.gcd x = z at hu hv
  have hz : 0 < z := by
    by_contra! h'
    rw [show z = 0 by omega, mul_zero] at hu
    omega
  have hred : v^2 + u^2*y = K*u*v := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < z^2 by positivity)
    rw [hu, hv] at h
    linarith only [h]
  have hd : u ∣ v^2 := by
    have hterm : u ∣ u^2*y := dvd_mul_of_dvd_left (dvd_pow dvd_rfl two_ne_zero) _
    apply (Nat.dvd_add_left hterm).mp
    rw [hred]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h1 : u = 1 := Nat.eq_one_of_dvd_one ((hcop.pow_right 2).dvd_of_dvd_mul_left
    (by simpa using hd : u ∣ v^2*1))
  rw [hu, hv, h1, one_mul]
  exact dvd_mul_left _ _

/-- The single divisibility implicit in the cleared sum forces an edge
description with a common multiplier g. -/
theorem triangular_form (hm : 0 < m) (hmn : m < n) (hnr : n < r)
    (h : (n*r)^2 + (m*r)^2 + (m*n)^2 = K*(m*n*r)) :
    ∃ g a b c : ℕ, 0 < g ∧ 0 < a ∧ a < b ∧ b < c ∧
      m = g*a*b ∧ n = g*a*c ∧ r = g*b*c ∧ K = g*(a^2+b^2+c^2) ∧
      (m.lcm n).lcm r = g*a*b*c := by
  have hn : 0 < n := by omega
  have hr : 0 < r := by omega
  have hd1 : m ∣ n*r := monic_dvd (K := K) (y := n^2+r^2) hm (by linarith only [h])
  have hd2 : n ∣ m*r := monic_dvd (K := K) (y := m^2+r^2) hn (by linarith only [h])
  have hd3 : r ∣ m*n := monic_dvd (K := K) (y := m^2+n^2) hr (by linarith only [h])
  let L := (m.lcm n).lcm r
  have hL : 0 < L := Nat.lcm_pos (Nat.lcm_pos hm hn) hr
  have h1 : L ∣ n*r := Nat.lcm_dvd (Nat.lcm_dvd hd1 (dvd_mul_right _ _)) (dvd_mul_left _ _)
  have h2 : L ∣ m*r := Nat.lcm_dvd (Nat.lcm_dvd (dvd_mul_right _ _) hd2) (dvd_mul_left _ _)
  have h3 : L ∣ m*n := Nat.lcm_dvd (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)) hd3
  have hsq : L * L ∣ m*n*r := by
    change L * ((m.lcm n).lcm r) ∣ _
    rw [← Nat.lcm_mul_left, ← Nat.lcm_mul_left]
    refine Nat.lcm_dvd (Nat.lcm_dvd ?_ ?_) ?_
    · exact (Nat.mul_dvd_mul_right h1 m).trans (by rw [show n*r*m = m*n*r by ring])
    · exact (Nat.mul_dvd_mul_right h2 n).trans (by rw [show m*r*n = m*n*r by ring])
    · exact Nat.mul_dvd_mul_right h3 r
  obtain ⟨g,hg⟩ := hsq
  obtain ⟨a,ha⟩ : r ∣ L := Nat.dvd_lcm_right _ _
  obtain ⟨b,hb⟩ : n ∣ L := (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
  obtain ⟨c,hc⟩ : m ∣ L := (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
  have hg0 : 0 < g := by
    have ht : 0 < m*n*r := by positivity
    rw [hg] at ht
    exact Nat.pos_of_mul_pos_left ht
  have ha0 : 0 < a := Nat.pos_of_mul_pos_left (show 0 < r*a by rwa [← ha])
  have em : m = g*a*b := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hn hr)
    calc
      _ = L * L * g := by rw [← hg]; ring
      _ = (r*a)*(n*b)*g := by rw [← ha, ← hb]
      _ = _ := by ring
  have en : n = g*a*c := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm hr)
    calc
      _ = L * L * g := by rw [← hg]; ring
      _ = (r*a)*(m*c)*g := by rw [← ha, ← hc]
      _ = _ := by ring
  have er : r = g*b*c := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm hn)
    calc
      _ = L * L * g := hg
      _ = (n*b)*(m*c)*g := by rw [← hb, ← hc]
      _ = _ := by ring
  have hab : a < b := Nat.lt_of_mul_lt_mul_left (a := g*c) (by linarith only [hnr,en,er])
  have hbc : b < c := Nat.lt_of_mul_lt_mul_left (a := g*a) (by linarith only [hmn,em,en])
  refine ⟨g,a,b,c,hg0,ha0,hab,hbc,em,en,er,?_,?_⟩
  case refine_2 =>
    change L = _
    rw [ha,er]
    ring
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (g*a*b)*(g*a*c)*(g*b*c) by positivity)
  rw [em,en,er] at h
  linarith only [h]

/-- A small square denominator also controls the common multiplier. -/
private theorem factor_squares (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : (g * (a^2+b^2+c^2))^2 = t * ((g*a*b)*(g*a*c)*(g*b*c))) :
    ∃ k : ℕ, a^2+b^2+c^2 = k*a*b*c ∧ g ∣ k^2 := by
  have he' : (a^2+b^2+c^2)^2 = t*g*(a*b*c)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < g^2 by positivity)
    linarith only [he]
  have hd : a*b*c ∣ a^2+b^2+c^2 := by
    apply (Nat.pow_dvd_pow_iff two_ne_zero).mp
    rw [he']
    exact dvd_mul_left _ _
  obtain ⟨k,hk⟩ := hd
  refine ⟨k, by linarith only [hk], ?_⟩
  rw [hk, mul_pow] at he'
  have ht : k^2 = t*g := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (a*b*c)^2 by positivity)
    linarith only [he']
  rw [ht]
  exact dvd_mul_left _ _

#print axioms triangular_form
#print axioms factor_squares


private theorem unscale {u v : ℕ} (hg : 0 < g) (h : u * (g*m-1)^2 < g^2*v) :
    u * (m-1)^2 < v := by
  have ht : g*(m-1) ≤ g*m-1 := by rw [Nat.mul_sub, mul_one]; omega
  apply Nat.lt_of_mul_lt_mul_left (a := g^2)
  linarith only [h, Nat.mul_le_mul_left u (Nat.pow_le_pow_left ht 2)]

private theorem scale_one (hcat : Catalogue a b c k) (hdiv : g ∣ k^2)
    (h1 : k*(g*a*b-1)^2 < g^2*a*b*c)
    (h2 : (a^2+b^2)*(g*a*c-1)^2 < g^2*(a*b*c)^2) : g = 1 := by
  obtain ⟨rfl, htr⟩ := hcat
  have hgle := Nat.le_of_dvd (show 0 < 3^2 by decide) hdiv
  norm_num at hgle
  have ht : ∀ z : Fin 10, z.val ∣ 3^2 → z.val = 1 ∨ z.val = 3 ∨ z.val = 9 := by
    decide +kernel
  rcases ht ⟨g, by omega⟩ hdiv with h|h|h
  · exact h
  all_goals
    dsimp at h
    rw [h] at h1 h2
    rcases htr with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      norm_num at h1 <;> norm_num at h2

/-- The catalogue stated in terms of actual roots. -/
def Roots (m n r : ℕ) : Prop :=
  (m = 2 ∧ n = 5 ∧ r = 10) ∨ (m = 5 ∧ n = 13 ∧ r = 65) ∨
  (m = 13 ∧ n = 34 ∧ r = 442) ∨ (m = 58 ∧ n = 338 ∧ r = 4901)

private theorem scaled_cuts (hg : 0 < g) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (heq : a^2 + b^2 + c^2 = k*a*b*c)
    (hu : g*(a^2+b^2+c^2)*(g*a*b-1)^2 < (g*a*b)*(g*a*c)*(g*b*c))
    (hv : ((g*a*c)^2+(g*b*c)^2)*(g*a*c-1)^2 < ((g*a*c)*(g*b*c))^2) :
    Catalogue a b c k ∧ k*(g*a*b-1)^2 < g^2*a*b*c ∧
      (a^2+b^2)*(g*a*c-1)^2 < g^2*(a*b*c)^2 := by
  rw [heq] at hu
  have h1 : k*(g*a*b-1)^2 < g^2*a*b*c := by
    apply Nat.lt_of_mul_lt_mul_left (a := g*a*b*c)
    linarith only [hu]
  have h2 : (a^2+b^2)*(g*a*c-1)^2 < g^2*(a*b*c)^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := g^2*c^2)
    linarith only [hv]
  have hcat : Catalogue a b c k := by
    apply (cuts_iff ha hab hbc).mp
    refine ⟨heq, unscale hg ?_, unscale hg ?_⟩
    · simpa only [mul_assoc] using h1
    · simpa only [mul_assoc] using h2
  exact ⟨hcat, h1, h2⟩

/-- A root-only test. The integer K is mnr times the sum of the
three reciprocal squares and t is mnr times its square. -/
theorem integral_triples (hm : 0 < m) (hmn : m < n) (hnr : n < r)
    (h : (n*r)^2 + (m*r)^2 + (m*n)^2 = K*(m*n*r)) (ht : K^2 = t*(m*n*r))
    (hu : K*(m-1)^2 < m*n*r) (hv : (n^2+r^2)*(n-1)^2 < (n*r)^2) : Roots m n r := by
  obtain ⟨g,a,b,c,hg,ha,hab,hbc,em,en,er,eK,_⟩ := triangular_form hm hmn hnr h
  rw [em,en,er,eK] at ht hu
  rw [en,er] at hv
  obtain ⟨k, heq, hd⟩ := factor_squares hg ha (by omega) (by omega) ht
  obtain ⟨hcat,h1,h2⟩ := scaled_cuts hg ha hab hbc heq hu hv
  have hg1 := scale_one hcat hd h1 h2
  rw [em,en,er,hg1]
  rcases hcat.2 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    norm_num [Roots]

/-- Ordinary upper cuts on the first two subtractions and an exact sum. -/
def Ordinary (m n r : ℕ) (x : ℚ) : Prop :=
  x = 1/(m:ℚ)^2 + (1/(n:ℚ)^2 + 1/(r:ℚ)^2) ∧
  x < 1/(↑(m-1 : ℕ) : ℚ)^2 ∧
  1/(n:ℚ)^2 + 1/(r:ℚ)^2 < 1/(↑(n-1 : ℕ) : ℚ)^2

private theorem tests (hm : 1 < m) (hmn : m < n) (hnr : n < r)
    (h : Ordinary m n r ((K:ℚ)/(↑(m*n*r : ℕ) : ℚ))) :
    (n*r)^2 + (m*r)^2 + (m*n)^2 = K*(m*n*r) ∧ K*(m-1)^2 < m*n*r ∧
      (n^2+r^2)*(n-1)^2 < (n*r)^2 := by
  have hn : 0 < n := by omega
  have hr : 0 < r := by omega
  have hm1 : 0 < m-1 := by omega
  have hn1 : 0 < n-1 := by omega
  obtain ⟨hsum,h1,h2⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · push_cast at hsum
    field_simp at hsum
    have hc : ((n:ℚ)*r)^2 + ((m:ℚ)*r)^2 + ((m:ℚ)*n)^2 = (K:ℚ)*(m*n*r) := by
      linarith only [hsum]
    exact_mod_cast hc
  · rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at h1
    exact_mod_cast h1
  · field_simp at h2
    have hc : ((n:ℚ)^2+r^2)*(↑(n-1 : ℕ):ℚ)^2 < ((n:ℚ)*r)^2 := by
      linarith only [h2]
    exact_mod_cast hc

/-- All ordinary triples with squared input denominator dividing the product
of the three roots. No assumption on prime powers in the roots is needed. -/
theorem classify {p q : ℕ} (hm : 1 < m) (hmn : m < n) (hnr : n < r)
    (h : Ordinary m n r ((p : ℚ) / q)) (hd : q^2 ∣ m*n*r) : Roots m n r := by
  have hm0 : 0 < m := by omega
  have hn : 0 < n := by omega
  have hr : 0 < r := by omega
  obtain ⟨u,hu⟩ := hd
  have hqu : 0 < q^2*u := by rw [← hu]; positivity
  have huz : 0 < u := Nat.pos_of_mul_pos_left hqu
  have hq : 0 < q := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hqu)
  let K := p*q*u
  have hrat : (p:ℚ)/q = (K:ℚ)/(↑(m*n*r : ℕ) : ℚ) := by
    rw [hu]
    dsimp [K]
    push_cast
    field_simp
  rw [hrat] at h
  obtain ⟨h0,h1,h2⟩ := tests hm hmn hnr h
  refine integral_triples (t := p^2*u) hm0 hmn hnr h0 ?_ h1 h2
  dsimp [K]
  rw [hu]
  ring

#print axioms integral_triples
#print axioms classify

open Erdos282

/-- Denominator selected by the upstream recursion. -/
noncomputable def pick (A : Set ℕ) (x : ℚ) :=
  sInf {d : ℕ | d ∈ A ∧ 1/x ≤ (d : ℚ)}

/-- The actual three remainders, including the equality specifying the
first subtraction. -/
def Trace (m n r : ℕ) (x : ℚ) : Prop :=
  x = 1/(m:ℚ)^2 + (1/(n:ℚ)^2 + 1/(r:ℚ)^2) ∧
  greedyUnitFractionRem {d | IsSquare d} x 0 = 1/(n:ℚ)^2 + 1/(r:ℚ)^2 ∧
  greedyUnitFractionRem {d | IsSquare d} x 1 = 1/(r:ℚ)^2 ∧
  greedyUnitFractionRem {d | IsSquare d} x 2 = 0

private theorem pick_of_rem {A : Set ℕ} {x y : ℚ} (hx : 0 < x)
    (hs : x = 1/(m:ℚ)^2 + y) (hr : greedyUnitFractionRem A x 0 = y) :
    pick A x = m^2 := by
  rw [greedyUnitFractionRem, if_neg hx.not_ge] at hr
  change x - 1/(pick A x : ℚ) = y at hr
  have h : 1/(pick A x : ℚ) = 1/(m:ℚ)^2 := by linarith only [hr, hs]
  rw [one_div, one_div, inv_inj] at h
  exact_mod_cast h

private theorem upper_of_pick {A : Set ℕ} {x : ℚ} (hm : 1 < m)
    (hx : 0 < x) (hmem : (m-1)^2 ∈ A) (h : pick A x = m^2) :
    x < 1/(↑(m-1 : ℕ) : ℚ)^2 := by
  by_contra! hu
  have hm1 : 0 < m-1 := by omega
  have hd : (m-1)^2 ∈ {d : ℕ | d ∈ A ∧ 1/x ≤ (d:ℚ)} := by
    refine ⟨hmem, ?_⟩
    rw [div_le_iff₀ hx, mul_comm, Nat.cast_pow]
    exact (div_le_iff₀ (by positivity)).mp hu
  have hle : pick A x ≤ (m-1)^2 := Nat.sInf_le hd
  rw [h] at hle
  exact (Nat.pow_lt_pow_left (show m-1 < m by omega) two_ne_zero).not_ge hle

/-- In a three-step word adjacency of the first two roots cannot
destroy the ordinary upper bound, even though the predecessor was used. -/
private theorem adjacent {x : ℚ} (hm : 1 < m) (hn : n = m+1) (hnr : n < r)
    (hs : x = 1/(m:ℚ)^2 + (1/(n:ℚ)^2 + 1/(r:ℚ)^2))
    (hu : x < 1/(↑(m-1 : ℕ) : ℚ)^2) :
    1/(n:ℚ)^2 + 1/(r:ℚ)^2 < 1/(↑(n-1 : ℕ) : ℚ)^2 := by
  rw [show n-1 = m by omega]
  by_cases h4 : 4 ≤ m
  · have hm' : 4 ≤ (m : ℚ) := by exact_mod_cast h4
    have hm1 : 0 < m-1 := by omega
    have ht : 1/(↑(m-1 : ℕ) : ℚ)^2 ≤ 2/(m:ℚ)^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_sub (by omega), Nat.cast_one]
      nlinarith
    linarith only [hu, ht, hs, show 2/(m:ℚ)^2 = 1/(m:ℚ)^2 + 1/(m:ℚ)^2 by ring]
  · have hr : 1/(r:ℚ)^2 ≤ 1/((m:ℚ)+2)^2 := by
      have hl : (m : ℚ)+2 ≤ r := by exact_mod_cast (show m+2 ≤ r by omega)
      gcongr
    subst n
    interval_cases m <;> norm_num at hr ⊢ <;> linarith

/-- The first root has no forbidden predecessor. If the next root is
adjacent, the preceding estimate supplies the missing inequality. -/
theorem ordinary_of_trace {x : ℚ} (hm : 1 < m) (hmn : m < n) (hnr : n < r)
    (h : Trace m n r x) : Ordinary m n r x := by
  obtain ⟨hs, h0, h1, _⟩ := h
  have hn : 0 < n := by omega
  have hr : 0 < r := by omega
  have hx : 0 < x := by rw [hs]; positivity
  have hy : 0 < 1/(n:ℚ)^2 + 1/(r:ℚ)^2 := by positivity
  have hp := pick_of_rem hx hs h0
  have hu := upper_of_pick (A := {d | IsSquare d}) hm hx ⟨m-1, pow_two _⟩ hp
  refine ⟨hs, hu, ?_⟩
  by_cases he : n = m+1
  · exact adjacent hm he hnr hs hu
  rw [greedyUnitFractionRem, if_neg hx.not_ge] at h1
  have hs' : x - 1/(m:ℚ)^2 = 1/(n:ℚ)^2 + 1/(r:ℚ)^2 := by linarith only [hs]
  unfold pick at hp
  simp only [hp, Nat.cast_pow, hs'] at h1
  have hp2 := pick_of_rem (m := n) hy rfl h1
  exact upper_of_pick (A := {d | IsSquare d} \ {m^2}) (m := n) (by omega) hy
    ⟨⟨n-1,pow_two _⟩,(Nat.pow_lt_pow_left (show m < n-1 by omega) two_ne_zero).ne'⟩ hp2

#print axioms ordinary_of_trace


private theorem pick_square {A : Set ℕ} {x : ℚ}
    (ha : A ⊆ {d | IsSquare d}) (hm : 1 < m) (hmem : m^2 ∈ A)
    (hl : 1/(m:ℚ)^2 ≤ x) (hu : x < 1/(↑(m-1 : ℕ) : ℚ)^2) : pick A x = m^2 := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hl
  have hm' : 0 < m-1 := by omega
  apply IsLeast.csInf_eq
  refine ⟨⟨hmem, ?_⟩, ?_⟩
  · rw [div_le_iff₀ hx, mul_comm, Nat.cast_pow]
    exact (div_le_iff₀ (by positivity)).mp hl
  rintro d ⟨hd, hx'⟩
  obtain ⟨j, rfl⟩ := ha hd
  rw [← pow_two] at hx' ⊢
  by_contra! h
  have hj : j < m := by nlinarith
  have hs : (j:ℚ)^2 ≤ (↑(m-1 : ℕ) : ℚ)^2 := by
    exact_mod_cast Nat.pow_le_pow_left (show j ≤ m-1 by omega) 2
  rw [div_le_iff₀ hx, Nat.cast_pow] at hx'
  rw [lt_div_iff₀ (by positivity)] at hu
  linarith only [hx', hu, mul_le_mul_of_nonneg_right hs hx.le]

/-- Every ordinary three-root pattern is an actual trace, with both
previous choices removed at the third step. -/
theorem trace_of_ordinary {x : ℚ} (hm : 1 < m) (hmn : m < n) (hnr : n < r)
    (h : Ordinary m n r x) : Trace m n r x := by
  obtain ⟨hs,hu,hv⟩ := h
  let A := {d : ℕ | IsSquare d}
  let B := A \ {m^2}
  let C := B \ {n^2}
  let y := 1/(n:ℚ)^2 + 1/(r:ℚ)^2
  let z := 1/(r:ℚ)^2
  have hn : 1 < n := by omega
  have hr : 1 < r := by omega
  have hr1 : 0 < r-1 := by omega
  have hx : 0 < x := by rw [hs]; positivity
  have hy : 0 < y := by unfold y; positivity
  have hz : 0 < z := by unfold z; positivity
  have h0 := pick_square (A:=A) Set.Subset.rfl hm ⟨m,pow_two _⟩
    (by rw [hs]; exact le_add_of_nonneg_right hy.le) hu
  have hnB : n^2 ∈ B := ⟨⟨n,pow_two _⟩,(Nat.pow_lt_pow_left hmn two_ne_zero).ne'⟩
  have h1 := pick_square (A:=B) (x:=y) (fun _ hd => hd.1) hn hnB
    (le_add_of_nonneg_right hz.le) hv
  have hrC : r^2 ∈ C :=
    ⟨⟨⟨r,pow_two _⟩,(Nat.pow_lt_pow_left (hmn.trans hnr) two_ne_zero).ne'⟩,
      (Nat.pow_lt_pow_left hnr two_ne_zero).ne'⟩
  have h2 := pick_square (A:=C) (x:=z) (fun _ hd => hd.1.1) hr hrC le_rfl (by
    unfold z
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast Nat.pow_lt_pow_left (show r-1 < r by omega) two_ne_zero)
  have hs1 : x - 1/(m:ℚ)^2 = y := by unfold y; linarith only [hs]
  have hs2 : y - 1/(n:ℚ)^2 = z := by unfold y z; ring
  refine ⟨hs, ?_⟩
  change greedyUnitFractionRem A x 0 = y ∧ greedyUnitFractionRem A x 1 = z ∧
    greedyUnitFractionRem A x 2 = 0
  dsimp only [pick,B,C] at h0 h1 h2
  simp only [greedyUnitFractionRem, if_neg hx.not_ge, h0, Nat.cast_pow, hs1, if_neg hy.not_ge,
    h1, hs2, if_neg hz.not_ge, h2, show 1/(r:ℚ)^2 = z from rfl, sub_self, and_self]

/-- Exact upstream classification with a divisibility condition on the
input denominator. Each listed rational is in lowest terms. -/
theorem trace_iff {p q : ℕ} (hm : 1 < m) (hmn : m < n) (hnr : n < r)
    (hd : q^2 ∣ m*n*r) :
    Trace m n r ((p : ℚ)/q) ↔
      (m = 2 ∧ n = 5 ∧ r = 10 ∧ (p : ℚ)/q = 3/10) ∨
      (m = 5 ∧ n = 13 ∧ r = 65 ∧ (p : ℚ)/q = 3/65) ∨
      (m = 13 ∧ n = 34 ∧ r = 442 ∧ (p : ℚ)/q = 3/442) ∨
      (m = 58 ∧ n = 338 ∧ r = 4901 ∧ (p : ℚ)/q = 3/9802) := by
  constructor
  · intro h
    have ho := ordinary_of_trace hm hmn hnr h
    have hx := ho.1
    rcases classify hm hmn hnr ho hd with
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      rw [hx] <;> norm_num
  · intro h
    apply trace_of_ordinary hm hmn hnr
    rcases h with
      ⟨rfl,rfl,rfl,hx⟩ | ⟨rfl,rfl,rfl,hx⟩ | ⟨rfl,rfl,rfl,hx⟩ | ⟨rfl,rfl,rfl,hx⟩ <;>
      rw [hx] <;> norm_num [Ordinary]

#print axioms trace_of_ordinary
#print axioms trace_iff

/-- The relaxed denominator condition also permits the common scaling
of (5,13,65) by 2. -/
def PairRoots (m n r : ℕ) : Prop :=
  Roots m n r ∨ (m = 10 ∧ n = 26 ∧ r = 130)

private theorem final_scales (hg : 0 < g) (ha : 0 < a) (hab : a < b)
    (hcat : Catalogue a b c k) (h1 : k*(g*a*b-1)^2 < g^2*a*b*c)
    (h2 : (a^2+b^2)*(g*a*c-1)^2 < g^2*(a*b*c)^2) :
    PairRoots (g*a*b) (g*a*c) (g*b*c) := by
  obtain ⟨rfl,htr⟩ := hcat
  have hb : 0 < b := by omega
  have h6 : g < 6 := by
    have he := pred_square (show 0 < g*a*b by positivity)
    by_contra! hge
    rcases htr with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      nlinarith only [hge,he,h1]
  rcases htr with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    interval_cases g <;> norm_num at h1 <;> norm_num at h2 <;> norm_num [PairRoots, Roots]

/-- The condition that the denominator divide every pair product
permits exactly five patterns. -/
theorem pair_classify {p q : ℕ} (hm : 1 < m) (hmn : m < n) (hnr : n < r)
    (h : Ordinary m n r ((p : ℚ) / q))
    (hmn' : q ∣ m*n) (hmr' : q ∣ m*r) (hnr' : q ∣ n*r) : PairRoots m n r := by
  have hm0 : 0 < m := by omega
  have hn : 0 < n := by omega
  have hr : 0 < r := by omega
  obtain ⟨u,hu⟩ := (show q ∣ m*n*r from dvd_mul_of_dvd_left hmn' r)
  have hqu : 0 < q*u := by rw [← hu]; positivity
  have hu0 : 0 < u := Nat.pos_of_mul_pos_left hqu
  have hq : 0 < q := Nat.pos_of_mul_pos_right hqu
  let K := p*u
  have hrat : (p:ℚ)/q = (K:ℚ)/(↑(m*n*r : ℕ) : ℚ) := by
    rw [hu]
    dsimp [K]
    push_cast
    field_simp
  rw [hrat] at h
  obtain ⟨h0,h1,h2⟩ := tests hm hmn hnr h
  obtain ⟨g,a,b,c,hg,ha,hab,hbc,em,en,er,eK,hL⟩ := triangular_form hm0 hmn hnr h0
  have hdiv : (m.lcm n).lcm r ∣ u := by
    refine Nat.lcm_dvd (Nat.lcm_dvd ?_ ?_) ?_
    · apply Nat.dvd_of_mul_dvd_mul_left hq
      rw [← hu, show m*n*r = (n*r)*m by ring]
      exact Nat.mul_dvd_mul_right hnr' _
    · apply Nat.dvd_of_mul_dvd_mul_left hq
      rw [← hu, show m*n*r = (m*r)*n by ring]
      exact Nat.mul_dvd_mul_right hmr' _
    · apply Nat.dvd_of_mul_dvd_mul_left hq
      rw [← hu]
      exact Nat.mul_dvd_mul_right hmn' _
  have hK : (m.lcm n).lcm r ∣ K := dvd_mul_of_dvd_right hdiv p
  rw [hL,eK,show g*a*b*c = g*(a*b*c) by ring] at hK
  obtain ⟨k,hk⟩ := Nat.dvd_of_mul_dvd_mul_left hg hK
  rw [em,en,er,eK] at h1
  rw [en,er] at h2
  obtain ⟨hcat,hs,ht⟩ := scaled_cuts (k := k) hg ha hab hbc (by linarith only [hk]) h1 h2
  rw [em,en,er]
  exact final_scales hg ha hab hcat hs ht

/-- A finite trace with every pair carrying the denominator can begin
no later than root 58. All five possibilities occur in the upstream rule. -/
theorem pair_trace_iff {p q : ℕ} (hm : 1 < m) (hmn : m < n) (hnr : n < r)
    (hmn' : q ∣ m*n) (hmr' : q ∣ m*r) (hnr' : q ∣ n*r) :
    Trace m n r ((p : ℚ)/q) ↔
      (m = 2 ∧ n = 5 ∧ r = 10 ∧ (p : ℚ)/q = 3/10) ∨
      (m = 5 ∧ n = 13 ∧ r = 65 ∧ (p : ℚ)/q = 3/65) ∨
      (m = 13 ∧ n = 34 ∧ r = 442 ∧ (p : ℚ)/q = 3/442) ∨
      (m = 58 ∧ n = 338 ∧ r = 4901 ∧ (p : ℚ)/q = 3/9802) ∨
      (m = 10 ∧ n = 26 ∧ r = 130 ∧ (p : ℚ)/q = 3/260) := by
  constructor
  · intro h
    have ho := ordinary_of_trace hm hmn hnr h
    have hx := ho.1
    have hc := pair_classify hm hmn hnr ho hmn' hmr' hnr'
    unfold PairRoots Roots at hc
    rcases hc with
      (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) | ⟨rfl,rfl,rfl⟩ <;>
      rw [hx] <;> norm_num
  · intro h
    apply trace_of_ordinary hm hmn hnr
    rcases h with
      ⟨rfl,rfl,rfl,hx⟩ | ⟨rfl,rfl,rfl,hx⟩ | ⟨rfl,rfl,rfl,hx⟩ | ⟨rfl,rfl,rfl,hx⟩ |
        ⟨rfl,rfl,rfl,hx⟩ <;>
      rw [hx] <;> norm_num [Ordinary]

#print axioms pair_classify
#print axioms pair_trace_iff

/-- For a squarefree reduced input denominator, divisibility by every
pair product is automatic. The argument only uses the exact sum. -/
theorem squarefree_pairs {p q : ℕ} (hm : 1 < m) (hmn : m < n) (hnr : n < r)
    (hc : Nat.Coprime p q) (hsf : Squarefree q)
    (hs : (p:ℚ)/q = 1/(m:ℚ)^2 + (1/(n:ℚ)^2 + 1/(r:ℚ)^2)) :
    q ∣ m*n ∧ q ∣ m*r ∧ q ∣ n*r := by
  have hq : 0 < q := Nat.pos_of_ne_zero hsf.ne_zero
  have hm0 : 0 < m := by omega
  have hn : 0 < n := by omega
  have hr : 0 < r := by omega
  have he : p*(m*n*r)^2 = q*((n*r)^2 + (m*r)^2 + (m*n)^2) := by
    field_simp at hs
    have he' : (p:ℚ)*((m:ℚ)*n*r)^2 =
        (q:ℚ)*(((n:ℚ)*r)^2 + ((m:ℚ)*r)^2 + ((m:ℚ)*n)^2) := by
      linarith only [hs]
    exact_mod_cast he'
  have hN : q ∣ m*n*r := by
    apply (hsf.dvd_pow_iff_dvd two_ne_zero).mp
    apply hc.symm.dvd_of_dvd_mul_left
    rw [he]
    exact dvd_mul_right _ _
  obtain ⟨u,hu⟩ := hN
  have hT : (n*r)^2 + (m*r)^2 + (m*n)^2 = (p*u)*(m*n*r) := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [← he,hu]
    ring
  obtain ⟨g,a,b,c,_,_,_,_,em,en,er,_,_⟩ := triangular_form hm0 hmn hnr hT
  have hN' : q ∣ m*n*r := ⟨u,hu⟩
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply (hsf.dvd_pow_iff_dvd two_ne_zero).mp
    apply hN'.trans
    rw [em,en,er]
  · exact ⟨g*a^2,by ring⟩
  · exact ⟨g*b^2,by ring⟩
  · exact ⟨g*c^2,by ring⟩

private theorem exclude_square {p q d j : ℕ} (hsf : Squarefree q)
    (hd : 0 < d) (hc : Nat.Coprime d 3) (hj : 1 < j) (hjd : j*j ∣ d)
    (h : (p:ℚ)/q = 3/(d:ℚ)) : False := by
  have hq : 0 < q := Nat.pos_of_ne_zero hsf.ne_zero
  have he : p*d = 3*q := by
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    exact_mod_cast h
  have hdiv : d ∣ q := hc.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_left _ _)
  have hu := hsf j (hjd.trans hdiv)
  rw [Nat.isUnit_iff] at hu
  omega

/-- The only three nontrivial length-three square greedy words at
squarefree reduced denominator, directly for the upstream remainders. -/
theorem squarefree_trace_iff {p q : ℕ} (hm : 1 < m) (hmn : m < n) (hnr : n < r)
    (hc : Nat.Coprime p q) (hsf : Squarefree q) :
    Trace m n r ((p : ℚ)/q) ↔
      (m = 2 ∧ n = 5 ∧ r = 10 ∧ (p : ℚ)/q = 3/10) ∨
      (m = 5 ∧ n = 13 ∧ r = 65 ∧ (p : ℚ)/q = 3/65) ∨
      (m = 13 ∧ n = 34 ∧ r = 442 ∧ (p : ℚ)/q = 3/442) := by
  constructor
  · intro h
    obtain ⟨h1,h2,h3⟩ := squarefree_pairs hm hmn hnr hc hsf h.1
    rcases (pair_trace_iff hm hmn hnr h1 h2 h3).mp h with a|b|c|e|f
    · exact .inl a
    · exact .inr (.inl b)
    · exact .inr (.inr c)
    · exfalso
      exact exclude_square (p := p) (d := 9802) (j := 13) hsf (by decide) (by decide)
        (by decide) (by decide) (by simpa using e.2.2.2)
    · exfalso
      exact exclude_square (p := p) (d := 260) (j := 2) hsf (by decide) (by decide)
        (by decide) (by decide) (by simpa using f.2.2.2)
  · intro h
    apply trace_of_ordinary hm hmn hnr
    rcases h with ⟨rfl,rfl,rfl,hx⟩ | ⟨rfl,rfl,rfl,hx⟩ | ⟨rfl,rfl,rfl,hx⟩ <;>
      rw [hx] <;> norm_num [Ordinary]

#print axioms squarefree_pairs
#print axioms squarefree_trace_iff


private theorem next_root {x : ℚ} {A : Set ℕ} (hx : 0 < x)
    (ha : A ⊆ {d | IsSquare d}) (D : ℕ) (hD : ∀ j : ℕ, D < j → j^2 ∈ A) :
    ∃ m : ℕ, m^2 ∈ A ∧ 1/x ≤ (m:ℚ)^2 ∧
      (∀ j ∈ A, 1/x ≤ (j:ℚ) → m^2 ≤ j) ∧
      greedyUnitFractionRem A x 0 = x - 1/(m:ℚ)^2 ∧
      ∀ t, greedyUnitFractionRem A x (t+1) =
        greedyUnitFractionRem (A \ {m^2}) (x-1/(m:ℚ)^2) t := by
  let S := {d : ℕ | d ∈ A ∧ 1/x ≤ (d : ℚ)}
  have hne : S.Nonempty := by
    obtain ⟨j,hj⟩ := exists_nat_gt (1/x)
    refine ⟨(D+j+1)^2, hD _ (by omega), hj.le.trans ?_⟩
    exact_mod_cast (show j ≤ (D+j+1)^2 by nlinarith [Nat.zero_le (D*j)])
  have hs : sInf S ∈ S := Nat.sInf_mem hne
  obtain ⟨m,hm⟩ := ha hs.1
  rw [← pow_two] at hm
  have hu : ∀ j ∈ A, 1/x ≤ (j:ℚ) → m^2 ≤ j :=
    fun j hja hj => hm ▸ Nat.sInf_le (s := S) (show j ∈ S from ⟨hja,hj⟩)
  rw [hm] at hs
  refine ⟨m, hs.1, by simpa using hs.2, hu, ?_, ?_⟩
  · rw [greedyUnitFractionRem, if_neg hx.not_ge]
    change x-1/((sInf S:ℕ):ℚ) = _
    rw [hm, Nat.cast_pow]
  · intro t
    rw [greedyUnitFractionRem, if_neg hx.not_ge]
    change greedyUnitFractionRem (A \ {sInf S}) (x-1/(↑(sInf S):ℚ)) t = _
    rw [hm, Nat.cast_pow]

/-- Read an ordered three-root trace directly from the two last
upstream remainder values, with no guessed sequence of labels. -/
theorem trace_exists {x : ℚ} (hx : x ∈ Set.Ioo 0 1)
    (hpos : 0 < greedyUnitFractionRem {d | IsSquare d} x 1)
    (hzero : greedyUnitFractionRem {d | IsSquare d} x 2 = 0) :
    ∃ m n r : ℕ, 1 < m ∧ m < n ∧ n < r ∧ Trace m n r x := by
  let A := {d : ℕ | IsSquare d}
  obtain ⟨m,_,hxm,hmin,hm0,hms⟩ :=
    next_root (A:=A) hx.1 Set.Subset.rfl 0 (fun j _ => ⟨j,pow_two _⟩)
  have hm : 1 < m := by
    have h1 : 1 < 1/x := (lt_div_iff₀ hx.1).mpr (by simpa using hx.2)
    have h2 : 1 < m^2 := by exact_mod_cast h1.trans_le hxm
    nlinarith
  have hy : 0 < x - 1/(m:ℚ)^2 := by
    have hp := hpos
    rw [hms 0] at hp
    by_contra! h
    rw [greedyUnitFractionRem, if_pos h] at hp
    exact lt_irrefl _ hp
  obtain ⟨n,hnA,hyn,hnmin,hn0,hns⟩ :=
    next_root (A:=A \ {m^2}) hy (fun _ h => h.1) m
      (fun j hj => ⟨⟨j,pow_two _⟩,(Nat.pow_lt_pow_left hj two_ne_zero).ne'⟩)
  have hmn : m < n := by
    have hl := hmin (n^2) hnA.1 (by
      rw [Nat.cast_pow]
      exact (one_div_le_one_div_of_le hy (sub_le_self _ (by positivity))).trans hyn)
    have hne : n^2 ≠ m^2 := hnA.2
    by_contra! hle
    exact hne (le_antisymm (Nat.pow_le_pow_left hle 2) hl)
  have h1 : greedyUnitFractionRem A x 1 = x-1/(m:ℚ)^2-1/(n:ℚ)^2 := (hms 0).trans hn0
  have hz : 0 < x-1/(m:ℚ)^2-1/(n:ℚ)^2 := h1 ▸ hpos
  obtain ⟨r,hrA,hzr,_,hr0,_⟩ :=
    next_root (A:=(A \ {m^2}) \ {n^2}) hz (fun _ h => h.1.1) n
      (fun j hj => ⟨⟨⟨j,pow_two _⟩,(Nat.pow_lt_pow_left (hmn.trans hj) two_ne_zero).ne'⟩,
        (Nat.pow_lt_pow_left hj two_ne_zero).ne'⟩)
  have hnr : n < r := by
    have hl := hnmin (r^2) hrA.1 (by
      rw [Nat.cast_pow]
      exact (one_div_le_one_div_of_le hz (sub_le_self _ (by positivity))).trans hzr)
    have hne : r^2 ≠ n^2 := hrA.2
    by_contra! hle
    exact hne (le_antisymm (Nat.pow_le_pow_left hle 2) hl)
  have hz' := hzero
  rw [hms 1,hns 0,hr0] at hz'
  refine ⟨m,n,r,hm,hmn,hnr,?_,?_,?_,hzero⟩
  · linarith only [hz']
  · rw [hm0]
    linarith only [hz']
  · rw [h1]
    linarith only [hz']

/-- Exact three-step stopping locus for all squarefree reduced denominators
in (0,1). This statement only refers to the upstream function. -/
theorem squarefree_three_iff {p q : ℕ}
    (hx : (p:ℚ)/q ∈ Set.Ioo 0 1) (hc : Nat.Coprime p q) (hsf : Squarefree q) :
    (0 < greedyUnitFractionRem {d | IsSquare d} ((p:ℚ)/q) 1 ∧
      greedyUnitFractionRem {d | IsSquare d} ((p:ℚ)/q) 2 = 0) ↔
      (p:ℚ)/q = 3/10 ∨ (p:ℚ)/q = 3/65 ∨ (p:ℚ)/q = 3/442 := by
  constructor
  · rintro ⟨hp,hz⟩
    obtain ⟨m,n,r,hm,hmn,hnr,ht⟩ := trace_exists hx hp hz
    rcases (squarefree_trace_iff hm hmn hnr hc hsf).mp ht with h|h|h
    · exact .inl h.2.2.2
    · exact .inr (.inl h.2.2.2)
    · exact .inr (.inr h.2.2.2)
  · have stop {m n r : ℕ} (hr : 0 < r) (h : Trace m n r ((p:ℚ)/q)) :
        0 < greedyUnitFractionRem {d | IsSquare d} ((p:ℚ)/q) 1 ∧
        greedyUnitFractionRem {d | IsSquare d} ((p:ℚ)/q) 2 = 0 :=
      ⟨by rw [h.2.2.1]; positivity, h.2.2.2⟩
    rintro (h|h|h)
    · exact stop (m:=2) (n:=5) (r:=10) (by decide)
        ((squarefree_trace_iff (by decide) (by decide) (by decide) hc hsf).mpr
          (.inl ⟨rfl,rfl,rfl,h⟩))
    · exact stop (m:=5) (n:=13) (r:=65) (by decide)
        ((squarefree_trace_iff (by decide) (by decide) (by decide) hc hsf).mpr
          (.inr (.inl ⟨rfl,rfl,rfl,h⟩)))
    · exact stop (m:=13) (n:=34) (r:=442) (by decide)
        ((squarefree_trace_iff (by decide) (by decide) (by decide) hc hsf).mpr
          (.inr (.inr ⟨rfl,rfl,rfl,h⟩)))

#print axioms trace_exists
#print axioms squarefree_three_iff


private theorem equal_roots {p q : ℕ} (hc : Nat.Coprime p q) (hsf : Squarefree q)
    (hm : 0 < m) (hn : 0 < n) (h : (p:ℚ)/q = 1/(m:ℚ)^2 + 1/(n:ℚ)^2) :
    m = n := by
  have hq : 0 < q := Nat.pos_of_ne_zero hsf.ne_zero
  have he : p*(m*n)^2 = q*(n^2 + m^2) := by
    field_simp at h
    have he' : (p:ℚ)*((m:ℚ)*n)^2 = (q:ℚ)*((n:ℚ)^2 + m^2) := by linarith only [h]
    exact_mod_cast he'
  have hd : q ∣ m*n := by
    apply (hsf.dvd_pow_iff_dvd two_ne_zero).mp
    apply hc.symm.dvd_of_dvd_mul_left
    rw [he]
    exact dvd_mul_right _ _
  obtain ⟨u, hu⟩ := hd
  have hK : n^2 + m^2 = p*u*m*n := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [←he, mul_assoc (p*u) m n, hu]
    ring
  exact Nat.dvd_antisymm (monic_dvd (K:=p*u) (y:=1) hm (by linarith only [hK]))
    (monic_dvd (K:=p*u) (y:=1) hn (by linarith only [hK]))

/-- A squarefree reduced denominator in (0,1) rules out stopping on
either of the first two subtractions. -/
theorem squarefree_second_pos {p q : ℕ}
    (hx : (p:ℚ)/q ∈ Set.Ioo 0 1) (hc : Nat.Coprime p q) (hsf : Squarefree q) :
    0 < greedyUnitFractionRem {d | IsSquare d} ((p:ℚ)/q) 1 := by
  let A := {d : ℕ | IsSquare d}
  obtain ⟨m,_,hxm,_,_,hms⟩ :=
    next_root (A:=A) hx.1 Set.Subset.rfl 0 (fun j _ => ⟨j,pow_two _⟩)
  have hm : 1 < m := by
    have h1 : 1 < 1/((p:ℚ)/q) := (lt_div_iff₀ hx.1).mpr (by simpa using hx.2)
    have h2 : 1 < m^2 := by exact_mod_cast h1.trans_le hxm
    nlinarith
  have hy : 0 < (p:ℚ)/q - 1/(m:ℚ)^2 := by
    apply sub_pos.mpr
    have hle : 1/(m:ℚ)^2 ≤ (p:ℚ)/q := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact (div_le_iff₀ hx.1).mp hxm
    apply hle.lt_of_ne
    intro he
    have hq : 0 < q := Nat.pos_of_ne_zero hsf.ne_zero
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul] at he
    have he' : q = p*m^2 := by exact_mod_cast he
    have hu : IsUnit m := hsf m ⟨p,by rw [he']; ring⟩
    rw [Nat.isUnit_iff] at hu
    omega
  obtain ⟨n,hnA,hyn,_,hn0,_⟩ :=
    next_root (A:=A \ {m^2}) hy (fun _ h => h.1) m
      (fun j hj => ⟨⟨j,pow_two _⟩,(Nat.pow_lt_pow_left hj two_ne_zero).ne'⟩)
  have hn : 0 < n := by
    have hpos := lt_of_lt_of_le (one_div_pos.mpr hy) hyn
    by_contra! h
    simp [show n = 0 by omega] at hpos
  rw [hms 0,hn0]
  apply sub_pos.mpr
  have hle : 1/(n:ℚ)^2 ≤ (p:ℚ)/q - 1/(m:ℚ)^2 := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ hy).mp hyn
  apply hle.lt_of_ne
  intro he
  have hm' : 0 < m := by omega
  have hmn := equal_roots hc hsf hm' hn (by linarith only [he])
  exact hnA.2 (congrArg (fun j => j^2) hmn.symm)

/-- The entire locus stopping within three subtractions on (0,1)
at squarefree reduced denominator. -/
theorem squarefree_by_three_iff {p q : ℕ}
    (hx : (p:ℚ)/q ∈ Set.Ioo 0 1) (hc : Nat.Coprime p q) (hsf : Squarefree q) :
    greedyUnitFractionRem {d | IsSquare d} ((p:ℚ)/q) 2 = 0 ↔
      (p:ℚ)/q = 3/10 ∨ (p:ℚ)/q = 3/65 ∨ (p:ℚ)/q = 3/442 := by
  rw [← squarefree_three_iff hx hc hsf, and_iff_right (squarefree_second_pos hx hc hsf)]

#print axioms squarefree_second_pos
#print axioms squarefree_by_three_iff

end OMA.Markov
