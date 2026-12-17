import FormalConjectures.ErdosProblems.«282»

/-!
# Exact square-denominator transfer and an inverse certificate for Erdős 282

`square_transfer` tracks the normalization of a rational remainder through one
subtraction.  The natural denominator in this normalization is the least M with
M² times the remainder integral.  `disproof_of_orbit` connects a putative infinite
strict orbit to the exact upstream question.  The open declaration is used only
through its type.
-/

open Erdos282 Filter Real

namespace OMA.Transfer

/-- A minimal representation a/M². -/
def Minimal (a M : ℕ) : Prop := ∀ u : ℕ, u ∣ M → u^2 ∣ a → u = 1

/-- Existence of a normalized pair, by removing the largest common square. -/
theorem normalize (A L : ℕ) (hL : 0 < L) :
    ∃ d b N : ℕ, 0 < d ∧ 0 < N ∧ L = d*N ∧ A = d^2*b ∧ Minimal b N := by
  let P := fun u : ℕ => u ∣ L ∧ u^2 ∣ A
  let d := Nat.findGreatest P L
  have hP : P 1 := by simp [P]
  have hd : 0 < d := Nat.le_findGreatest (show 1 ≤ L from hL) hP
  have hp : P d := Nat.findGreatest_spec (show 1 ≤ L from hL) hP
  obtain ⟨N, hN⟩ := hp.1
  obtain ⟨b, hb⟩ := hp.2
  have hN0 : 0 < N := Nat.pos_of_ne_zero (by intro e; rw [e, mul_zero] at hN; omega)
  refine ⟨d, b, N, hd, hN0, hN, hb, ?_⟩
  intro u hu hv
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by intro e; rw [e, zero_dvd_iff] at hu; omega)
  have hdu : P (d*u) := by
    constructor
    · rw [hN]; exact Nat.mul_dvd_mul_left d hu
    · rw [hb, mul_pow]; exact Nat.mul_dvd_mul_left _ hv
  have hle : d*u ≤ d := Nat.le_findGreatest (Nat.le_of_dvd hL hdu.1) hdu
  by_contra! hne
  exact hle.not_gt (by simpa using Nat.mul_lt_mul_of_pos_left (show 1 < u by omega) hd)

/-- A minimal square denominator divides every square denominator of the same value. -/
theorem minimal_dvd {a b M N : ℕ} (hM : 0 < M) (ha : Minimal a M)
    (heq : a*N^2 = b*M^2) : M ∣ N := by
  obtain ⟨u,v,hcop,hu,hv⟩ := Nat.exists_coprime M N
  generalize hg : M.gcd N = g at hu hv
  have hg0 : 0 < g := Nat.pos_of_ne_zero (by intro e; rw [e, mul_zero] at hu; omega)
  have hdiv : u^2 ∣ a*v^2 := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < g^2 by positivity)
    rw [show g^2*(a*v^2) = a*N^2 by rw [hv]; ring, heq, hu]
    exact ⟨b, by ring⟩
  have hu1 := ha u ⟨g,hu⟩ ((hcop.pow 2 2).dvd_of_dvd_mul_right hdiv)
  rw [hu1, one_mul] at hu
  exact ⟨v, by rw [hu,hv]; ring⟩

/-- Every denominator adjustment in a step comes from the common part g. -/
theorem cancellation {a M g m e b d : ℕ} (ha : Minimal a M)
    (hM : M = m*g) (hc : e.Coprime m) (hd : d ∣ M*e)
    (heq : a*e^2 = m^2 + d^2*b) :
    d.Coprime (m*e) ∧ d ∣ g ∧ b.Coprime e := by
  have hde : d.Coprime e := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hpe
    have hpm : p^2 ∣ m^2 := by
      apply (Nat.dvd_add_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpd 2) b)).mp
      rw [← heq]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpe 2) a
    exact hp.not_dvd_one (by
      rw [← hc.gcd_eq_one]
      exact Nat.dvd_gcd hpe ((Nat.pow_dvd_pow_iff two_ne_zero).mp hpm))
  have hdm : d.Coprime m := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hpm
    have hpa : p^2 ∣ a*e^2 := by
      rw [heq]
      exact dvd_add (pow_dvd_pow_of_dvd hpm 2)
        (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpd 2) b)
    have hpe := Nat.Coprime.of_dvd_left hpd hde
    exact hp.ne_one (ha p (hpm.trans ⟨g,hM⟩) ((hpe.pow 2 2).dvd_of_dvd_mul_right hpa))
  have hdg : d ∣ g := by
    apply hdm.dvd_of_dvd_mul_left
    rw [← hM]
    exact hde.dvd_of_dvd_mul_right hd
  refine ⟨hdm.mul_right hde, hdg, ?_⟩
  apply Nat.coprime_of_dvd
  intro p hp hpb hpe
  have hpm : p ∣ m^2 := by
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_right hpb (d^2))).mp
    rw [← heq]
    exact dvd_mul_of_dvd_right (dvd_pow hpe two_ne_zero) a
  exact hp.not_dvd_one (by
    rw [← hc.gcd_eq_one]
    exact Nat.dvd_gcd hpe (hp.dvd_of_dvd_pow hpm))

/-- Exact transition. Write n=e g, M=m g, gcd(e,m)=1. The next numerator b and
square-denominator root N satisfy d² b = a e² − m² and d N = M e. In particular,
the factor d removed in normalization divides g and is coprime to m e. -/
theorem square_transfer {a M n : ℕ} (hM : 0 < M) (hn : 0 < n) (ha : Minimal a M)
    (hstep : M^2 < a*n^2) :
    ∃ g e m d b N : ℕ,
      g = n.gcd M ∧ n = e*g ∧ M = m*g ∧ e.Coprime m ∧
      0 < d ∧ 0 < b ∧ 0 < N ∧ Minimal b N ∧
      d.Coprime (m*e) ∧ d ∣ g ∧ b.Coprime e ∧
      M*e = d*N ∧ a*e^2 = m^2 + d^2*b ∧
      (a:ℚ)/M^2 - 1/(n:ℚ)^2 = (b:ℚ)/N^2 := by
  obtain ⟨e,m,hc,he,hm⟩ := Nat.exists_coprime n M
  let g := n.gcd M
  change n = e*g at he
  change M = m*g at hm
  have he0 : 0 < e := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at he; omega)
  have hlt : m^2 < a*e^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := g^2)
    rw [hm,he] at hstep
    linarith only [hstep]
  obtain ⟨d,b,N,hd,hN,hl,hb,hbmin⟩ := normalize (a*e^2 - m^2) (M*e) (by positivity)
  have hmain : a*e^2 = m^2 + d^2*b := by omega
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hb; omega)
  obtain ⟨hdc,hdg,hbc⟩ := cancellation ha hm hc ⟨N,hl⟩ hmain
  refine ⟨g,e,m,d,b,N,rfl,he,hm,hc,hd,hb0,hN,hbmin,hdc,hdg,hbc,hl,hmain,?_⟩
  have hcross : a*n^2*N^2 = M^2*N^2 + b*M^2*n^2 := by
    calc
      _ = (a*e^2)*(g^2*N^2) := by rw [he]; ring
      _ = (m*g)^2*N^2 + b*(d*N)^2*g^2 := by rw [hmain]; ring
      _ = _ := by rw [← hm, ← hl, he]; ring
  have hcast : (a:ℚ)*n^2*N^2 = (M:ℚ)^2*N^2 + b*M^2*n^2 := by exact_mod_cast hcross
  field_simp
  linarith only [hcast]

/-- If the incoming numerator a=p² is square and n is an ordinary nonterminal
greedy choice, the next normalized numerator b satisfies n < p² b. -/
theorem square_numerator_growth {n p M e m g d b : ℕ}
    (hn : 1 < n) (hM0 : 0 < M) (he : n = e*g) (hm : M = m*g)
    (hdg : d ∣ g) (hlo : M < p*n) (hhi : p*(n-1) < M)
    (hmain : p^2*e^2 = m^2 + d^2*b) : n < p^2*b := by
  have hg : 0 < g := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hm; omega)
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hm; omega)
  have hlt : m < p*e := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    rw [he,hm] at hlo
    linarith only [hlo]
  have hgp : g < p := by
    have h1 : g*(m+1) ≤ g*(p*e) := Nat.mul_le_mul_left _ hlt
    have h2 : p*(n-1)+p = p*n := by rw [← Nat.mul_succ, show (n-1).succ = n by omega]
    rw [hm] at hhi
    rw [he] at h2 hhi
    linarith only [hhi,h1,h2]
  have hbound : p*e < d^2*b := by
    have h1 : (m+1)*(p*e) ≤ (p*e)*(p*e) := Nat.mul_le_mul_right _ hlt
    have h2 : m*m < m*(p*e) := Nat.mul_lt_mul_of_pos_left hlt hm0
    linarith only [hmain,h1,h2]
  calc
    n = g*e := by rw [he]; ring
    _ ≤ p*e := Nat.mul_le_mul_right _ hgp.le
    _ < d^2*b := hbound
    _ ≤ p^2*b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ((Nat.le_of_dvd hg hdg).trans hgp.le) 2)


/-- Strict ordinary inequalities select the prescribed square among the unused
squares. An elementary least-element argument, following OMA.step in prior-sq.lean. -/
theorem least_square {A : Set ℕ} {x : ℚ} {k : ℕ}
    (ha : A ⊆ {n | IsSquare n}) (hmem : k^2 ∈ A) (hk : 1 < k)
    (hx : 1/(k:ℚ)^2 < x) (hm : x < 1/((k:ℚ)-1)^2) :
    sInf {n : ℕ | n ∈ A ∧ 1/x ≤ (n:ℚ)} = k^2 := by
  have hkr : 1 < (k : ℚ) := by exact_mod_cast hk
  have hp : 0 < x := lt_trans (by positivity) hx
  apply IsLeast.csInf_eq
  refine ⟨⟨hmem, ?_⟩, ?_⟩
  · push_cast
    rw [div_le_iff₀ hp, mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hx |>.le
  · rintro n ⟨hn, hl⟩
    obtain ⟨j, rfl⟩ := ha hn
    rw [← pow_two] at hl ⊢
    by_contra! h
    have hj : j < k := by nlinarith
    have hj' : (j : ℚ) + 1 ≤ k := by exact_mod_cast hj
    have hsq : (j : ℚ)^2 ≤ ((k : ℚ) - 1)^2 := by
      gcongr
      linarith
    push_cast at hl
    have ht := (div_le_iff₀ hp).mp hl
    have hu := (lt_div_iff₀ (by positivity)).mp hm
    nlinarith [mul_le_mul_of_nonneg_right hsq hp.le]

/-- A rational inverse certificate computes the upstream recursion at every
index. The input on entry to index i is r i. -/
theorem orbit_rem (r : ℕ → ℚ) (n : ℕ → ℕ) (hinj : Function.Injective n)
    (hn : ∀ j, 1 < n j) (hlo : ∀ j, 1/(n j:ℚ)^2 < r j)
    (hhi : ∀ j, r j < 1/((n j:ℚ)-1)^2)
    (hstep : ∀ j, r j - 1/(n j:ℚ)^2 = r (j+1))
    (i t : ℕ) (A : Set ℕ) (ha : A ⊆ {k | IsSquare k})
    (hmem : ∀ j, i ≤ j → (n j)^2 ∈ A) :
    greedyUnitFractionRem A (r i) t = r (i+t+1) := by
  induction t generalizing A i
  all_goals
    have hp : 0 < r i := lt_trans (by have := hn i; positivity) (hlo i)
    have hselect := least_square ha (hmem i le_rfl) (hn i) (hlo i) (hhi i)
    rw [greedyUnitFractionRem, if_neg hp.not_ge]
    simp only [hselect, Nat.cast_pow, hstep]
  case succ t ih =>
    rw [show i+(t+1)+1 = i+1+t+1 by omega]
    apply ih (i+1) _ (fun _ h => ha h.1)
    intro j hj
    refine ⟨hmem j (by omega), ?_⟩
    change (n j)^2 ≠ (n i)^2
    intro h
    have hj' : n j = n i := by nlinarith
    have := hinj hj'
    omega

/-- A single infinite strict rational orbit would disprove the upstream
statement. The hypothesis about the input can be checked just at index 0. -/
theorem disproof_of_orbit (r : ℕ → ℚ) (n : ℕ → ℕ) (hinj : Function.Injective n)
    (hn : ∀ j, 1 < n j) (hlo : ∀ j, 1/(n j:ℚ)^2 < r j)
    (hhi : ∀ j, r j < 1/((n j:ℚ)-1)^2)
    (hstep : ∀ j, r j - 1/(n j:ℚ)^2 = r (j+1))
    (hw : (r 0:ℝ) ∈ Set.Ico 0 (π^2/6-1) ∪ Set.Ico 1 (π^2/6)) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  intro h
  obtain ⟨t, ht⟩ := (h (r 0) hw).exists
  have hh := orbit_rem r n hinj hn hlo hhi hstep 0 t _ Set.Subset.rfl
    (fun j _ => ⟨n j, pow_two _⟩)
  rw [hh] at ht
  exact (lt_trans (by have := hn (0+t+1); positivity : (0:ℚ) < 1/(n (0+t+1):ℚ)^2)
    (hlo (0+t+1))).ne' ht


/-- Two integers with a sufficiently small difference of squares coincide. -/
theorem no_short_gap {x y : ℤ} (h : |x^2-y^2| < x+y) : x = y := by
  rw [sq_sub_sq, abs_mul] at h
  by_contra hne
  have hxy : 0 < x+y := lt_of_le_of_lt (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h
  have hxy' : 1 ≤ |x-y| := by have := abs_pos.mpr (sub_ne_zero.mpr hne); omega
  rw [abs_of_pos hxy] at h
  exact h.not_ge (by simpa using mul_le_mul_of_nonneg_left hxy' hxy.le)

/-- A completed-square gap test. Here s=(u/v)² is the current reciprocal defect,
t is the next one and m is the next root. The test only requires a size bound on t. -/
theorem gap_rigidity {n m u v : ℕ} {t : ℚ} (hu : 0 < u) (hv : 0 < v)
    (hstep : (m:ℚ)^2 = n^4/((u:ℚ)/v)^2 - n^2 + t)
    (hsmall : |4*(u:ℚ)^2*v^2*t - u^4| < 2*(v:ℚ)^2*n^2 - u^2) :
    2*u*v*m + u^2 = 2*v^2*n^2 ∧ t = ((u:ℚ)/v)^2/4 := by
  let x : ℤ := 2*(u:ℤ)*v*m
  let y : ℤ := 2*(v:ℤ)^2*n^2 - u^2
  have hident : (x:ℚ)^2 - (y:ℚ)^2 = 4*(u:ℚ)^2*v^2*t - u^4 := by
    unfold x y
    push_cast
    rw [mul_pow _ (m:ℚ), hstep]
    field_simp
    ring
  have hgap : |x^2-y^2| < x+y := by
    have hsmall' : |(x:ℚ)^2 - (y:ℚ)^2| < (y:ℚ) := by
      rw [hident]
      unfold y
      push_cast
      exact hsmall
    have hsmall'' : |x^2-y^2| < y := by exact_mod_cast hsmall'
    have hx : 0 ≤ x := by unfold x; positivity
    omega
  have hxy := no_short_gap hgap
  have hz : 4*(u:ℚ)^2*v^2*t - u^4 = 0 := by rw [← hident, hxy, sub_self]
  constructor
  · unfold x y at hxy
    exact_mod_cast eq_sub_iff_add_eq.mp hxy
  · field_simp
    apply mul_left_cancel₀ (show (u:ℚ)^2 ≠ 0 by positivity)
    linarith only [hz]

/-- For a reduced square root u/v, integrality of the midpoint requires an even
integer u/v. Consequently successive rigid defects can only halve the root
finitely often. -/
theorem rigid_integral {n m u v : ℕ} (hc : u.Coprime v)
    (heq : 2*u*v*m + u^2 = 2*v^2*n^2) : v = 1 ∧ 2 ∣ u := by
  have hv : v ∣ u^2 := by
    apply (Nat.dvd_add_right (show v ∣ 2*u*v*m from ⟨2*u*m, by ring⟩)).mp
    rw [heq]
    exact ⟨2*v*n^2, by ring⟩
  have hv1 : v = 1 := Nat.eq_one_of_dvd_one (by
    have hg : (u^2).gcd v = 1 := (hc.pow_left 2).gcd_eq_one
    rw [← hg]; exact Nat.dvd_gcd hv (dvd_refl _))
  have hu : 2 ∣ u^2 := by
    apply (Nat.dvd_add_right (show 2 ∣ 2*u*v*m from ⟨u*v*m, by ring⟩)).mp
    rw [heq]
    exact ⟨v^2*n^2, by ring⟩
  exact ⟨hv1, Nat.prime_two.dvd_of_dvd_pow hu⟩

/-- The reciprocal defect is measured immediately before the indicated choice. -/
def defect (n : ℕ) (r : ℚ) : ℚ := (n:ℚ)^2 - 1/r

/-- The exact recurrence for consecutive reciprocal defects. -/
theorem defect_step {n : ℕ} {r : ℚ} (hn : 0 < n) (hr : 1/(n:ℚ)^2 < r) (m : ℕ) :
    (m:ℚ)^2 = n^4 / defect n r - n^2 + defect m (r - 1/(n:ℚ)^2) := by
  have hr0 : 0 < r := lt_trans (by positivity) hr
  have hd : 0 < (n:ℚ)^2 - 1/r := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ hr0, mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hr
  have ht : 0 < r - 1/(n:ℚ)^2 := sub_pos.mpr hr
  have hne : (n:ℚ)^2*r - 1 ≠ 0 := by
    have := (div_lt_iff₀ (by positivity)).mp hr
    linarith
  unfold defect
  field_simp
  ring

/-- One rigid transition from an integral square defect forces the next
square root to be an integer exactly half as large. -/
theorem rigid_halving {s t : ℚ} {n m u : ℕ} (hu : 0 < u) (hs : s = (u:ℚ)^2)
    (hstep : (m:ℚ)^2 = n^4/s - n^2 + t)
    (hsmall : |4*s*t - s^2| < 2*(n:ℚ)^2 - s) :
    ∃ w : ℕ, 0 < w ∧ u = 2*w ∧ t = (w:ℚ)^2 := by
  have h4 : ((u:ℚ)^2)^2 = (u:ℚ)^4 := by ring
  obtain ⟨hmid, ht⟩ := gap_rigidity (n := n) (m := m) (t := t) hu
    (show 0 < (1:ℕ) by decide) (by simpa [hs] using hstep)
    (by simpa [hs,h4] using hsmall)
  obtain ⟨w, hw⟩ := (rigid_integral (Nat.coprime_one_right _) hmid).2
  refine ⟨w, by omega, hw, ?_⟩
  rw [ht,hw]
  push_cast
  ring

/-- A finite interval of k consecutive small defects requires at least k
factors of 2 in the initial integral square root. -/
theorem dyadic_window (s : ℕ → ℚ) (n : ℕ → ℕ) {u : ℕ} (hu : 0 < u)
    (hs : s 0 = (u:ℚ)^2) (k : ℕ)
    (hstep : ∀ i < k, (n (i+1):ℚ)^2 = (n i:ℚ)^4/s i - (n i:ℚ)^2 + s (i+1))
    (hsmall : ∀ i < k, |4*s i*s (i+1) - (s i)^2| < 2*(n i:ℚ)^2 - s i) :
    ∃ w : ℕ, 0 < w ∧ u = 2^k*w ∧ s k = (w:ℚ)^2 := by
  induction k with
  | zero => exact ⟨u,hu,by simp,hs⟩
  | succ k ih =>
    obtain ⟨v,hv,hvu,hvk⟩ := ih (fun i hi => hstep i (by omega))
      (fun i hi => hsmall i (by omega))
    obtain ⟨w, hw, hev, htw⟩ := rigid_halving hv hvk (hstep k k.lt_succ_self)
      (hsmall k k.lt_succ_self)
    refine ⟨w, hw, ?_, htw⟩
    rw [hvu, hev, pow_succ, mul_assoc]

/-- A positive integral square defect forces a large defect expression
somewhere ahead. This statement applies directly to rational subtraction orbits. -/
theorem defect_escape (r : ℕ → ℚ) (n : ℕ → ℕ) {u : ℕ} (hu : 0 < u)
    (hn : ∀ j, 0 < n j) (hlo : ∀ j, 1/(n j:ℚ)^2 < r j)
    (hstep : ∀ j, r j - 1/(n j:ℚ)^2 = r (j+1))
    (hs : defect (n 0) (r 0) = (u:ℚ)^2) (k : ℕ) (hk : ¬ 2^k ∣ u) :
    let s := fun i => defect (n i) (r i)
    ∃ i < k, 2*(n i:ℚ)^2 - s i ≤ |4*s i*s (i+1) - (s i)^2| := by
  intro s
  by_contra! hsmall
  have hrec (i : ℕ) (_ : i < k) :
      (n (i+1):ℚ)^2 = (n i:ℚ)^4/s i - (n i:ℚ)^2 + s (i+1) := by
    have h := defect_step (hn i) (hlo i) (n (i+1))
    rw [hstep] at h
    exact h
  obtain ⟨w,_,hw,_⟩ := dyadic_window s n hu hs k hrec hsmall
  exact hk ⟨w,hw⟩

/-- In a normalized transfer the defect has squareclass b/a. -/
theorem normalized_defect {a M n e m g d b : ℕ} (ha : 0 < a) 
    (he : n = e*g) (hm : M = m*g) (hmain : a*e^2 = m^2 + d^2*b) :
    (a:ℚ) * defect n ((a:ℚ)/M^2) = ((g:ℚ)*d)^2*b := by
  have hcross : a*n^2 = M^2 + (g*d)^2*b := by
    rw [he,hm,mul_pow,← mul_assoc,hmain]
    ring
  have hcast : (a:ℚ)*n^2 = (M:ℚ)^2 + ((g:ℚ)*d)^2*b := by exact_mod_cast hcross
  unfold defect
  field_simp
  linarith only [hcast]

/-- The factor gcd(n,M) controls each denominator transition along a chain.
This finite product is exact and uses the single initial denominator M 0. -/
theorem denominator_telescope (M n g d : ℕ → ℕ) (k : ℕ)
    (h : ∀ i < k, M i * n i = g i * d i * M (i+1)) :
    M 0 * (∏ i ∈ Finset.range k, n i) =
      (∏ i ∈ Finset.range k, g i * d i) * M k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc,
      ih (fun i hi => h i (by omega)), mul_assoc, h k k.lt_succ_self]
    ring

/-- The product of defects, modulo squares, is the quotient of the final and
initial remainders. This is independent of any denominator normalization. -/
theorem defect_telescope (r : ℕ → ℚ) (n : ℕ → ℕ) (k : ℕ)
    (hn : ∀ i < k, 0 < n i) (hr : ∀ i < k, 0 < r i)
    (h : ∀ i < k, r i - 1/(n i:ℚ)^2 = r (i+1)) :
    r 0 * (∏ i ∈ Finset.range k, defect (n i) (r i)) =
      (∏ i ∈ Finset.range k, (n i:ℚ))^2 * r k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : r k * defect (n k) (r k) = (n k:ℚ)^2 * r (k+1) := by
      have := hn k k.lt_succ_self
      have := hr k k.lt_succ_self
      rw [← h k k.lt_succ_self, defect]
      field_simp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc,
      ih (fun i hi => hn i (by omega)) (fun i hi => hr i (by omega))
        (fun i hi => h i (by omega)), mul_assoc, hstep, mul_pow, mul_assoc]

end OMA.Transfer
