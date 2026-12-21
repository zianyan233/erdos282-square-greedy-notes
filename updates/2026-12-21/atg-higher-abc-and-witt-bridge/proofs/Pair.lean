import Window

/-!
# Exact three-term test at the boundary

The square class of the old numerator controls the odd powers in the
sum of the two primitive squares. The remaining radical of the primitive
roots is essential in the height comparison.
-/

open Real Filter UniqueFactorizationMonoid SqInertStrictOrbit SqWindow
noncomputable section
namespace SqPair

/-- K is the supplied log constant as a function of epsilon.
Only the inequality, without a computability assertion, is used. -/
def EffectiveABC (K : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ u v : ℕ, 0 < u → 0 < v → u.Coprime v →
    log ((u+v : ℕ) : ℝ) ≤ (1+ε) * log (radical (u*v*(u+v)) : ℕ) + K ε

variable {x y g A M b u : ℕ}

/-- Cancel the two common powers of g before applying any radical estimate. -/
theorem primitive (hg : 0 < g) (hc : x.Coprime y)
    (he : A * (x*g)^2 * (y*g)^2 = M^2 * ((x*g)^2+(y*g)^2)) :
    M^2 * (x^2+y^2) = A * (g*x*y)^2 ∧ x*y ∣ M := by
  have h : M^2 * (x^2+y^2) = A * (g*x*y)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < g^2 by positivity)
    linear_combination -he
  have hx : (x^2).Coprime (x^2+y^2) := by
    rw [add_comm, Nat.coprime_add_self_right]
    exact hc.pow _ _
  have hy : (y^2).Coprime (x^2+y^2) := by
    rw [Nat.coprime_add_self_right]
    exact hc.symm.pow _ _
  have hxy : ((x*y)^2).Coprime (x^2+y^2) := by rw [mul_pow]; exact hx.mul_left hy
  refine ⟨h, (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (hxy.dvd_of_dvd_mul_right ?_)⟩
  rw [h, mul_assoc g, mul_pow]
  exact ⟨A*g^2,by ring⟩

theorem boundary_equation {a m : ℕ} (ha : 0 < a) (hm : 0 < m) (h6 : 6 ≤ orbN a m 0)
    (i : ℕ) (hb : boundary a m (i+1)) :
    let n := orbN a m i
    let k := orbN a m (i+1) - 1
    orbA a m i * n^2 * k^2 = orbM a m i ^2 * (n^2 + k^2) := by
  intro n k
  have hn : 0 < n := orbN_pos ..
  have hk : 0 < k := by
    have := (orb_gap_two_of_ge_six ha h6 (i+1)).1
    unfold k
    omega
  have hM := orbM_pos (A₀ := a) hm i
  have h : (orbA a m i : ℚ)/(orbM a m i : ℚ)^2 = 1/(n:ℚ)^2 + 1/(k:ℚ)^2 := by
    change orbR a m i = 1/(orbN a m i:ℚ)^2 + 1/(k:ℚ)^2
    change orbR a m (i+1) = 1/(k:ℚ)^2 at hb
    rw [← hb, ← orbR_step ha hm]
    ring
  have he : (orbA a m i : ℚ) * (n:ℚ)^2 * (k:ℚ)^2 =
      (orbM a m i : ℚ)^2 * ((n:ℚ)^2 + (k:ℚ)^2) := by
    field_simp at h
    linarith only [h]
  exact_mod_cast he

/-- No minimality of M or choice of a squarefree representative is needed. -/
theorem square_class {C z : ℕ} (hm : 0 < M) (hc : 0 < C)
    (he : M^2 * C = A * z^2) (hu : A = u^2 * b) :
    (radical C)^2 ∣ C*b := by
  have h : M^2 * (C*b) = (u*b*z)^2 := by rw [← mul_assoc, he, hu]; ring
  have hd : M ∣ u*b*z := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (by rw [← h]; exact dvd_mul_right _ _)
  obtain ⟨d,hd⟩ := hd
  rw [hd, mul_pow] at h
  have heq := Nat.eq_of_mul_eq_mul_left (show 0 < M^2 by positivity) h
  have hrad : radical C ∣ d :=
    (exists_dvd_pow_iff_radical_dvd hc.ne').mp ⟨2, b, heq.symm⟩
  rw [heq]
  exact pow_dvd_pow_of_dvd hrad _

theorem pair_radical (hx : 0 < x) (hy : 0 < y) (hm : 0 < M)
    (he : M^2 * (x^2+y^2) = A * (g*x*y)^2) (hu : A = u^2 * b) :
    (radical (x^2*y^2*(x^2+y^2)))^2 ∣
      (radical (x*y))^2 * ((x^2+y^2)*b) := by
  rw [← mul_pow]
  have hd : radical ((x*y)^2 * (x^2+y^2)) ∣ radical (x*y) * radical (x^2+y^2) := by
    have hr := radical_mul_dvd (a := (x*y)^2) (b := x^2+y^2)
    rw [radical_pow _ (by decide : 2 ≠ 0)] at hr
    exact hr
  apply (pow_dvd_pow_of_dvd hd 2).trans
  rw [mul_pow]
  exact mul_dvd_mul (dvd_refl _) (square_class hm (by positivity) he hu)

/-- Even b = 1 need not give a power saving after replacing rad(xy) by xy. -/
theorem size_loss (hx : 0 < x) (hy : 0 < y) (hb : 0 < b) :
    x^2+y^2 ≤ 2*((x*y)^2*b) := by
  have h₁ : x^2 ≤ (x*y)^2 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hy) _
  have h₂ : y^2 ≤ (x*y)^2 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hx) _
  linarith [Nat.le_mul_of_pos_right ((x*y)^2) hb]

/-- The exact log excess of the three-term radical has no power loss.
The quotient D measures all repeated prime factors. -/
theorem exact_excess (hx : 0 < x) (hy : 0 < y) :
    let C := x^2+y^2
    let D := x*y*C / radical (x*y*C)
    log (radical (x^2*y^2*C) : ℕ) - log C = log (x*y : ℕ) - log D := by
  intro C D
  have hC : 0 < C := by unfold C; positivity
  have he : radical (x^2*y^2*C) = radical (x*y*C) := by
    have eq : ∀ r s : ℕ, 0 < r → 0 < s → radical (r^2*s) = radical (r*s) := by
      intro r s hr hs
      apply Nat.dvd_antisymm
      · apply (radical_dvd_radical (show r^2*s ∣ (r*s)^2 from
          ⟨s,by ring⟩) (by positivity)).trans
        rw [radical_pow _ (by decide : 2 ≠ 0)]
      exact radical_dvd_radical ⟨r, by ring⟩ (by positivity)
    rw [← mul_pow, eq _ _ (by positivity) hC]
  have hd : radical (x*y*C)*D = x*y*C := Nat.mul_div_cancel' radical_dvd_self
  have hd' : 0 < D := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hd
    exact (show 0 < x*y*C by positivity).ne hd
  have hl := congrArg (fun n : ℕ => log n) hd
  rw [Nat.cast_mul, Nat.cast_mul _ C, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at hl
  rw [he]
  linarith

theorem abc_budget {K : ℝ → ℝ} (habc : EffectiveABC K) {ε : ℝ} (hε : 0 < ε)
    (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) (hm : 0 < M) (hb : 0 < b)
    (he : M^2 * (x^2+y^2) = A * (g*x*y)^2) (hu : A = u^2 * b) :
    (1-ε) * log ((x^2+y^2 : ℕ) : ℝ) ≤
      (1+ε) * (2*log (radical (x*y) : ℕ) + log b) + 2*K ε := by
  have hs := habc ε hε (x^2) (y^2) (by positivity) (by positivity) (hc.pow _ _)
  have hr := Nat.le_of_dvd (by positivity) (pair_radical hx hy hm he hu)
  let C := x^2+y^2
  have hc' : 0 < C := by unfold C; positivity
  have hr' : ((radical (x^2*y^2*C) : ℕ) : ℝ)^2 ≤ ((radical (x*y) : ℕ) : ℝ)^2 * ((C:ℝ)*b) := by
    exact_mod_cast hr
  have h := log_le_log (by positivity) hr'
  rw [log_pow, log_mul (by positivity) (by positivity), log_pow,
    log_mul (by positivity) (by positivity)] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold C at h
  linarith only [hs,mul_le_mul_of_nonneg_left h (show 0 ≤ 1+ε by positivity)]

/-- A saving only on candidates passing the integer divisibility test.
It refers to the forward state and does not test the boundary equality. -/
def SavingOn (a m : ℕ) (G : ℕ → Prop) : Prop :=
  ∃ θ B : ℝ, θ < 1 ∧ ∀ᶠ i in atTop, G i → ∀ x y : ℕ,
    orbN a m i = x * orbG a m i →
    orbN a m (i+1) - 1 = y * orbG a m i →
    x*y ∣ orbM a m i →
    ∃ u b : ℕ, 0 < b ∧ orbA a m i = u^2 * b ∧
      2*log (radical (x*y) : ℕ) + log b ≤ θ*log (x^2+y^2 : ℕ) + B

def PairSaving (a m : ℕ) : Prop := SavingOn a m (fun _ => True)

theorem cofactor_height {a m : ℕ} (ha : 0 < a) (h6 : 6 ≤ orbN a m 0)
    (i : ℕ) (hn : orbN a m i = x*g) (hk : orbN a m (i+1)-1 = y*g) :
    X a m i ≤ log 16 + log (x^2+y^2 : ℕ) := by
  have hf := (orb_gap_two_of_ge_six ha h6 i).1
  have hf' := (orb_gap_two_of_ge_six ha h6 (i+1)).1
  have hg : g ≤ orbN a m i := Nat.le_of_dvd (by omega) ⟨x,hn.trans (mul_comm ..)⟩
  have hle : orbN a m (i+1) ≤ 2 * (y * orbN a m i) :=
    (show orbN a m (i+1) ≤ 2 * (y*g) by omega).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hg))
  have hu : orbN a m i ≤ 16*(x^2+y^2) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < orbN a m i ^ 2 by have := orbN_pos a m i; positivity)
    calc
      _ = orbN a m i ^ 3 := by ring
      _ ≤ 4 * (orbN a m (i+1))^2 := (orb_growth ha i (by omega)).le
      _ ≤ 4 * (2 * (y*orbN a m i))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)
      _ = 16*y^2 * orbN a m i ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have hc : 0 < x^2+y^2 := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at hu; omega
  have hr : (orbN a m i : ℝ) ≤ 16 * ((x^2+y^2 : ℕ) : ℝ) := by exact_mod_cast hu
  have hlog := log_le_log (Nat.cast_pos.mpr (orbN_pos a m i)) hr
  rw [log_mul (by norm_num) (by positivity)] at hlog
  exact hlog

theorem disproof_on {a m : ℕ} {K : ℝ → ℝ} {G : ℕ → Prop} (ha : 0 < a) (hm : 0 < m)
    (h6 : 6 ≤ orbN a m 0) (habc : EffectiveABC K) (hs : SavingOn a m G)
    (hg : ∀ᶠ i in atTop, boundary a m (i+1) → G i) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  obtain ⟨θ,B,ht,hw⟩ := hs
  let ε := (1-θ)/4
  have hp : 0 < ε := by unfold ε; linarith
  let δ := (1-ε)-(1+ε)*θ
  have hd : 0 < δ := by unfold δ ε; nlinarith [sq_nonneg (1-θ)]
  have ho := outrun ha h6 hd (δ*log 16 + (1+ε)*B + 2*K ε) 0
  apply disproof_of_parametric_hit_avoidance ha hm h6
  filter_upwards [hw,ho,hg] with i hi hl hgate
  have hn := (orb_gap_two_of_ge_six ha h6 i).1
  have hk := (orb_gap_two_of_ge_six ha h6 (i+1)).1
  refine lt_of_le_of_ne (orbR_hi ha hm (i+1) (by omega)) fun hit => ?_
  obtain ⟨x,y,hc,hx,hy⟩ := Nat.exists_coprime (orbN a m i) (orbN a m (i+1)-1)
  have hgp := Nat.gcd_pos_of_pos_left (orbN a m (i+1)-1) (orbN_pos a m i)
  have hxp : 0 < x := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at hx; omega
  have hyp : 0 < y := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at hy; omega
  have he := boundary_equation ha hm h6 i hit
  dsimp only at he
  change orbN a m i = x * orbG a m i at hx
  change orbN a m (i+1) - 1 = y * orbG a m i at hy
  rw [hx,hy] at he
  obtain ⟨hpr,hdiv⟩ := primitive hgp hc he
  obtain ⟨u,b,hb,hu,hbd⟩ := hi (hgate hit) x y hx hy hdiv
  have h := abc_budget habc hp hxp hyp hc (orbM_pos hm i) hb hpr hu
  have hh := mul_le_mul_of_nonneg_left (cofactor_height ha h6 i hx hy) hd.le
  unfold δ at hh hl
  linarith only [hl, hh, h, mul_le_mul_of_nonneg_left hbd (show 0 ≤ 1+ε by positivity)]

theorem disproof_of_abc_saving {a m : ℕ} {K : ℝ → ℝ} (ha : 0 < a) (hm : 0 < m)
    (h6 : 6 ≤ orbN a m 0) (habc : EffectiveABC K) (hs : PairSaving a m) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) :=
  disproof_on ha hm h6 habc hs (Eventually.of_forall fun _ _ => trivial)

/-- The exceptional polynomial is fixed before selecting a seed.
The required saving is only on its zeros that also pass xy ∣ M. -/
def ExceptionalSaving (w : ℕ) : Prop :=
  ∀ P : MvPolynomial (Fin (w+1)) ℚ, P ≠ 0 →
    ∃ a m : ℕ, 0 < a ∧ 0 < m ∧ 6 ≤ orbN a m 0 ∧
      SavingOn a m (fun i =>
        MvPolynomial.eval (fun k => (block a m w (i+1-w) k : ℚ)) P = 0)

theorem disproof_of_exceptional_saving {w : ℕ} {θ : ℝ} {K : ℝ → ℝ}
    (ht : 1 ≤ θ) (ht' : θ < 2) (gap : 2+2*θ < (2-θ)*(3/2:ℝ)^w)
    (habc : EffectiveABC K) (hh : HigherABC w θ) (hs : ExceptionalSaving w) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  obtain ⟨P,C,hP,hbound⟩ := hh
  obtain ⟨a,m,ha,hm,h6,hgate⟩ := hs P hP
  apply disproof_on ha hm h6 habc hgate
  obtain ⟨t₀,h₀⟩ := eventually_atTop.mp (simultaneous_failure ht ht' gap ha hm h6 C)
  refine eventually_atTop.mpr ⟨t₀+w,?_⟩
  intro i hi hb
  by_contra hne
  have hf := h₀ (i+1) (by omega) hb (i+1-w) w (by omega) le_rfl
  exact hf.not_ge (hbound _ (block_pos ha h6 _) hne)

end SqPair
