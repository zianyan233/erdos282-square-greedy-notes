import Divisors
/-!
# Greedy squares and bounded-time unit returns

This file counts numerators on a translated rational grid. The starting
fraction need not be reduced, the translation can vary with the grid, and
the initial finite set of unavailable denominators can vary with the numerator.
The time parameter in `greedyUnitFractionRem` starts at zero.
-/

open Erdos282 Finset

namespace OMA.Checkpoint

/-- Normalization and exact cancellation for a reduced starting fraction. -/
theorem step_gcd {a b e u g D : ℕ} (hab : a.Coprime b)
    (hb : b = u * g) (hue : u.Coprime e) (heq : a * e = u + D) :
    D.Coprime (u * e) ∧ D.gcd (b * e) = D.gcd g := by
  have hdu : D.Coprime u := by
    have h := (Nat.Coprime.of_dvd_right (show u ∣ b from ⟨g,hb⟩) hab).mul_left hue.symm
    rw [heq] at h
    exact Nat.coprime_self_add_left.mp h
  have hde : D.Coprime e := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hpe
    have hpu : p ∣ u := (Nat.dvd_add_left hpd).mp (heq ▸ dvd_mul_of_dvd_right hpe a)
    exact hp.not_dvd_one (by rw [← hue.gcd_eq_one]; exact Nat.dvd_gcd hpu hpe)
  have h := hdu.mul_right hde
  refine ⟨h, ?_⟩
  rw [hb, mul_right_comm u g e]
  rw [Nat.gcd_comm, h.symm.gcd_mul_left_cancel g, Nat.gcd_comm]

/-- A unit successor has only three divisor choices even for an unreduced
common denominator. The subtracted denominator need not be a square here. -/
theorem unit_data {a b n t : ℕ} (hb : 0 < b) (hn : 0 < n) (ht : 0 < t)
    (heq : (a:ℚ) / b - 1 / (n:ℚ) = 1 / (t:ℚ)) :
    ∃ g ∈ b.divisors, ∃ D ∈ b.divisors, ∃ e ∈ (b/g + D).divisors,
      a = (b/g + D)/e := by
  obtain ⟨u, e, hue, hu, he⟩ := Nat.exists_coprime b n
  let g := b.gcd n
  change b = u*g at hu
  change n = e*g at he
  have hu0 : 0 < u := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,zero_mul] at hu; omega
  have he0 : 0 < e := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,zero_mul] at he; omega
  have hg : 0 < g := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at hu; omega
  have hcross : a*e*t = u*t + b*e := by
    have h' : a*n*t = b*t + b*n := by
      have hr : (a:ℚ)*n*t = (b:ℚ)*t + (b:ℚ)*n := by
        field_simp at heq
        linarith only [heq]
      exact_mod_cast hr
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [hu,he] at h'
    rw [hu]
    linarith only [h']
  let D := a * e - u
  have heq' : a * e = u + D := by
    have hle : u ≤ a * e := Nat.le_of_mul_le_mul_right (by rw [hcross]; omega) ht
    dsimp [D]
    omega
  have hd : D*t = b*e := by rw [heq',add_mul] at hcross; omega
  have hde : D.Coprime e := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hpe
    have hpu : p ∣ u := (Nat.dvd_add_left hpd).mp (heq' ▸ dvd_mul_of_dvd_right hpe a)
    exact hp.not_dvd_one (by rw [← hue.gcd_eq_one]; exact Nat.dvd_gcd hpu hpe)
  have hdb : D ∣ b := hde.dvd_of_dvd_mul_right ⟨t,hd.symm⟩
  refine ⟨g, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hb.ne'⟩,
    D, Nat.mem_divisors.mpr ⟨hdb, hb.ne'⟩, e, ?_⟩
  rw [show b / g = u from by rw [hu, Nat.mul_div_cancel _ hg]]
  exact ⟨Nat.mem_divisors.mpr ⟨heq' ▸ dvd_mul_left _ _, by omega⟩,
         by rw [← heq', Nat.mul_div_cancel _ he0]⟩

theorem card_cover {s I : Finset ℕ} {P : ℕ → ℕ → Prop} {M : ℝ}
    (hc : ∀ a ∈ s, ∃ i ∈ I, P i a)
    (hc' : ∀ i ∈ I, ∀ S : Finset ℕ, (∀ a ∈ S, P i a) → (S.card:ℝ) ≤ M) :
    (s.card:ℝ) ≤ I.card * M := by
  classical
  let f (i : ℕ) := s.filter (P i)
  have hsub : s ⊆ I.biUnion f := by
    intro a ha
    obtain ⟨i,hi,hia⟩ := hc a ha
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨ha,hia⟩⟩
  calc
    _ ≤ ((∑ i ∈ I, (f i).card : ℕ) : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ = ∑ i ∈ I, ((f i).card:ℝ) := by simp
    _ ≤ ∑ _i ∈ I, M := sum_le_sum fun i hi =>
      hc' i hi (f i) (fun _ ha => (mem_filter.mp ha).2)
    _ = _ := by simp

/-- The exact divisor encoding gives a cubic bound in the maximum
divisor count through twice the common denominator. -/
theorem one_step {s : Finset ℕ} {b B : ℕ} {P : ℚ} {M : ℝ}
    (hb : 0 < b) (hB : 0 < B) (hM : 0 ≤ M)
    (hd : ∀ n : ℕ, 0 < n → n ≤ 2*B → (n.divisors.card:ℝ) ≤ M)
    (hs : ∀ a ∈ s, ∃ A n t : ℕ, 0 < n ∧ 0 < t ∧ (a:ℚ)/b - P = (A:ℚ)/B ∧
        (A:ℚ)/B - 1/(n:ℚ) = 1/(t:ℚ)) :
    (s.card:ℝ) ≤ M^3 := by
  have hB' := hd B hB (by omega)
  have hc (a : ℕ) (ha : a ∈ s) :
      ∃ g ∈ B.divisors, ∃ D ∈ B.divisors, ∃ e ∈ (B/g + D).divisors,
      (a:ℚ)/b - P = (((B/g + D)/e : ℕ) : ℚ) / B := by
    obtain ⟨A,n,t,hn,ht,hA,hat⟩ := hs a ha
    obtain ⟨g,hg,D,hD,e,he,h⟩ := unit_data hB hn ht hat
    exact ⟨g,hg,D,hD,e,he,hA.trans (by rw [h])⟩
  rw [show M^3 = M*(M*(M*1)) by ring]
  refine le_trans (card_cover (M := M*(M*1)) hc ?_) (by gcongr)
  intro g hg sg hsg
  refine le_trans (card_cover (M := M*1) hsg ?_) (by gcongr)
  intro D hD sD hsD
  have hp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hD).1 hB
  have hle := Nat.le_of_dvd hB (Nat.mem_divisors.mp hD).1
  have h' := hd (B/g + D) (Nat.add_pos_right _ hp) (by have := Nat.div_le_self B g; omega)
  refine le_trans (card_cover (M := 1) hsD ?_) (by gcongr)
  intro e he se hse
  have hle1 : se.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro a ha a' ha'
    have h := sub_left_inj.mp ((hse a ha).trans (hse a' ha').symm)
    have heq := (div_left_inj' (show (b:ℚ) ≠ 0 by positivity)).mp h
    exact_mod_cast heq
  exact_mod_cast hle1

/-- Available square denominators after deleting a finite set. -/
def available (F : Finset ℕ) : Set ℕ := {n | IsSquare n} \ (F : Set ℕ)

/-- Upstream remainder, with the initial finite forbidden set made explicit. -/
noncomputable def rem (F : Finset ℕ) (x : ℚ) (t : ℕ) : ℚ :=
  greedyUnitFractionRem (available F) x t

private theorem unused (F : Finset ℕ) (T : ℕ) :
    ∃ m : ℕ, T ≤ m ∧ m ≤ T + F.card ∧ m^2 ∈ available F := by
  have hinj : Function.Injective (fun n : ℕ => n^2) := by
    intro a b h
    change a^2 = b^2 at h
    nlinarith
  have hc : F.card < ((Icc T (T + F.card)).image fun n : ℕ => n^2).card := by
    rw [card_image_of_injective _ hinj, Nat.card_Icc]
    omega
  obtain ⟨n,hn,hF⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
  exact ⟨m,(mem_Icc.mp hm).1,(mem_Icc.mp hm).2,⟨m,pow_two _⟩, hF⟩

/-- Each positive remainder gives an actual upstream square step.
If x is at least 1/T², its root cannot exceed T plus the forbidden count. -/
theorem next_root (F : Finset ℕ) {x : ℚ} (hx : 0 < x) :
    ∃ n : ℕ, 0 < n ∧ 1/(n:ℚ)^2 ≤ x ∧
    (∀ T : ℕ, 1/x ≤ (T:ℚ)^2 → n ≤ T + F.card) ∧
    rem F x 0 = x - 1/(n:ℚ)^2 ∧
    ∀ t : ℕ, rem F x (t+1) = rem (insert (n^2) F) (x - 1/(n:ℚ)^2) t := by
  let S := {u : ℕ | u ∈ available F ∧ 1/x ≤ (u:ℚ)}
  have hS (T : ℕ) (ht : 1/x ≤ (T:ℚ)^2) : ∃ u ∈ S, u ≤ (T + F.card)^2 := by
    obtain ⟨m,hm,hb,hF⟩ := unused F T
    refine ⟨m^2, ⟨hF,ht.trans ?_⟩, Nat.pow_le_pow_left hb 2⟩
    exact_mod_cast Nat.pow_le_pow_left hm 2
  have hne : S.Nonempty := by
    obtain ⟨T,hT⟩ := exists_nat_ge (1/x)
    have hsq : T ≤ T^2 := by nlinarith
    obtain ⟨u,hu,_⟩ := hS T (hT.trans (by exact_mod_cast hsq))
    exact ⟨u,hu⟩
  have hmem := Nat.sInf_mem hne
  obtain ⟨n,hn⟩ := hmem.1.1
  rw [← pow_two] at hn
  have hq := hmem.2
  rw [hn,Nat.cast_pow] at hq
  have hn0 : 0 < n := by
    by_contra! he
    have hpos : (0:ℚ) < 1/x := by positivity
    rw [Nat.eq_zero_of_le_zero he] at hq
    norm_num at hq
    linarith
  have hd : available F \ {n^2} = available (insert (n^2) F) := by
    ext m
    simp only [available, Set.mem_sdiff, mem_coe, mem_insert, Set.mem_singleton_iff]
    tauto
  refine ⟨n, hn0, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hx, mul_comm] at hq
    exact hq
  · intro T hT
    obtain ⟨u,hu,hle⟩ := hS T hT
    have h := (Nat.sInf_le hu).trans hle
    rw [hn] at h
    nlinarith
  · unfold rem
    rw [greedyUnitFractionRem, if_neg hx.not_ge]
    change x - 1/((sInf S : ℕ):ℚ) = _
    rw [hn, Nat.cast_pow]
  · intro t
    unfold rem
    rw [greedyUnitFractionRem, if_neg hx.not_ge]
    change greedyUnitFractionRem (available F \ {sInf S}) (x - 1/((sInf S : ℕ):ℚ)) t = _
    rw [hn,Nat.cast_pow,hd]

/-- A positive unit fraction. -/
def UnitValue (x : ℚ) : Prop := ∃ m : ℕ, 0 < m ∧ x = 1/(m:ℚ)

private theorem UnitValue.pos {x : ℚ} (h : UnitValue x) : 0 < x := by
  obtain ⟨m,hm,rfl⟩ := h
  positivity

private theorem pos_in {F : Finset ℕ} {x : ℚ} {t : ℕ}
    (h : UnitValue (rem F x t)) : 0 < x := by
  by_contra! he
  have hpos := h.pos
  unfold rem at hpos
  rw [greedyUnitFractionRem, if_pos he] at hpos
  exact lt_irrefl _ hpos

/-- A common denominator for one translated point. -/
def Represents (b B : ℕ) (P : ℚ) (a : ℕ) : Prop :=
  ∃ A : ℕ, (a:ℚ)/b - P = (A:ℚ)/B

theorem represents_initial {a b : ℕ} {P : ℚ} (hb : 0 < b)
    (hx : 0 < (a:ℚ)/b - P) : Represents b (b*P.den) P a := by
  let z : ℤ := (a:ℤ)*P.den - P.num*b
  have hp := P.den_pos
  have hq : (a:ℚ)/b - P = (z:ℚ)/(↑(b*P.den : ℕ)) := by
    unfold z
    push_cast
    have hp' := P.mul_den_eq_num
    rw [← hp']
    field_simp
  have hz : 0 ≤ z := by
    rw [hq] at hx
    have hn := (div_pos_iff_of_pos_right (by positivity)).mp hx
    exact_mod_cast hn.le
  refine ⟨z.toNat, hq.trans ?_⟩
  rw [← Int.cast_natCast z.toNat, Int.toNat_of_nonneg hz]

theorem represents_next {a b B n : ℕ} {P : ℚ} (hB : 0 < B) (hn : 0 < n)
    (h : Represents b B P a) (hx : 0 < (a:ℚ)/b - P - 1/(n:ℚ)^2) :
    Represents b (B*n^2) (P + 1/(n:ℚ)^2) a := by
  obtain ⟨A,hA⟩ := h
  rw [hA] at hx
  have he : B < A*n^2 := by
    have := (div_lt_div_iff₀ (by positivity) (by positivity)).mp (sub_pos.mp hx)
    rw [one_mul] at this
    exact_mod_cast this
  refine ⟨A*n^2-B, ?_⟩
  rw [← sub_sub, hA, Nat.cast_sub he.le]
  push_cast
  field_simp

private theorem divisor_scale (s : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b B : ℕ, 2 ≤ b → B ≤ b^s → ∀ n : ℕ, 0 < n → n ≤ 2*B →
      (n.divisors.card:ℝ) ≤ C * (b:ℝ)^(δ/3) := by
  let ε : ℝ := (δ/3)/((s+1:ℕ):ℝ)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨C,hC,hd⟩ := divisor_bound ε hε
  refine ⟨C,by linarith,?_⟩
  intro b B hb hB n hn hle
  have hnb : n ≤ b^(s+1) := by
    rw [pow_succ, mul_comm]
    exact hle.trans (Nat.mul_le_mul hb hB)
  have hpow : ((b:ℝ) ^ (s+1 : ℕ)) ^ ε = (b:ℝ) ^ (δ/3) := by
    rw [← Real.rpow_natCast_mul (by positivity), show ((s+1:ℕ):ℝ) * ε = δ/3 from by
      unfold ε; field_simp]
  rw [← hpow]
  exact (hd n hn).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnb) hε.le) (by linarith))

/-- The first choice, or an input already equal to a unit fraction. -/
theorem start_bound (s : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b B : ℕ, 2 ≤ b → 0 < B → B ≤ b^s →
      ∀ (P : ℚ) (S : Finset ℕ),
      (∀ a ∈ S, Represents b B P a ∧
        (UnitValue ((a:ℚ)/b - P) ∨ ∃ F, UnitValue (rem F ((a:ℚ)/b - P) 0))) →
      (S.card:ℝ) ≤ C * (b:ℝ)^δ := by
  obtain ⟨C,hC,hdiv⟩ := divisor_scale s hδ
  refine ⟨C^3,by positivity,?_⟩
  intro b B hb hB hB' P S hS
  have heq : C^3 * (b:ℝ)^δ = (C*(b:ℝ)^(δ/3))^3 := by
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [heq]
  apply one_step (P := P) (show 0 < b by omega) hB (by positivity) (hdiv b B hb hB')
  intro a ha
  obtain ⟨⟨A,hA⟩,h⟩ := hS a ha
  rcases h with ⟨m,hm,hx⟩ | ⟨F,hF⟩
  · refine ⟨A,2*m,2*m,by positivity,by positivity,hA,?_⟩
    rw [← hA,hx]
    push_cast
    field_simp
    ring
  · obtain ⟨n,hn,_,_,hrem,_⟩ := next_root F (pos_in hF)
    obtain ⟨m,hm,hx⟩ := hF
    refine ⟨A,n^2,m,by positivity,hm,hA,?_⟩
    rw [Nat.cast_pow, ← hA, ← hrem, hx]

theorem card_split {S : Finset ℕ} {P Q : ℕ → Prop} {M N : ℝ}
    (h : ∀ a ∈ S, P a ∨ Q a)
    (hp : ∀ A : Finset ℕ, (∀ a ∈ A, P a) → (A.card:ℝ) ≤ M)
    (hq : ∀ A : Finset ℕ, (∀ a ∈ A, Q a) → (A.card:ℝ) ≤ N) :
    (S.card:ℝ) ≤ M + N := by
  classical
  have he : S ⊆ S.filter P ∪ S.filter Q := by
    intro a ha
    rcases h a ha with h' | h'
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨ha,h'⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨ha,h'⟩))
  refine le_trans ?_ (add_le_add (hp (S.filter P) fun _ ha => (mem_filter.mp ha).2)
    (hq (S.filter Q) fun _ ha => (mem_filter.mp ha).2))
  exact_mod_cast (card_le_card he).trans (card_union_le _ _)

/-- The exceptional interval has length b/T² in the numerator coordinate. -/
theorem tiny_card {S : Finset ℕ} {P : ℚ} {b T : ℕ} (hb : 0 < b) (hT : 0 < T)
    (h : ∀ a ∈ S, 0 < (a:ℚ)/b - P ∧ (a:ℚ)/b - P < 1/(T:ℚ)^2) :
    (S.card:ℝ) ≤ (b:ℝ)/(T:ℝ)^2 + 1 := by
  rcases S.eq_empty_or_nonempty with he | hn
  · rw [he, card_empty, Nat.cast_zero]
    positivity
  have hs : S ⊆ Icc (S.min' hn) (S.max' hn) := fun a ha =>
    mem_Icc.mpr ⟨min'_le _ _ ha, le_max' _ _ ha⟩
  have hc := card_le_card hs
  rw [Nat.card_Icc] at hc
  have hl : S.min' hn ≤ S.max' hn := min'_le _ _ (max'_mem S hn)
  have hc' : S.card + S.min' hn ≤ S.max' hn + 1 := by omega
  have hc'' : (S.card:ℚ) + S.min' hn ≤ (S.max' hn:ℚ) + 1 := by exact_mod_cast hc'
  have hh : ((S.max' hn:ℚ) - S.min' hn)/b < 1/(T:ℚ)^2 := by
    rw [sub_div]
    linarith only [(h _ (min'_mem S hn)).1, (h _ (max'_mem S hn)).2]
  rw [div_lt_iff₀ (by positivity), div_mul_eq_mul_div, one_mul] at hh
  have hh' : (S.card:ℚ) ≤ (b:ℚ)/(T:ℚ)^2 + 1 := by linarith only [hh,hc'']
  simpa using (Rat.cast_le (K := ℝ)).mpr hh'

/-- The saving at upstream time k counts k+1 choices. -/
noncomputable def saving (k : ℕ) : ℝ := (2/3:ℝ)^k

theorem saving_pos (k : ℕ) : 0 < saving k := by unfold saving; positivity

theorem saving_le (k : ℕ) : saving k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem cutoff {k b L : ℕ} (hb : L+2 ≤ b) :
    ∃ T : ℕ, 0 < T ∧ T + L ≤ b^2 ∧
      ((T+L:ℕ):ℝ) ≤ ((L:ℝ)+2) * (b:ℝ)^(saving (k+1)/2) ∧
      (b:ℝ)/(T:ℝ)^2 + 1 ≤ 2*(b:ℝ)^(1-saving (k+1)) := by
  let η := saving (k+1)/2
  let x := (b:ℝ)^η
  let T := ⌈x⌉₊
  have hb1 : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have hb0 : 0 < (b:ℝ) := by linarith
  have hx : 1 ≤ x := Real.one_le_rpow hb1 (by unfold η; exact div_nonneg (saving_pos _).le (by norm_num))
  have hxle : x ≤ (b:ℝ) := Real.rpow_le_self_of_one_le hb1 (by unfold η; linarith [saving_le (k+1)])
  have hT : x ≤ (T:ℝ) := Nat.le_ceil _
  have hT0 : 0 < T := by exact_mod_cast (show 0 < (T:ℝ) by linarith)
  have hT' : (T:ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hsum : ((T+L:ℕ):ℝ) ≤ ((L:ℝ)+2) * x := by
    rw [Nat.cast_add]
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  refine ⟨T,hT0,?_,hsum,?_⟩
  · have hL : (L:ℝ)+2 ≤ b := by exact_mod_cast hb
    have hbig := hsum.trans (mul_le_mul hL hxle (by linarith) hb0.le)
    rw [← sq] at hbig
    exact_mod_cast hbig
  have hp : (b:ℝ) / (T:ℝ)^2 ≤ (b:ℝ)^(1-saving (k+1)) := by
    rw [Real.rpow_sub hb0,Real.rpow_one]
    have hx2 : (b:ℝ)^saving (k+1) = x^2 := by
      change (b:ℝ)^(saving (k+1)) = ((b:ℝ)^η)^2
      rw [← Real.rpow_mul_natCast hb0.le]
      congr 1
      unfold η
      norm_num
    rw [hx2]
    exact div_le_div_of_nonneg_left hb0.le (pow_pos (by linarith) _)
      (pow_le_pow_left₀ (by linarith) hT 2)
  linarith [Real.one_le_rpow hb1 (sub_nonneg.mpr (saving_le (k+1)))]

/-- Success includes the initial value itself. This gives a convenient base
for recursing through hits at any of the next k+1 choices. -/
def Success (k L : ℕ) (x : ℚ) : Prop :=
  ∃ F : Finset ℕ, F.card ≤ L ∧ (UnitValue x ∨ ∃ t ≤ k, UnitValue (rem F x t))

private theorem Success.pos {k L : ℕ} {x : ℚ} (h : Success k L x) : 0 < x := by
  obtain ⟨F,_,h' | ⟨t,_,h'⟩⟩ := h
  · exact h'.pos
  · exact pos_in h'

theorem split_hits {k L b B T a : ℕ} {P : ℚ}
    (hB : 0 < B) (hT : 0 < T)
    (h : Represents b B P a ∧ Success (k+1) L ((a:ℚ)/b - P)) :
    (Represents b B P a ∧ UnitValue ((a:ℚ)/b - P)) ∨
    (0 < (a:ℚ)/b - P ∧ (a:ℚ)/b - P < 1/(T:ℚ)^2) ∨
    ∃ n ∈ Icc 1 (T+L),
      Represents b (B*n^2) (P + 1/(n:ℚ)^2) a ∧
      Success k (L+1) ((a:ℚ)/b - (P + 1/(n:ℚ)^2)) := by
  have hx := h.2.pos
  obtain ⟨hA,F,hF,hunit | ⟨t,ht,hunit⟩⟩ := h
  · exact Or.inl ⟨hA,hunit⟩
  right
  by_cases hs : (a:ℚ)/b - P < 1/(T:ℚ)^2
  · exact Or.inl ⟨hx,hs⟩
  have hs' : 1/((a:ℚ)/b - P) ≤ (T:ℚ)^2 := by
    rw [div_le_iff₀ hx,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (le_of_not_gt hs)
  obtain ⟨n,hn,_,hbound,hzero,hstep⟩ := next_root F hx
  have hnext : Success k (L+1) ((a:ℚ)/b - P - 1/(n:ℚ)^2) := by
    refine ⟨insert (n^2) F, (card_insert_le _ _).trans (Nat.succ_le_succ hF), ?_⟩
    cases t with
    | zero =>
      rw [hzero] at hunit
      exact Or.inl hunit
    | succ i =>
      rw [hstep] at hunit
      exact Or.inr ⟨i,Nat.le_of_succ_le_succ ht,hunit⟩
  refine Or.inr ⟨n,mem_Icc.mpr ⟨hn,(hbound T hs').trans (Nat.add_le_add_left hF T)⟩,
    represents_next hB hn hA hnext.pos, ?_⟩
  rw [← sub_sub]
  exact hnext

private theorem combine_bound {b k L : ℕ} {C δ : ℝ}
    (hb : 0 < b) (hC : 0 < C) {T : ℕ}
    (hT : ((T+L:ℕ):ℝ) ≤ ((L:ℝ)+2) * (b:ℝ)^(saving (k+1)/2)) :
    ((Icc 1 (T+L)).card:ℝ) * (C * (b:ℝ)^(1-saving k+δ)) ≤
      (((L:ℝ)+2)*C) * (b:ℝ)^(1-saving (k+1)+δ) := by
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hb' : 0 < (b:ℝ) := by positivity
  have he : 1-saving (k+1)+δ = saving (k+1)/2 + (1-saving k+δ) := by
    unfold saving
    rw [pow_succ]
    ring
  rw [he, Real.rpow_add hb' (saving (k+1)/2)]
  apply le_trans (mul_le_mul_of_nonneg_right hT (by positivity))
  exact le_of_eq (by ring)

private theorem uniform (k L s : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b B : ℕ, L+k+2 ≤ b → 0 < B → B ≤ b^s →
      ∀ (P : ℚ) (S : Finset ℕ),
      (∀ a ∈ S, Represents b B P a ∧ Success k L ((a:ℚ)/b - P)) →
      (S.card:ℝ) ≤ C * (b:ℝ)^(1-saving k+δ) := by
  induction k generalizing L s with
  | zero =>
    obtain ⟨C,hC,h⟩ := start_bound s hδ
    refine ⟨C,hC,?_⟩
    intro b B hb hB hB' P S hS
    simp only [saving,pow_zero,sub_self,zero_add]
    apply h b B (by omega) hB hB' P S
    intro a ha
    obtain ⟨hA,F,hF,h' | ⟨t,ht,h'⟩⟩ := hS a ha
    · exact ⟨hA,Or.inl h'⟩
    · have ht' : t = 0 := by omega
      subst t
      exact ⟨hA,Or.inr ⟨F,h'⟩⟩
  | succ k ih =>
    obtain ⟨C₀,hC₀,hbase⟩ := start_bound s hδ
    obtain ⟨C,hC,hrec⟩ := ih (L+1) (s+4)
    refine ⟨C₀ + (2 + ((L:ℝ)+2)*C),by positivity,?_⟩
    intro b B hb hB hB' P S hS
    have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
    obtain ⟨T,hT,hbig,hsum,htiny⟩ := cutoff (k := k) (L := L) (b := b) (by omega)
    rw [add_mul, add_mul 2]
    apply card_split (fun a ha => split_hits hB hT (hS a ha))
    · intro A hA
      have hsmall := hbase b B (by omega) hB hB' P A
        (fun a ha => ⟨(hA a ha).1,Or.inl (hA a ha).2⟩)
      refine hsmall.trans (mul_le_mul_of_nonneg_left ?_ hC₀.le)
      exact Real.rpow_le_rpow_of_exponent_le hb' (by linarith [saving_le (k+1)])
    intro A hA
    apply card_split hA
    · intro U hU
      refine ((tiny_card (show 0 < b by omega) hT hU).trans htiny).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hb' (by linarith)) (by norm_num)
    intro U hU
    refine le_trans (card_cover hU ?_) (combine_bound (δ := δ) (by omega) hC hsum)
    intro n hn D hD
    obtain ⟨hn0,hn'⟩ := mem_Icc.mp hn
    have hB'' : B*n^2 ≤ b^(s+4) := by
      rw [pow_add, show (4:ℕ) = 2*2 from rfl, pow_mul]
      exact Nat.mul_le_mul hB' (Nat.pow_le_pow_left (hn'.trans hbig) _)
    exact hrec b (B*n^2) (by omega) (by have : 0 < n := hn0; positivity) hB''
      (P + 1/(n:ℚ)^2) D hD

/-- Reaching zero by upstream index t forces a unit fraction either at entry
or at a strictly earlier upstream index. No converse is assumed. -/
theorem unit_before_stop {F : Finset ℕ} {x : ℚ} {t : ℕ} (hx : 0 < x)
    (h : rem F x t = 0) :
    UnitValue x ∨ ∃ i < t, UnitValue (rem F x i) := by
  induction t generalizing x F with
  | zero =>
    obtain ⟨n,hn,_,_,hzero,_⟩ := next_root F hx
    rw [hzero, sub_eq_zero] at h
    exact Or.inl ⟨n^2,by positivity,by rw [Nat.cast_pow,h]⟩
  | succ t ih =>
    obtain ⟨n,hn,hle,_,hzero,hstep⟩ := next_root F hx
    rcases hle.eq_or_lt with he | he
    · exact Or.inl ⟨n^2,by positivity,by rw [Nat.cast_pow,he]⟩
    right
    rw [hstep] at h
    rcases ih (sub_pos.mpr he) h with hu | ⟨i,hi,hu⟩
    · exact ⟨0,by omega,by rw [hzero]; exact hu⟩
    · exact ⟨i+1,by omega,by rw [hstep]; exact hu⟩

/-- A positive unit within k + 1 steps, or a stop within k + 2 steps.
With an offset m these steps are counted after m earlier subtractions. -/
def ShortHit (F : Finset ℕ) (x : ℚ) (m k : ℕ) : Prop :=
  (∃ t ≤ k, UnitValue (rem F x (m+t))) ∨
  (∃ t ≤ k+1, rem F x (m+t) = 0)

/-- Sparsity on a translated rational grid with a polynomial bound on
the denominator of the translation and a uniform bound on unavailable
denominators. No coprimality, range restriction, or fixed forbidden set is
required. The implicit constant depends only on k, L, s and δ. -/
theorem translated_sparsity (k L s : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, L+k+2 ≤ b →
    ∀ P : ℚ, P.den ≤ b^s → ∀ S : Finset ℕ,
    (∀ a ∈ S, 0 < (a:ℚ)/b - P ∧ ∃ F : Finset ℕ, F.card ≤ L ∧
      ShortHit F ((a:ℚ)/b - P) 0 k) →
    (S.card:ℝ) ≤ C * (b:ℝ)^(1-(2/3:ℝ)^k+δ) := by
  obtain ⟨C,hC,h⟩ := uniform k L (s+1) hδ
  refine ⟨C,hC,?_⟩
  intro b hb P hP S hS
  have hpos : 0 < b := by omega
  have hB := P.den_pos
  apply h b (b*P.den) hb (by positivity) (by rw [pow_succ', Nat.mul_le_mul_left_iff hpos]; exact hP)
    P S
  intro a ha
  obtain ⟨hx,F,hF,hh⟩ := hS a ha
  refine ⟨represents_initial hpos hx,F,hF,?_⟩
  simp only [ShortHit, zero_add] at hh
  rcases hh with hu | ⟨t,ht,hstop⟩
  · exact Or.inr hu
  rcases unit_before_stop hx hstop with hu | ⟨i,hi,hu⟩
  · exact Or.inl hu
  exact Or.inr ⟨i,by omega,hu⟩

/-- A form with no implicit constant. For each positive δ it applies for
all sufficiently large b, simultaneously for all the allowed shifts. -/
theorem unit_or_terminal_sparsity (k L s : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ P : ℚ, P.den ≤ b^s → ∀ S : Finset ℕ,
    (∀ a ∈ S, 0 < (a:ℚ)/b - P ∧ ∃ F : Finset ℕ, F.card ≤ L ∧
      ShortHit F ((a:ℚ)/b - P) 0 k) →
    (S.card:ℝ) ≤ (b:ℝ)^(1-(2/3:ℝ)^k+δ) := by
  obtain ⟨C,hC,h⟩ := translated_sparsity k L s (δ/2) (half_pos hδ)
  obtain ⟨M,hM⟩ := exists_nat_ge (C^((δ/2)⁻¹))
  filter_upwards [Filter.eventually_ge_atTop (L+k+2),Filter.eventually_ge_atTop M]
    with b hb hb' P hP S hS
  have hbpos : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hC' : C ≤ (b:ℝ)^(δ/2) := by
    have hle : C^((δ/2)⁻¹) ≤ (b:ℝ) := hM.trans (Nat.cast_le.mpr hb')
    simpa only [Real.rpow_inv_rpow hC.le (half_pos hδ).ne'] using
      Real.rpow_le_rpow (by positivity) hle (half_pos hδ).le
  refine (h b hb P hP S hS).trans ?_
  rw [show 1-(2/3:ℝ)^k+δ = δ/2 + (1-(2/3:ℝ)^k+δ/2) by ring, Real.rpow_add hbpos (δ/2)]
  exact mul_le_mul_of_nonneg_right hC' (by positivity)

/-- Sum of the reciprocal squares in a word of roots. -/
def prefixSum : List ℕ → ℚ
  | [] => 0
  | n :: w => 1/(n:ℚ)^2 + prefixSum w

/-- An actual prefix of the upstream recursion, with positive remainder
on exit. The word records roots, while F records forbidden denominators. -/
def Follows : Finset ℕ → ℚ → List ℕ → Prop
  | _, x, [] => 0 < x
  | F, x, n :: w =>
      0 < x ∧ sInf {d : ℕ | d ∈ available F ∧ 1/x ≤ (d:ℚ)} = n^2 ∧
      Follows (insert (n^2) F) (x - 1/(n:ℚ)^2) w

/-- Cutting a prescribed word out of the exact upstream recursion gives
a common translation and at most one further exclusion per chosen term. -/
theorem prefix_tail {F : Finset ℕ} {x : ℚ} {w : List ℕ} (h : Follows F x w) :
    0 < x - prefixSum w ∧
    ∃ G : Finset ℕ, G.card ≤ F.card + w.length ∧
      ∀ t : ℕ, rem F x (w.length+t) = rem G (x-prefixSum w) t := by
  induction w generalizing F x with
  | nil =>
    simp only [Follows] at h
    simpa only [prefixSum, sub_zero, List.length_nil, zero_add, add_zero] using
      (show 0 < x ∧ ∃ G : Finset ℕ, G.card ≤ F.card ∧ ∀ t, rem F x t = rem G x t
        from ⟨h,F,le_rfl,fun _ => rfl⟩)
  | cons n w ih =>
    obtain ⟨hx,hroot,hrest⟩ := h
    obtain ⟨hpos,G,hG,hrem⟩ := ih hrest
    rw [prefixSum, ← sub_sub, List.length_cons]
    refine ⟨hpos,G,by have := card_insert_le (n^2) F; omega,?_⟩
    intro t
    have hd : available F \ {n^2} = available (insert (n^2) F) := by
      ext m
      simp only [available,Set.mem_sdiff,mem_coe,mem_insert,Set.mem_singleton_iff]
      tauto
    rw [← hrem, show w.length+1+t = w.length+t+1 by omega]
    unfold rem
    rw [greedyUnitFractionRem, if_neg hx.not_ge]
    simp only [hroot, Nat.cast_pow, hd]

/-- The fixed-prefix estimate, stated directly in terms of the initial
upstream run. Taking the empty word gives the unshifted estimate. -/
theorem prefix_sparsity (w : List ℕ) (k L : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ S : Finset ℕ,
    (∀ a ∈ S, ∃ F : Finset ℕ, F.card ≤ L ∧ Follows F ((a:ℚ)/b) w ∧
      ShortHit F ((a:ℚ)/b) w.length k) →
    (S.card:ℝ) ≤ (b:ℝ)^(1-(2/3:ℝ)^k+δ) := by
  filter_upwards [unit_or_terminal_sparsity k (L+w.length) 1 δ hδ,
      Filter.eventually_ge_atTop (prefixSum w).den] with b hb hden S hS
  apply hb (prefixSum w) (by simpa using hden) S
  intro a ha
  obtain ⟨F,hF,hw,h⟩ := hS a ha
  obtain ⟨hx,G,hG,hrem⟩ := prefix_tail hw
  refine ⟨hx,G,hG.trans (Nat.add_le_add_right hF _),?_⟩
  simp only [ShortHit, hrem, zero_add] at h ⊢
  exact h

/-- With no forbidden set and no prescribed prefix, this counts simultaneous
positive unit returns through k + 1 choices and stops through k + 2 choices,
for the actual recursion in the upstream squares question. -/
theorem square_sparsity (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ S : Finset ℕ,
    (∀ a ∈ S, 0 < a ∧
      ((∃ t ≤ k, UnitValue (greedyUnitFractionRem {d | IsSquare d} ((a:ℚ)/b) t)) ∨
       (∃ t ≤ k+1, greedyUnitFractionRem {d | IsSquare d} ((a:ℚ)/b) t = 0))) →
    (S.card:ℝ) ≤ (b:ℝ)^(1-(2/3:ℝ)^k+δ) := by
  filter_upwards [prefix_sparsity [] k 0 δ hδ, Filter.eventually_gt_atTop 0]
    with b hb hb' S hS
  apply hb S
  intro a ha
  obtain ⟨ha',h⟩ := hS a ha
  refine ⟨∅,by simp,by simp only [Follows]; positivity,?_⟩
  simpa [ShortHit, rem, available] using h

/-- A nonnegative square subtraction on a reduced fraction. Here e and u
are the remaining factors after division by g. The raw numerator and its
exact cancellation factor are valid even in the zero-remainder case. -/
theorem raw_step {a b n : ℕ} (hb : 0 < b) (hn : 0 < n) (hab : a.Coprime b)
    (ha : b ≤ a * n^2) :
    ∃ g e u D : ℕ, g = b.gcd (n^2) ∧ b = u*g ∧ n^2 = e*g ∧ u.Coprime e ∧
      D = a*e-u ∧ a*e = u+D ∧ a*n^2 = b + g*D ∧
      D.Coprime (u*e) ∧ D.gcd (b*e) = D.gcd g ∧
      (a:ℚ)/b - 1/(n:ℚ)^2 = (D:ℚ)/(b*e) := by
  obtain ⟨u,e,hue,hu,he⟩ := Nat.exists_coprime b (n^2)
  let g := b.gcd (n^2)
  change b = u*g at hu
  change n^2 = e*g at he
  have hg : 0 < g := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at hu; omega
  have hne : 0 < e := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at he
    exact (pow_pos hn 2).ne' he
  have hle : u ≤ a*e := by
    rw [hu,he,← mul_assoc] at ha
    exact Nat.le_of_mul_le_mul_right ha hg
  let D := a*e-u
  have hD : a*e = u+D := by unfold D; omega
  have hcross : a*n^2 = b+g*D := by rw [he,← mul_assoc,hD,hu]; ring
  obtain ⟨hc,hd⟩ := step_gcd hab hu hue hD
  refine ⟨g,e,u,D,rfl,hu,he,hue,rfl,hD,hcross,hc,hd,?_⟩
  have ha' : (a:ℚ)*n^2 = b+(g:ℚ)*D := by exact_mod_cast hcross
  have he' : (n:ℚ)^2 = (e:ℚ)*g := by exact_mod_cast he
  field_simp
  rw [ha', he']
  ring

/-- If the successor is a unit, its raw numerator divides g whenever
the exact cancellation identity holds. -/
theorem unit_dvd_common {D b e g t : ℕ}
    (hd : D.gcd (b*e) = D.gcd g) (ht : D*t = b*e) : D ∣ g := by
  have hgcd : D.gcd (b*e) = D := Nat.gcd_eq_left ⟨t,ht.symm⟩
  have h := Nat.gcd_dvd_right D g
  rw [← hd, hgcd] at h
  exact h

/-- For a common shift on the grid with denominator b, incoming numerators
are congruent modulo H. Two small positive products z and w in the raw
transfer identity force the same last root and incoming numerator. -/
theorem small_product_unique {b H n m A C z w : ℕ}
    (hH : 0 < H) (hn : 0 < n) (hm : 0 < m)
    (hnc : n.Coprime b) (hmc : m.Coprime b)
    (hnle : n^2 ≤ b) (hmle : m^2 ≤ b)
    (hz : 0 < z) (hw : 0 < w) (hzle : z*b ≤ H) (hwle : w*b ≤ H)
    (hA : A*n^2 = b*H+z) (hC : C*m^2 = b*H+w)
    (hac : A ≡ C [MOD H]) : n = m ∧ A = C := by
  have hcross : z*m^2 = w*n^2 := by
    have h := (hac.mul_right (n^2)).mul_right (m^2)
    rw [mul_right_comm C, hA, hC, add_mul, add_mul] at h
    have hmod : b*H*m^2 ≡ b*H*n^2 [MOD H] :=
      (show H ∣ b*H*m^2 from ⟨b*m^2,by ring⟩).modEq_zero_nat.trans
       (show H ∣ b*H*n^2 from ⟨b*n^2,by ring⟩).zero_modEq_nat
    apply (Nat.ModEq.add_left_cancel hmod h).eq_of_abs_lt
    have hz' := (Nat.mul_le_mul_left z hmle).trans hzle
    have hw' := (Nat.mul_le_mul_left w hnle).trans hwle
    have hz0 : 0 < z*m^2 := by positivity
    have hw0 : 0 < w*n^2 := by positivity
    rw [abs_lt]
    constructor <;> omega
  have h := (hac.mul_right' (n^2)).mul_right' (m^2)
  rw [mul_right_comm C, hA, hC, add_mul, add_mul,hcross] at h
  have h' := Nat.ModEq.add_right_cancel' (w*n^2) h
  rw [show b*H*m^2 = H*(b*m^2) by ring, show b*H*n^2 = H*(b*n^2) by ring,
    mul_assoc H] at h'
  have he := Nat.ModEq.mul_left_cancel' hH.ne' h'
  have hnm : n^2 ∣ m^2 := (hnc.pow_left 2).dvd_of_dvd_mul_left
    ((he.dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_left _ _))
  have hmn : m^2 ∣ n^2 := (hmc.pow_left 2).dvd_of_dvd_mul_left
    ((he.dvd_iff (dvd_mul_left _ _)).mp (dvd_mul_left _ _))
  have hn' : n = m := by nlinarith [Nat.dvd_antisymm hnm hmn]
  subst m
  have hzw := Nat.eq_of_mul_eq_mul_right (pow_pos hn 2) hcross
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (pow_pos hn 2) (by rw [hA,hC,hzw])⟩

#print axioms OMA.Checkpoint.raw_step
#print axioms OMA.Checkpoint.unit_dvd_common
#print axioms OMA.Checkpoint.small_product_unique

end OMA.Checkpoint

#print axioms OMA.Checkpoint.step_gcd
#print axioms OMA.Checkpoint.unit_data
#print axioms OMA.Checkpoint.one_step
#print axioms OMA.Checkpoint.next_root
#print axioms OMA.Checkpoint.unit_before_stop
#print axioms OMA.Checkpoint.translated_sparsity
#print axioms OMA.Checkpoint.unit_or_terminal_sparsity
#print axioms OMA.Checkpoint.prefix_tail
#print axioms OMA.Checkpoint.prefix_sparsity
#print axioms OMA.Checkpoint.square_sparsity

#print axioms OMA.Checkpoint.card_cover
#print axioms OMA.Checkpoint.represents_initial
#print axioms OMA.Checkpoint.represents_next
#print axioms OMA.Checkpoint.start_bound
#print axioms OMA.Checkpoint.card_split
#print axioms OMA.Checkpoint.tiny_card
#print axioms OMA.Checkpoint.split_hits
#print axioms OMA.Checkpoint.saving_le
#print axioms OMA.Checkpoint.saving_pos
