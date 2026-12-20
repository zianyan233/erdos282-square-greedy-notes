import StrictOrbit

/-! # An EffectiveABC comparison on the Pell equation at a three-term return

The definitions and the type of the hypothesis are the integer comparator
at openai/math d8a83e95f2784780115951f4e26343f0de305676.
No proof of the comparator is imported. -/

namespace OMA.ReturnABC

def radical (n : ℕ) : ℕ := n.primeFactors.prod id
noncomputable def eta (δ : ℝ) : ℝ := δ / (1 + 2 * δ)
noncomputable def wittLength (η : ℝ) : ℕ := 2 ^ ⌈64000 / η⌉₊
noncomputable def digitCount (η : ℝ) : ℕ := 2 ^ ((wittLength η) ^ 50)
noncomputable def heightThreshold (η : ℝ) : ℕ := 2 ^ ((digitCount η) ^ 3)
noncomputable def cutoff (δ : ℝ) : ℕ := 3 ^ heightThreshold (eta δ)

def EffectiveABC : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ (a b c : ℕ),
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ)

theorem radical_bound {a b c T u W z : ℕ} (hu : 0 < u) (hz : 0 < z)
    (ht : 0 < T) (hw : 0 < W)
    (ha : a ∣ T^2) (hb : b ∣ 4*u^6) (hc : c ∣ W*z^4) :
    radical (a*b*c) ≤ 2*T*u*W*z := by
  apply Nat.le_of_dvd (by positivity)
  unfold radical
  apply (Nat.prod_primeFactors_dvd_iff (by positivity : 2*T*u*W*z ≠ 0)).mpr
  have hj : a*b*c ∣ (2*T*u*W*z)^6 := by
    apply (mul_dvd_mul (mul_dvd_mul ha hb) hc).trans
    exact ⟨16*T^4*W^5*z^2, by ring⟩
  exact (Nat.primeFactors_mono hj (by positivity)).trans
    (Nat.primeFactors_pow _ (by decide : 6 ≠ 0)).le

theorem pell_comparison (abc : EffectiveABC) (δ : ℝ) (hδ : 0 < δ)
    {T u W z : ℕ} (ht : 0 < T) (hu : 0 < u) (hw : 0 < W) (hz : 0 < z)
    (hc : Nat.Coprime T u) (he : T^2+4*u^6 = W*z^4) :
    (W:ℝ)*z^4 ≤ 4 * (cutoff δ : ℝ) * (2*(T:ℝ)*u*W*z)^(1+δ) := by
  let d := Nat.gcd (T^2) (4*u^6)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by positivity)
  have hl : d ∣ T^2 := Nat.gcd_dvd_left _ _
  have hr : d ∣ 4*u^6 := Nat.gcd_dvd_right _ _
  have h4 : d ≤ 4 := Nat.le_of_dvd (by decide)
    (((hc.pow 2 6).of_dvd_left hl).dvd_of_dvd_mul_right hr)
  obtain ⟨a,b,hab,ha,hb⟩ := Nat.exists_coprime (T^2) (4*u^6)
  change T^2 = a*d at ha
  change 4*u^6 = b*d at hb
  have h1 : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at ha; nlinarith)
  have h2 : 0 < b := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hb; exact (show 0 < 4*u^6 by positivity).ne' hb)
  have h3 : W*z^4 = (a+b)*d := by rw [← he, ha,hb, add_mul]
  have hm := radical_bound hu hz ht hw (show a ∣ T^2 from ⟨d,ha⟩)
    (show b ∣ 4*u^6 from ⟨d,hb⟩) (show a+b ∣ W*z^4 from ⟨d,h3⟩)
  have hm' : (radical (a*b*(a+b)):ℝ) ≤ 2*(T:ℝ)*u*W*z := by exact_mod_cast hm
  calc
    (W:ℝ)*z^4 = ↑(a+b) * (d:ℝ) := by exact_mod_cast h3
    _ ≤ (↑(a+b):ℝ)*4 := by gcongr; exact_mod_cast h4
    _ ≤ ((cutoff δ : ℝ) * (radical (a*b*(a+b)) : ℝ)^(1+δ))*4 :=
      mul_le_mul_of_nonneg_right (abc δ hδ a b (a+b) h1 h2 rfl hab) (by norm_num)
    _ ≤ ((cutoff δ : ℝ) * (2*(T:ℝ)*u*W*z)^(1+δ))*4 := by gcongr
    _ = _ := by ring


/-- The three-term return equations produce a fourth power with an
additional sixth power. This comparison does not use a growth estimate. -/
theorem pell_data {S t u v z : ℕ} (hu : 0 < u) (hv : u < v)
    (hz : 0 < z) (hc : z.Coprime u)
    (hS : S^2 = 4*t*u*v+1) (hn : u^2+v^2=S*z^2) :
    ∃ T W : ℕ, 0 < T ∧ 0 < W ∧ T.Coprime u ∧
      T*v+u^4 = z^4+u^2*v^2 ∧
      (W:ℤ) = ((S:ℤ)*v-4*t*u*z^2)^2+4*u^2 ∧
      T^2+4*u^6 = W*z^4 := by
  let p : ℤ := (S:ℤ)*v - 4*t*u*z^2
  let y : ℤ := p*z^2 + 2*u^2*v
  have hs : (S:ℤ)^2 = 4*t*u*v+1 := by exact_mod_cast hS
  have hq : (u:ℤ)^2+v^2=(S:ℤ)*z^2 := by exact_mod_cast hn
  have hp : p*v = (z:ℤ)^2-S*u^2 := by
    unfold p
    linear_combination (S:ℤ)*hq + (z:ℤ)^2*hs
  have hy : y*v+(u:ℤ)^4=(z:ℤ)^4+u^2*v^2 := by
    unfold y
    linear_combination (z:ℤ)^2*hp + (u:ℤ)^2*hq
  have hq2 : y^2 + 4*(u:ℤ)^6 = (p^2+4*u^2)*z^4 := by
    unfold y
    linear_combination 4*(u:ℤ)^2*(z:ℤ)^2*hp + 4*(u:ℤ)^4*hq
  have hypos : 0 < y := by
    have h1 : (0:ℤ) < v := by exact_mod_cast (hu.trans hv)
    have h2 : (u:ℤ)^2 < v^2 := by exact_mod_cast Nat.pow_lt_pow_left hv (by decide : 2 ≠ 0)
    have h3 : 0 < (z:ℤ)^4 := by positivity
    apply pos_of_mul_pos_left _ h1.le
    nlinarith only [hy, h3, mul_le_mul_of_nonneg_left h2.le (sq_nonneg (u:ℤ))]
  let W := (p^2+4*(u:ℤ)^2).toNat
  have hw : 0 < p^2+4*(u:ℤ)^2 := by positivity
  have hW : (W:ℤ) = p^2+4*(u:ℤ)^2 := Int.toNat_of_nonneg hw.le
  let T := y.toNat
  have hT : (T:ℤ) = y := Int.toNat_of_nonneg hypos.le
  rw [← hT] at hy hq2 hypos
  rw [← hW] at hw hq2
  have hh : T*v+u^4 = z^4+u^2*v^2 := by exact_mod_cast hy
  refine ⟨T,W,by exact_mod_cast hypos,by exact_mod_cast hw,?_,hh,hW,by exact_mod_cast hq2⟩
  apply Nat.coprime_of_dvd
  intro l hl hlt hlu
  have hd : l ∣ z^4+u^2*v^2 := hh ▸ dvd_add (dvd_mul_of_dvd_left hlt v)
    (dvd_pow hlu (by decide))
  have he : l ∣ z^4 :=
    (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_pow hlu (by decide : 2 ≠ 0)) (v^2))).mpr hd
  exact hl.not_dvd_one (by rw [← hc.gcd_eq_one]; exact Nat.dvd_gcd (hl.dvd_of_dvd_pow he) hlu)


theorem normalize {S M a N : ℕ} (hM : 0 < M) (ha : 0 < a) (hN : a < N)
    (hs : S^2=4*M+1)
    (he : S*a^2*N^2 = M^2*(a^2+N^2)) :
    ∃ t u v z : ℕ, M=t*u*v ∧ a=t*u*z ∧ N=t*v*z ∧ 0 < u ∧ u < v ∧
      0 < z ∧ u.Coprime v ∧ z.Coprime u ∧ u^2+v^2=S*z^2 := by
  let g := a.gcd N
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  obtain ⟨u,v,huv,ha',hn'⟩ := Nat.exists_coprime a N
  change a = u*g at ha'
  change N = v*g at hn'
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at ha'; omega)
  have hv : u < v := Nat.lt_of_mul_lt_mul_right (by rw [← ha', ← hn']; exact hN : u*g < v*g)
  have huM : u*v ∣ M := by
    have h := OMA.StrictOrbit.pair_dvd ha he
    change a*N ∣ M*g^2 at h
    rw [ha', hn', show u*g*(v*g)=u*v*g^2 by ring] at h
    exact (mul_dvd_mul_iff_right (show g^2 ≠ 0 by positivity)).mp h
  obtain ⟨t,ht⟩ := huM
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at ht; omega)
  have hgc : S*g^2=t^2*(u^2+v^2) := by
    have hv0 := hu.trans hv
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (u*v*g)^2 by positivity)
    rw [ha',hn',ht] at he
    linear_combination he
  have hcop : S.Coprime t := by
    apply Nat.coprime_of_dvd
    intro p hp hps hpt
    have hm : p ∣ M := ht.symm ▸ dvd_mul_of_dvd_right hpt (u*v)
    have hp1 : p ∣ 4*M+1 := hs ▸ dvd_pow hps (by decide)
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right hm 4)).mp hp1)
  have hd : t ∣ g := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    apply (hcop.symm.pow_left 2).dvd_of_dvd_mul_left
    rw [hgc]
    exact dvd_mul_right _ _
  obtain ⟨z,hz⟩ := hd
  have hz0 : 0 < z := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hz; omega)
  have hq : u^2+v^2=S*z^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < t^2 by positivity)
    rw [hz] at hgc
    rw [← hgc]
    ring
  refine ⟨t,u,v,z,by rw [ht]; ring,by rw [ha',hz]; ring,by rw [hn',hz]; ring,
      hu,hv,hz0,huv,?_,hq⟩
  apply Nat.coprime_of_dvd
  intro p hp hpz hpu
  have hv2 : p ∣ u^2 + v^2 := by
    rw [hq]
    exact dvd_mul_of_dvd_right (dvd_pow hpz (by decide)) _
  have hpp := hp.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow hpu (by decide : 2 ≠ 0))).mp hv2)
  exact hp.not_dvd_one (by rw [← huv.gcd_eq_one]; exact Nat.dvd_gcd hpu hpp)

/-- Direct comparison at a three-term return. The input is just the
reciprocal-square identity. No assumption on the other return times is made. -/
theorem compare_return (abc : EffectiveABC) (δ : ℝ) (hδ : 0 < δ)
    {k a N : ℕ} (hk : 0 < k) (ha : 0 < a) (hN : a < N)
    (eq : 1/(k:ℚ)^2 = 1/((k:ℚ)+1)^2 + 1/(a:ℚ)^2 + 1/(N:ℚ)^2) :
    ∃ t u v z T W : ℕ, k*(k+1)=t*u*v ∧ a=t*u*z ∧ N=t*v*z ∧ 0<u ∧
      u<v ∧ 0<z ∧ u.Coprime v ∧ z.Coprime u ∧ u^2+v^2=(2*k+1)*z^2 ∧
      0<T ∧ 0<W ∧ T.Coprime u ∧ T*v+u^4=z^4+u^2*v^2 ∧
      (W:ℤ)=(((2*(k:ℤ)+1)*v-4*t*u*z^2)^2+4*u^2) ∧ T^2+4*u^6=W*z^4 ∧
      (W:ℝ)*z^4 ≤ 4*(cutoff δ:ℝ)*(2*(T:ℝ)*u*W*z)^(1+δ) := by
  have hs : (2*k+1)^2=4*(k*(k+1))+1 := by ring
  have hN0 := ha.trans hN
  have hh : (2*(k:ℚ)+1)*a^2*N^2=((k:ℚ)*(k+1))^2*(a^2+N^2) := by
    field_simp at eq
    linarith only [eq]
  have he : (2*k+1)*a^2*N^2=(k*(k+1))^2*(a^2+N^2) := by exact_mod_cast hh
  obtain ⟨t,u,v,z,hm,ha',hn',hu,hv,hz,hc,hzu,hq⟩ :=
    normalize (by positivity) ha hN hs he
  rw [hm, show 4*(t*u*v)=4*t*u*v by ring] at hs
  obtain ⟨T,W,ht,hw,htu,htv,hW,hpell⟩ := pell_data hu hv hz hzu hs hq
  exact ⟨t,u,v,z,T,W,hm,ha',hn',hu,hv,hz,hc,hzu,hq,ht,hw,htu,htv,
    by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hW,
    hpell,pell_comparison abc δ hδ ht hu hw hz htu hpell⟩

end OMA.ReturnABC
