import LocalObstructions
import PellStep

/-!
# Congruent Pell tails for square greedy orbits

We use the public finite-prefix lemmas from LocalObstructions and the unbounded
congruent step of PellStep.
-/

open Filter Erdos282

namespace OMA.PellExtension

/-- A difference with square denominator and reduced numerator divisible by m. -/
def Correction (m : ℕ) (z : ℚ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ b.Coprime m ∧ b ≡ 1 [MOD m] ∧ IsSquare b ∧
    ∃ a : ℕ, a.Coprime b ∧ (b : ℚ) * z = (m : ℚ) * a

-- The composition algebra follows OMA.tailCongr.add in LocalObstructions.
private theorem compose {m b a : ℕ} {z w : ℚ} (hb0 : 0 < b) (hb : b.Coprime m)
    (hbm : b ≡ 1 [MOD m]) (hsq : IsSquare b) (hc : a.Coprime b) (hz : (b:ℚ)*z = (m:ℚ)*a)
    (hw : Correction (m*b) w) : Correction m (z+w) := by
  obtain ⟨d,hd0,hd,hde,hsd,c,hc',hw'⟩ := hw
  obtain ⟨hdm,hdb⟩ := Nat.coprime_mul_iff_right.mp hd
  refine ⟨b*d, by positivity, hb.mul_left hdm, ?_, hsq.mul hsd, a*d + b*(b*c), ?_, ?_⟩
  · simpa using hbm.mul (hde.of_dvd (dvd_mul_right m b))
  · apply Nat.Coprime.symm
    apply Nat.Coprime.mul_left
    · rw [Nat.coprime_add_mul_left_right]
      exact hc.symm.mul_right hdb.symm
    · rw [Nat.coprime_mul_right_add_right]
      exact hdb.mul_right (hdb.mul_right hc'.symm)
  · push_cast at hw' ⊢
    calc
      _ = d * (b*z) + b * (d*w) := by ring
      _ = _ := by rw [hz,hw']; ring

private theorem one_correction {j m B T : ℕ} (hB : 0 < B) (hT : 1 < T)
    (ht : T ≡ 1 [MOD m*B^2*j]) :
    (T^2).Coprime m ∧ T^2 ≡ 1 [MOD m] ∧
    ∃ a : ℕ, a.Coprime (T^2) ∧
      (↑(T^2):ℚ)*((j:ℚ)/B^2-j/(↑(B*T:ℕ):ℚ)^2) = (m:ℚ)*a := by
  have hm : T ≡ 1 [MOD m] :=
    ht.of_dvd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hv : m*B^2*j ∣ T-1 := Nat.modEq_iff_dvd' hT.le |>.mp ht.symm
  obtain ⟨v,hv⟩ := hv
  have he : T = m*B^2*j*v+1 := by omega
  have hc : T.Coprime (m*B^2*j*v) := by
    rw [he, add_comm _ 1, Nat.coprime_add_self_left]
    simp
  have hcc : T.Coprime m ∧ T.Coprime j ∧ T.Coprime v := by
    simp only [Nat.coprime_mul_iff_right] at hc
    exact ⟨hc.1.1.1,hc.1.2,hc.2⟩
  have hsucc : T.Coprime (T+1) := by rw [add_comm, Nat.coprime_add_self_right]; simp
  refine ⟨hcc.1.pow_left _, by simpa using hm.pow 2, j*j*v*(T+1), ?_, ?_⟩
  · exact ((((hcc.2.1.mul_right hcc.2.1).mul_right hcc.2.2).mul_right hsucc).pow_left 2).symm
  · have hp : 0 < T := by omega
    push_cast
    field_simp
    rw [he]
    push_cast
    ring

/-- Appending a finite terminating greedy tail can restore the prescribed
squareclass, with no lower bound on the mass that needs to be added. -/
theorem spread {c A W B j m : ℕ} (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (hn : 0 < j → ¬IsSquare (c*A)) (he : c*W^2 = A+j)
    (hm : 0 < m) {ε : ℚ} (hε : 0 < ε) {S : Set ℕ} {k : ℕ} (hs : available S k) :
    ∃ t : ℚ, 0 ≤ t ∧ t < ε ∧ (∃ q : ℚ, (A:ℚ)/B^2+t = c*q^2) ∧
      Correction m ((j:ℚ)/B^2 - t) ∧ (greedyUnitFractionRem S t =ᶠ[atTop] 0) := by
  induction j generalizing A W B m ε S k with
  | zero =>
    rw [add_zero] at he
    refine ⟨0, le_rfl, hε, ⟨(W:ℚ)/B, ?_⟩,
      ⟨1, by simp, by simp, rfl, ⟨1,rfl⟩, 0, by simp, by simp⟩,
      Eventually.of_forall fun i => by simp [greedyUnitFractionRem]⟩
    rw [← he]
    push_cast
    ring
  | succ j ih =>
    obtain ⟨r, hr⟩ := exists_nat_gt (1/ε)
    obtain ⟨T,V,ht,hcon,_,hnext,hirr⟩ :=
      extend hc hA (hn (by omega)) he (show 0 < m*B^2*(j+1) by positivity) (r+k+1)
    have hT : 1 < T := by omega
    have hT0 : 0 < T := by omega
    let n := B*T
    have hTn : T ≤ n := by simpa [n] using Nat.mul_le_mul_right T hB
    have hn1 : 1 < n := by omega
    have hnq : (1 : ℚ) < n := by exact_mod_cast hn1
    have hsmall : 1/(n:ℚ)^2 < ε := by
      have h : 1 / ε < (n:ℚ)^2 := by
        apply hr.trans
        exact_mod_cast (show r < n^2 by nlinarith)
      rw [div_lt_iff₀ hε, mul_comm] at h
      exact (div_lt_iff₀ (by positivity)).mpr h
    have hgap : 1 / (n : ℚ)^2 < 1 / ((n : ℚ)-1)^2 :=
      one_div_lt_one_div_of_lt (sq_pos_of_pos (by linarith)) (by nlinarith)
    have ha' : available S n := ⟨hs.1, fun i hi => hs.2 i (by omega)⟩
    let δ := min ε (1 / ((n : ℚ)-1)^2) - 1 / (n : ℚ)^2
    have hδ : 0 < δ := sub_pos.mpr (lt_min hsmall hgap)
    obtain ⟨z,hz,hδz,⟨q,hq⟩,hcor,hstop⟩ :=
      ih (by positivity : 0 < A*T^2+1) (show 0 < B*T by positivity)
        hirr hnext (show 0 < m*T^2 by positivity) hδ (ha'.next (Nat.lt_succ_self n))
    have hbounds : 1 / (n : ℚ)^2 + z < min ε (1 / ((n : ℚ)-1)^2) := by
      rw [add_comm]
      exact lt_sub_iff_add_lt.mp hδz
    obtain ⟨hlo, hhi⟩ := lt_min_iff.mp hbounds
    refine ⟨1/(n:ℚ)^2+z, by positivity, hlo, ⟨q,?_⟩, ?_, ?_⟩
    · rw [← hq]
      unfold n
      push_cast
      field_simp
      ring
    · obtain ⟨hcop, hmod, a, hac, hdiff⟩ := one_correction hB hT hcon
      convert compose (by positivity : 0 < T^2) hcop hmod (IsSquare.sq _) hac hdiff hcor using 1
      unfold n
      push_cast
      ring
    · obtain ⟨N, hN⟩ := eventually_atTop.1 hstop
      refine eventually_atTop.2 ⟨N+1, fun i hi => ?_⟩
      obtain ⟨l,hl⟩ : ∃ l : ℕ, i = l+1 := ⟨i-1, by omega⟩
      rw [hl, (step ha' hn1 (le_add_of_nonneg_right hz) hhi).2, add_sub_cancel_left]
      exact hN l (by omega)


private theorem rise_step {S : Set ℕ} {k : ℕ} (hs : available S k)
    {x : ℚ} (hx : 0 < x) :
    ∃ (r δ : ℚ) (C : Set ℕ) (l : ℕ), available C l ∧ 0 ≤ r ∧ 0 < δ ∧
      greedyUnitFractionRem S x 0 = r ∧
      ∀ t : ℚ, 0 ≤ t → t < δ → ∀ i : ℕ,
        greedyUnitFractionRem S (x+t) (i+1) = greedyUnitFractionRem C (r+t) i := by
  let F : Set ℕ := { n | n ∈ S ∧ 1 / x ≤ (n : ℚ) }
  obtain ⟨j,hj⟩ := exists_nat_gt (1 / x)
  have hf : F.Nonempty := by
    refine ⟨(k+j+1)^2, hs.2 _ (by omega), hj.le.trans ?_⟩
    exact_mod_cast show j ≤ (k+j+1)^2 by nlinarith [Nat.zero_le j, Nat.zero_le k]
  let n := sInf F
  obtain ⟨hn,hb⟩ := show n ∈ F from Nat.sInf_mem hf
  have hn' : 0 < (n : ℚ) := lt_of_lt_of_le (by positivity) hb
  have hle : 1 / (n : ℚ) ≤ x := by
    rw [div_le_iff₀ hn', mul_comm]
    exact (div_le_iff₀ hx).mp hb
  have hv : available (S \ {n}) (k+n+1) := by
    refine ⟨fun _ h => hs.1 h.1, fun u hu => ⟨hs.2 _ (by omega), ?_⟩⟩
    change u^2 ≠ n
    nlinarith
  let L := ⌈1/x⌉₊
  have hL : 0 < (L:ℚ) := lt_of_lt_of_le (by positivity : 0 < 1/x) (Nat.le_ceil _)
  have hLx : ((L:ℚ)-1)*x < 1 := by
    rw [← lt_div_iff₀ hx, sub_lt_iff_lt_add]
    exact Nat.ceil_lt_add_one (by positivity)
  let δ := (1-((L:ℚ)-1)*x)/L
  have hd : 0 < δ := div_pos (sub_pos.mpr hLx) hL
  refine ⟨x-1/(n:ℚ),δ,_,_,hv,sub_nonneg.mpr hle,hd,?_,?_⟩
  · rw [greedyUnitFractionRem, if_neg hx.not_ge]
  intro t ht hδ i
  have hxt := add_pos_of_pos_of_nonneg hx ht
  have hbound : ((L:ℚ)-1)*(x+t) < 1 := by
    have := (lt_div_iff₀ hL).mp hδ
    nlinarith
  have heq : sInf {u : ℕ | u ∈ S ∧ 1 / (x+t) ≤ (u : ℚ)} = n := by
    apply IsLeast.csInf_eq
    refine ⟨⟨hn,(one_div_le_one_div_of_le hx (le_add_of_nonneg_right ht)).trans hb⟩,?_⟩
    rintro u ⟨hu,htest⟩
    apply Nat.sInf_le (s:=F)
    refine ⟨hu,?_⟩
    by_contra! h
    have hlt : u < L := Nat.lt_ceil.mpr h
    have hle : (u:ℚ)+1 ≤ L := by exact_mod_cast hlt
    have := (div_le_iff₀ hxt).mp htest
    nlinarith [mul_le_mul_of_nonneg_right (show (u:ℚ) ≤ L-1 by linarith) hxt.le]
  rw [greedyUnitFractionRem, if_neg hxt.not_ge]
  simp only [heq, show x+t-1/(n:ℚ) = x-1/(n:ℚ)+t by ring]

private theorem rise {S : Set ℕ} {k : ℕ} (hs : available S k) {x : ℚ} (hx : 0 ≤ x)
    (n : ℕ) (he : ∃ i : ℕ, i < n ∧ greedyUnitFractionRem S x i = 0) :
    ∃ (C : Set ℕ) (l : ℕ) (δ : ℚ), available C l ∧ 0 < δ ∧
      ∀ t : ℚ, 0 ≤ t → t < δ → (greedyUnitFractionRem C t =ᶠ[atTop] 0) →
        (greedyUnitFractionRem S (x+t) =ᶠ[atTop] 0) := by
  induction n generalizing S k x with
  | zero => obtain ⟨i,hi,_⟩ := he; omega
  | succ n ih =>
    rcases hx.eq_or_lt with rfl|hp
    · exact ⟨S,k,1,hs,by norm_num,fun t _ _ h => by simpa using h⟩
    obtain ⟨r,δ,C,l,hC,hr,hδ,he0,hnext⟩ := rise_step hs hp
    have hrec : ∃ (D : Set ℕ) (p : ℕ) (ε : ℚ), available D p ∧ 0 < ε ∧
        ∀ t : ℚ, 0 ≤ t → t < ε → (greedyUnitFractionRem D t =ᶠ[atTop] 0) →
          (greedyUnitFractionRem C (r+t) =ᶠ[atTop] 0) := by
      obtain ⟨i,hi,hh⟩ := he
      cases i with
      | zero =>
        rw [he0] at hh
        exact ⟨C,l,1,hC,by norm_num,fun t _ _ h => by simpa [hh] using h⟩
      | succ i =>
        have hv := hnext 0 le_rfl hδ i
        simp only [add_zero] at hv
        exact ih hC hr ⟨i,by omega,hv.symm.trans hh⟩
    obtain ⟨D,p,ε,hD,hε,hu⟩ := hrec
    refine ⟨D,p,min δ ε,hD,lt_min hδ hε,fun t ht ht' hh => ?_⟩
    obtain ⟨htδ,htε⟩ := lt_min_iff.mp ht'
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hu t ht htε hh)
    refine eventually_atTop.2 ⟨N+1, fun i hi => ?_⟩
    obtain ⟨j,hj⟩ : ∃ j : ℕ, i = j+1 := ⟨i-1, by omega⟩
    rw [hj, hnext t ht htδ]
    exact hN j (by omega)

private theorem square_common {p q : ℚ} (hp : 0 < p) (hq : 0 < q) :
    ∃ c A B : ℕ, 0 < c ∧ 0 < A ∧ 0 < B ∧ (c:ℚ)/B^2 = p ∧ (A:ℚ)/B^2 = q := by
  have hp' := Rat.num_pos.mpr hp
  have hq' := Rat.num_pos.mpr hq
  have hpd := p.den_pos
  have hqd := q.den_pos
  refine ⟨p.num.natAbs*p.den*q.den^2,q.num.natAbs*q.den*p.den^2,p.den*q.den,
    by positivity,by positivity,by positivity,?_,?_⟩
  · have hw : (p.num.natAbs : ℚ) = p.num := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hp'.le]
    push_cast
    rw [hw]
    exact Eq.trans (by field_simp) p.num_div_den
  · have hw : (q.num.natAbs : ℚ) = q.num := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hq'.le]
    push_cast
    rw [hw]
    exact Eq.trans (by field_simp) q.num_div_den


private theorem room {x : ℚ} (hw : inWindow x) {N : ℕ}
    (hr : 0 < greedyUnitFractionRem sq x N) :
    ∃ η : ℚ, 0 < η ∧ ∀ y : ℚ, 0 < y → y ≤ x → x-y < η → inWindow y := by
  rcases hw with h|h
  · exact ⟨1,by norm_num,fun y hy hle _ =>
      Or.inl ⟨by exact_mod_cast hy.le, (Rat.cast_le.mpr hle).trans_lt h.2⟩⟩
  have h1 : 1 ≤ x := by exact_mod_cast h.1
  have hne : 1 ≠ x := by
    intro he
    subst x
    have hz : greedyUnitFractionRem sq 1 0 = 0 := greedyUnitFractionRem_sq_one
    cases N with
    | zero => linarith
    | succ i =>
      have ha : available sq 0 := ⟨Set.Subset.rfl,fun j _ => ⟨j,pow_two j⟩⟩
      obtain ⟨hr0,_,C,_,_,hu⟩ := stable_prefix ha (by norm_num : (0:ℚ) ≤ 1) 0
      have ht := (hu 0 le_rfl hr0).2 i
      simp only [sub_zero, hz, zero_add, add_comm 1 i] at ht
      rw [ht] at hr
      simp [greedyUnitFractionRem] at hr
  refine ⟨x-1,sub_pos.mpr (h1.lt_of_ne hne),fun y _ hle hy =>
    Or.inr ⟨?_, (Rat.cast_le.mpr hle).trans_lt h.2⟩⟩
  exact_mod_cast show 1 ≤ y by linarith

/-- The terminating approximants theorem with one prescribed global squareclass.
P can be zero or the cumulative sum before any one positive remainder. -/
theorem squareclass_approximants {x P : ℚ} (hw : inWindow x) {N : ℕ}
    (hr : 0 < greedyUnitFractionRem sq x N) (hP : P < x)
    (ε : ℚ) (he : 0 < ε) (m : ℕ) (hm : 0 < m) :
    ∃ (y : ℚ) (b : ℕ), inWindow y ∧ 0 < y ∧ y < x ∧ x-y < ε ∧
      0 < greedyUnitFractionRem sq y N ∧ 0 < b ∧ IsSquare b ∧
      y.num ≡ x.num [ZMOD (m : ℤ)] ∧ y.den ≡ x.den [MOD m] ∧ y.den = x.den * b ∧
      (∀ i : ℕ, i ≤ N →
        y - greedyUnitFractionRem sq y i = x - greedyUnitFractionRem sq x i ∧
        (greedyUnitFractionRem sq y i).num ≡ (greedyUnitFractionRem sq x i).num [ZMOD (m : ℤ)] ∧
        (greedyUnitFractionRem sq y i).den ≡ (greedyUnitFractionRem sq x i).den [MOD m] ∧
        (greedyUnitFractionRem sq y i).den = (greedyUnitFractionRem sq x i).den * b) ∧
      (greedyUnitFractionRem sq y =ᶠ[atTop] 0) ∧
      P < y ∧ ∃ q : ℚ, y-P = (x-P)*q^2 := by
  obtain ⟨η,hη,hroom⟩ := room hw hr
  let tol := min ε (min η (x-P))
  have htol : 0 < tol := lt_min he (lt_min hη (sub_pos.mpr hP))
  obtain ⟨s,b0,hsw,hs,hsx,htol',hsN,hb0,hb2,hnum,hden,hden',hcoord,hstop⟩ :=
    terminating_approximants hw hr tol htol m hm
  obtain ⟨hε,hh⟩ := lt_min_iff.mp htol'
  obtain ⟨hηs,hPs⟩ := lt_min_iff.mp hh
  have hPs' : P < s := by linarith
  obtain ⟨c,A,B,hc,hA,hB,hec,heA⟩ :=
    square_common (sub_pos.mpr hP) (sub_pos.mpr hPs')
  by_cases hirr : IsSquare (c*A)
  · refine ⟨s,b0,hsw,hs,hsx,hε,hsN,hb0,hb2,hnum,hden,hden',hcoord,hstop,hPs',?_⟩
    obtain ⟨v,hv⟩ := hirr
    have hv' : (c:ℚ)*A = (v:ℚ)^2 := by rw [pow_two]; exact_mod_cast hv
    refine ⟨(v:ℚ)/c,?_⟩
    rw [← heA, ← hec]
    field_simp
    nlinarith
  have ha : available sq 0 := ⟨Set.Subset.rfl,fun j _ => ⟨j,pow_two j⟩⟩
  obtain ⟨l,hl⟩ := eventually_atTop.1 hstop
  obtain ⟨S,k,δ,hS,hδ,happend⟩ := rise ha hs.le (l+1) ⟨l,by omega,hl l le_rfl⟩
  have hac : A < c := by
    have hlt : (A:ℚ)/B^2 < (c:ℚ)/B^2 := by rw [heA,hec]; linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right (show 0 < (B:ℚ)^2 by positivity)).mp hlt
  let f := fun i => (greedyUnitFractionRem sq x i).den
  let Q := ∏ i ∈ Finset.range (N+1), f i
  let M := m*x.den*Q
  have hQ : 0 < Q := Finset.prod_pos fun i _ => Rat.den_pos _
  have hxden := x.den_pos
  have hM : 0 < M := by unfold M; positivity
  have hstart : c*1^2 = A+(c-A) := by rw [one_pow, mul_one]; omega
  obtain ⟨t,ht,ht',⟨q,hq⟩,hcor,hterm⟩ :=
    spread hc hA hB (fun _ => hirr) hstart hM (lt_min hδ (sub_pos.mpr hsx)) hS
  obtain ⟨htδ,hts⟩ := lt_min_iff.mp ht'
  let y := s+t
  have hy : 0 < y := by unfold y; positivity
  have hsy : s ≤ y := le_add_of_nonneg_right ht
  have hyx : y < x := by unfold y; linarith
  have hyw := hroom y hy hyx.le (by linarith)
  have hshift : y-P = (x-P)*(q*B)^2 := by
    rw [← hec]
    unfold y
    rw [heA] at hq
    calc
      _ = c*q^2 := by linarith
      _ = _ := by field_simp
  have hdiff : (↑(c-A:ℕ):ℚ)/B^2 - t = x-y := by
    rw [Nat.cast_sub hac.le, sub_div, hec, heA]
    unfold y
    ring
  rw [hdiff] at hcor
  obtain ⟨b,hb,hbm,hb1,hbsq,a,hab,hcorr⟩ := hcor
  have hdiv : m ∣ M := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hcoords (u v : ℚ) (hd : u.den ∣ M) (huv : u-v = x-y) :
      v.num ≡ u.num [ZMOD (m:ℤ)] ∧ v.den ≡ u.den [MOD m] ∧ v.den = u.den * b := by
    obtain ⟨h1,h2,h3⟩ := coord_congr (y := v) hd hbm hb1 hab (by rw [huv]; exact hcorr) hb
    exact ⟨h1.of_dvd (by exact_mod_cast hdiv), h2.of_dvd hdiv,h3⟩
  obtain ⟨hyn,hyd,hyd'⟩ := hcoords x y (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) rfl
  have hdiffN : x-y < greedyUnitFractionRem sq x N := by
    have := (hcoord N le_rfl).1
    linarith
  obtain ⟨_,_,_,_,_,hu⟩ := stable_prefix ha (hy.trans hyx).le N
  have hpref := (hu (x-y) (sub_nonneg.mpr hyx.le) hdiffN.le).1
  rw [sub_sub_cancel] at hpref
  refine ⟨y,b,hyw,hy,hyx,by linarith,?_,hb,hbsq,hyn,hyd,hyd',?_,
    happend t ht htδ hterm,hPs'.trans_le hsy,q*B,hshift⟩
  · rw [hpref N le_rfl]
    exact sub_pos.mpr hdiffN
  · intro i hi
    have hfi : f i ∣ Q := Finset.dvd_prod_of_mem f (Finset.mem_range.mpr (by omega))
    have hl := hpref i hi
    exact ⟨by linarith,hcoords (greedyUnitFractionRem sq x i) (greedyUnitFractionRem sq y i) (dvd_mul_of_dvd_right hfi _) (by linarith)⟩

#print axioms congruent_pell
#print axioms extend
#print axioms spread
#print axioms squareclass_approximants

end OMA.PellExtension
