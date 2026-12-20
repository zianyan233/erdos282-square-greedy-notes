import PairTest

/-! # Integer gap in the simultaneous divisibility test -/

namespace OMA.OverlapGap
open OMA.StrictOrbit OMA.PairTest

theorem split {N K B : ℕ} (hn : 0 < N) (hk : 0 < K) (hb : 0 < B)
    (h1 : K ∣ B*N) (h2 : N ∣ N.gcd B * N.gcd K) :
    ∃ b c t q d : ℕ, 0<b ∧ 0<c ∧ 0<t ∧ 0<q ∧ 0<d ∧
      b.Coprime c ∧ q.Coprime d ∧ N=t*q*b ∧ K=t*q*c ∧
      B=t*d*b*c ∧ N.gcd K=t*q := by
  let G := N.gcd K
  have hg : 0 < G := Nat.gcd_pos_of_pos_left _ hn
  obtain ⟨b,c,hbc,hn',hk'⟩ := Nat.exists_coprime N K
  change N=b*G at hn'
  change K=c*G at hk'
  have hb0 : 0<b := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hn'; omega)
  have hc0 : 0<c := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hk'; omega)
  have hb1 : b ∣ B := by
    apply dvd_trans _ (Nat.gcd_dvd_right N B)
    apply (mul_dvd_mul_iff_right hg.ne').mp
    rw [← hn']
    exact h2
  have hc1 : c ∣ B := by
    apply hbc.symm.dvd_of_dvd_mul_right
    apply (mul_dvd_mul_iff_right hg.ne').mp
    rw [← hk', mul_assoc, ← hn']
    exact h1
  obtain ⟨m,hm⟩ := hbc.mul_dvd_of_dvd_of_dvd hb1 hc1
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hm; omega)
  let t := G.gcd m
  have ht : 0 < t := Nat.gcd_pos_of_pos_left _ hg
  obtain ⟨q,d,hqd,hq,hd⟩ := Nat.exists_coprime G m
  change G=q*t at hq
  change m=d*t at hd
  have hq0 : 0<q := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hq; omega)
  have hd0 : 0<d := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hd; omega)
  exact ⟨b,c,t,q,d,hb0,hc0,ht,hq0,hd0,hbc,hqd,
    by rw [hn',hq]; ring,by rw [hk',hq]; ring,by rw [hm,hd]; ring,
    hq.trans (mul_comm _ _)⟩

theorem gap_identity (i b c t q d : ℕ) (hb : 0<b) (hc : 0<c) (ht : 0<t) (hq : 0<q)
    (hn : n i=t*q*b) (hk : k i=t*q*c) (hm : M i=t*d*b*c) :
    (test i - (A i:ℚ)) * (q:ℚ)^2 =
      (d:ℚ)^2 * (b^2+c^2) - (A i:ℚ)*q^2 := by
  unfold test
  rw [hn,hk,hm]
  push_cast
  field_simp
  ring

theorem integer_gap (i b c t q d : ℕ) (hb : 0<b) (hc : 0<c) (ht : 0<t) (hq : 0<q)
    (hn : n i=t*q*b) (hk : k i=t*q*c) (hm : M i=t*d*b*c) :
    ∃ R : ℕ, A i*q^2+R=d^2*(b^2+c^2) ∧
      A (i+1)+t^2*b^2*R=t^2*b^4*d^2 ∧ R*k i<2*b^2*d^2 ∧ (R=0 ↔ Hit i) := by
  have h1 := gap_identity i b c t q d hb hc ht hq hn hk hm
  rw [test_eq, Nat.cast_pow] at h1
  have h2 : 0 ≤ 1/(k i:ℚ)^2-r (i+1) := by
    rw [k_cast]
    exact sub_nonneg.mpr (r_hi _)
  have h3 : (A i:ℚ)*q^2 ≤ (d:ℚ)^2 * (b^2+c^2) := by
    rw [← sub_nonneg,← h1]
    positivity
  have h4 : A i*q^2 ≤ d^2*(b^2+c^2) := by exact_mod_cast h3
  obtain ⟨R,hr⟩ := Nat.exists_eq_add_of_le h4
  have hr' : (d:ℚ)^2*(b^2+c^2) = (A i:ℚ)*q^2+R := by exact_mod_cast hr
  rw [hr',add_sub_cancel_left] at h1
  refine ⟨R,hr.symm,?_,?_,?_⟩
  · have hs := a_step i
    rw [hm,hn] at hs
    linear_combination hs + t^2*b^2*hr.symm
  · have hmp := m_pos i
    have hkp := k_pos i
    have h5 : (R:ℚ) * k i < 2*(b:ℚ)^2*d^2 := by
      rw [← h1]
      calc
        _ < (M i:ℚ)^2 * (2/(k i:ℚ)^3) * q^2 * k i := by
          gcongr
          exact gap i
        _ = _ := by
          rw [hm,hk]
          push_cast
          field_simp
    exact_mod_cast h5
  · constructor
    · intro hv
      by_contra h
      have h6 := sub_pos.mpr (miss h)
      have hmp := m_pos i
      have h7 : 0 < (R:ℚ) := by rw [← h1]; positivity
      simp [hv] at h7
    · intro h
      unfold Hit at h
      rw [h, sub_self,mul_zero,zero_mul] at h1
      exact_mod_cast h1.symm

theorem hit_criterion (i b c t q d : ℕ) (hb : 0<b) (hc : 0<c) (ht : 0<t) (hq : 0<q)
    (hqd : q.Coprime d) (hn : n i=t*q*b) (hk : k i=t*q*c) (hm : M i=t*d*b*c) :
    Hit i ↔ q^2 ∣ b^2+c^2 := by
  constructor
  · intro h
    obtain ⟨R,hR,_,_,h0⟩ := integer_gap i b c t q d hb hc ht hq hn hk hm
    rw [h0.mpr h, add_zero] at hR
    apply (hqd.pow 2 2).dvd_of_dvd_mul_left
    rw [← hR]
    exact dvd_mul_left _ _
  · rintro ⟨z,hz⟩
    apply (hit_iff_norm i).mpr
    refine ⟨d^2*z,?_⟩
    rw [hn,hk,hm]
    linear_combination t^4*d^2*b^2*c^2*q^2*hz

theorem gap_den (i b c t q d : ℕ) (hb : 0<b) (hc : 0<c) (ht : 0<t) (hq : 0<q)
    (hn : n i=t*q*b) (hk : k i=t*q*c) (hm : M i=t*d*b*c) :
    D i ∣ q^2 := by
  have hh := gap_identity i b c t q d hb hc ht hq hn hk hm
  have he : test i = Rat.divInt (↑(d^2*(b^2+c^2):ℕ):ℤ) (↑(q^2:ℕ):ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    apply (eq_div_iff (by positivity)).mpr
    linarith only [hh]
  unfold D
  rw [he]
  exact_mod_cast Rat.den_dvd (↑(d^2*(b^2+c^2):ℕ):ℤ) (↑(q^2:ℕ):ℤ)

theorem simultaneous (i : ℕ) (h1 : k i ∣ M (i+1)) (h2 : n i ∣ history i * g i) :
    ∃ b c t q d R : ℕ, 0<b ∧ 0<c ∧ 0<t ∧ 0<q ∧ 0<d ∧
      b.Coprime c ∧ q.Coprime d ∧ n i=t*q*b ∧ k i=t*q*c ∧
      M i=t*d*b*c ∧ g i=t*q ∧
      A i*q^2+R=d^2*(b^2+c^2) ∧ A (i+1)+t^2*b^2*R=t^2*b^4*d^2 ∧
      R*k i<2*b^2*d^2 ∧ (R=0 ↔ Hit i) ∧ (Hit i ↔ q^2 ∣ b^2+c^2) ∧
      D i ∣ q^2 ∧ (¬ Hit i → n i < 500 * (4^i)^4 * q^4) := by
  rw [m_step] at h1
  obtain ⟨b,c,t,q,d,hb,hc,ht,hq,hd,hbc,hqd,hn,hk,hm,hg⟩ :=
    split (n_pos i) (k_pos i) (m_pos i) h1 h2
  obtain ⟨R,hr,hr',hrk,h0⟩ := integer_gap i b c t q d hb hc ht hq hn hk hm
  have hh := hit_criterion i b c t q d hb hc ht hq hqd hn hk hm
  have hD := gap_den i b c t q d hb hc ht hq hn hk hm
  refine ⟨b,c,t,q,d,R,hb,hc,ht,hq,hd,hbc,hqd,hn,hk,hm,hg,hr,hr',hrk,h0,hh,hD,?_⟩
  intro h
  apply (denominator_gap h).trans_le
  rw [show q^4=(q^2)^2 by ring]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd (by positivity) hD) 2)


/-- Each prime entering through the shared new part of the two roots
splits in the Gaussian integers. -/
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

theorem gcd_reduce {b c q d : ℕ} (t : ℕ) (hc : b.Coprime c) (hqd : q.Coprime d)
    (hs : q^2 ∣ b^2+c^2) : (t*q*b).gcd (t*d*b*c) = t*b := by
  have hqc : q.Coprime c := by
    apply Nat.coprime_of_dvd
    intro p hp hpq hpc
    have hpb : p ∣ b^2 :=
      (Nat.dvd_add_left (dvd_pow hpc (by decide : 2 ≠ 0))).mp
        ((dvd_pow hpq (by decide : 2 ≠ 0)).trans hs)
    exact hp.not_dvd_one (by rw [← hc.gcd_eq_one]; exact Nat.dvd_gcd (hp.dvd_of_dvd_pow hpb) hpc)
  rw [show t*q*b=t*b*q by ring,show t*d*b*c=t*b*(d*c) by ring,
    Nat.gcd_mul_left,(hqd.mul_right hqc).gcd_eq_one, mul_one]

theorem shared (i : ℕ) (hh : Hit i) :
    ∃ q : ℕ, n i = history i*q ∧ k i = (k i).gcd (M i)*q ∧
      ∀ p : ℕ, p.Prime → p ∣ q → p%4=1 := by
  have hs := hh
  unfold Hit at hs
  rw [k_cast] at hs
  obtain ⟨b,c,t,q,d,_,_,_,_,_,_,hbc,hqd,hn,hk,hm,_,_,_,_,_,htest,_⟩ :=
    simultaneous i (recycle i hs) (overlap i hs)
  have hdiv := htest.mp hh
  refine ⟨q,?_,?_,fun _ hp hd => prime_one hbc hdiv hp hd⟩
  · unfold history
    rw [hn,hm,gcd_reduce t hbc hqd hdiv]
    ring
  · rw [hk,hm,mul_right_comm (t*d) b c,gcd_reduce t hbc.symm hqd (by rw [add_comm]; exact hdiv)]
    ring

def Shared (i : ℕ) : Prop :=
  ∃ q : ℕ, n i = history i*q ∧ k i = (k i).gcd (M i)*q ∧
    ∀ p : ℕ, p.Prime → p ∣ q → p%4=1

open Filter

theorem disproof_of_missing (h : ∀ᶠ i in atTop, ¬ Shared i) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  apply disproof_of_no_norm
  filter_upwards [h] with i hi hn
  exact hi (shared i ((hit_iff_norm i).mpr hn))

theorem forced_shared (sq : type_of% @Erdos282.erdos_282.variants.sq) (j : ℕ) :
    ∃ i ≥ j, Shared i ∧ n i < 4*(4^i)^2*g i^4 ∧ k i ∣ M (i+1) ∧
      n i ∣ history i * g i ∧ D i = 1 := by
  obtain ⟨i,hi,hn,hd,hg,hd1,hd2,_⟩ := forced sq j
  exact ⟨i,hi,shared i ((hit_iff_norm i).mpr hn),hg,hd1,hd2,hd⟩

end OMA.OverlapGap
