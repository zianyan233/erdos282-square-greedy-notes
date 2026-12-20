import TripleDebt

/-! # Three-step rigidity from the old cut, the new factor and the two greedy gaps -/

namespace OMA.Triple

open Finset OMA.InertDebt OMA.FinalFive OMA.DebtOverlap

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {n : ι → ℕ}
    {x i j : ι} {P q H L g u v Q b c G J T X N K R : ℕ}

/-- At scale H*v*Q all earlier squares contribute multiples of (v*Q)². -/
theorem norm (hx : x ∉ s) (hij : i ≠ j) (hdis : Disjoint (insert x s) {i,j})
    (hq : q ≠ 0) (hH : H ≠ 0) (hqH : q ∣ H^2) (hl : s.lcm n ∣ H)
    (hn : ∀ k ∈ insert x s ∪ {i,j}, n k ≠ 0)
    (heq : (P:ℚ)/q = ∑ k ∈ insert x s ∪ {i,j}, 1/(n k:ℚ)^2)
    (hv : 0 < v) (hQ : 0 < Q) (hX : H*v = n x*u)
    (hN : H*v*Q = n i*b) (hK : H*v*Q = n j*c) :
    (v*Q)^2 ∣ (u*Q)^2+b^2+c^2 := by
  have hd : ∀ k ∈ insert x s ∪ {i,j}, n k ∣ H*v*Q := by
    intro k hk
    rcases mem_union.mp hk with ha | ha
    · rcases mem_insert.mp ha with rfl | h
      · rw [hX]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((dvd_lcm h).trans hl) _) _
    · simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · rw [hN]; exact dvd_mul_right _ _
      · rw [hK]; exact dvd_mul_right _ _
  have hclear := TerminalLCM.clear hq (by positivity) hd heq
  have hnx := Nat.pos_of_ne_zero (hn x (by simp))
  have hni := Nat.pos_of_ne_zero (hn i (by simp))
  have hnj := Nat.pos_of_ne_zero (hn j (by simp))
  have hX' : H*v*Q = n x*(u*Q) := by rw [hX,mul_assoc]
  rw [sum_union hdis, sum_insert hx, sum_pair hij,
    Nat.div_eq_of_eq_mul_right hnx hX', Nat.div_eq_of_eq_mul_right hni hN,
    Nat.div_eq_of_eq_mul_right hnj hK] at hclear
  have hpre : (v*Q)^2 ∣ ∑ k ∈ s, (H*v*Q / n k)^2 := by
    refine dvd_sum fun k hk => pow_dvd_pow_of_dvd ?_ _
    rw [Nat.dvd_div_iff_mul_dvd (hd k (by simp [hk]))]
    rw [mul_assoc H]
    exact mul_dvd_mul_right ((dvd_lcm hk).trans hl) _
  apply (Nat.dvd_add_right hpre).mp
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hq)
  rw [show (∑ k ∈ s, (H*v*Q / n k)^2) + ((u*Q)^2+b^2+c^2) =
      (u*Q)^2 + (∑ k ∈ s, (H*v*Q / n k)^2) + (b^2+c^2) by ring, hclear,
      mul_assoc H, mul_pow H]
  exact dvd_mul_of_dvd_right (mul_dvd_mul_right hqH _) _

/-- The third-last root cannot raise the dyadic level. -/
theorem odd (hc : u.Coprime v) (hs : ∀ p : ℕ, p.Prime → p ∣ Q → p%4=1)
    (he : (v*Q)^2 ∣ (u*Q)^2+b^2+c^2) : ¬ 2 ∣ v := by
  intro hd
  have h4 : 4 ∣ (u*Q)^2+b^2+c^2 :=
    (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left hd Q) 2).trans he
  have hzero : (↑(u*Q:ℕ) : ZMod 4)^2 + (b:ZMod 4)^2 + (c:ZMod 4)^2 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr h4
  have hstep : ∀ a b c : ZMod 4, a^2+b^2+c^2 = 0 → 2*a = 0 := by decide
  have hd' : 4 ∣ 2*(u*Q) :=
    (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hstep _ _ _ hzero)
  rcases Nat.prime_two.dvd_mul.mp (show 2 ∣ u*Q by omega) with h|h
  · exact Nat.prime_two.not_dvd_one (hc ▸ Nat.dvd_gcd h hd)
  · have := hs 2 Nat.prime_two h
    omega

/-- Sharp upper regime for any common mandatory divisor R. -/
theorem upper (hL : L ≠ 0) (hN : N = G*Q) (hK : K = J*Q)
    (hb : L = G*b) (hc : L = J*c) (hdiv : Q^2 ∣ b^2+c^2)
    (hr : R ∣ G.gcd J) (hi : 1 < N) (hg : Gap N K) :
    ∃ W, L = R*W ∧ N ≤ 2*W^2+1 ∧
      (W^2+2 < 2*N → N = R*Q ∧ K = L*Q ∧ Q^2 ∣ W^2+1) := by
  obtain ⟨a,ha⟩ := hr.trans (Nat.gcd_dvd_left ..)
  have hKc : K*c = L*Q := by rw [hK,hc]; ring
  have hrel : K*(a*c) = N*(a*b) := by
    calc
      _ = K*c*a := by ring
      _ = _ := by rw [hKc, hb, hN, ha]; ring
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun hz => hL (by rw [hb,ha,hz]; simp)
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun hz => hL (by rw [hc,hz]; simp)
  have hsc := scaled hi (Nat.mul_pos ha0 hc0) hg hrel
  have ht := (Nat.mul_le_mul_left (2*N-3) (show 1 ≤ (a*c)^2 from
    pow_pos (Nat.mul_pos ha0 hc0) 2)).trans_lt hsc
  rw [mul_one] at ht
  refine ⟨a*b, by rw [hb,ha,mul_assoc],by omega,?_⟩
  intro hbig
  have h1 : a*c = 1 := by
    have hpos := Nat.mul_pos ha0 hc0
    by_contra hne
    have ht' := (Nat.mul_le_mul_left (2*N-3)
      (show 4 ≤ (a*c)^2 from Nat.pow_le_pow_left (by omega : 2 ≤ a*c) 2)).trans_lt hsc
    omega
  have ha1 : a = 1 := by nlinarith
  have hc1 : c = 1 := by nlinarith
  subst a c
  simp only [mul_one] at hKc ha
  exact ⟨by rw [hN,ha],hKc,by simpa using hdiv⟩

/-- Terminal triple X,N,K. Use X=g*v, H=g*u with coprime u,v. T may
be any divisor of v supported on inert primes outside q. Everything
on the right is measured from the cut before X or the proposed roots. -/
theorem rigid (hx : x ∉ s) (hij : i ≠ j) (hdis : Disjoint (insert x s) {i,j})
    (hq : q ≠ 0) (hH : H ≠ 0) (hqH : q ∣ H^2) (hl : s.lcm n ∣ H)
    (hn : ∀ k ∈ insert x s ∪ {i,j}, n k ≠ 0)
    (heq : (P:ℚ)/q = ∑ k ∈ insert x s ∪ {i,j}, 1/(n k:ℚ)^2)
    (h₁ : H = g*u) (h₂ : n x = g*v) (hcop : u.Coprime v)
    (hT : T ∣ v) (hin : ∀ p : ℕ, p.Prime → p ∣ T → p%4 = 3 ∧ ¬ p ∣ q)
    (hx1 : 1 < n x) (hi : 1 < n i) (hxg : Gap (n x) (n i)) (hg : Gap (n i) (n j)) :
    let L := H*v
    let D := D₂ q s n
    let E := D₁ q s n
    let R := D / D.gcd (n x) * T
    let G := (n i).gcd L
    let J := (n j).gcd L
    ¬ 2 ∣ v ∧ R ∣ G.gcd J ∧ D^2*E*T^3 ∣ n x*G*J ∧
    ∃ b c Q W : ℕ, 0 < Q ∧ n i = G*Q ∧ n j = J*Q ∧ L = G*b ∧ L = J*c ∧
      Q^2 ∣ b^2+c^2 ∧ (∀ p : ℕ, p.Prime → p ∣ Q → p%4=1) ∧
      (v*Q)^2 ∣ (u*Q)^2+b^2+c^2 ∧
      (2*n x-3)*b^2 < 4*(u*Q)^2 ∧ (2*n i-3)*c^2 < 4*b^2 ∧
      L = R*W ∧ n i ≤ 2*W^2+1 ∧
      (W^2+2 < 2*n i → n i = R*Q ∧ n j = L*Q ∧ Q^2 ∣ W^2+1) := by
  let L := H*v
  let G := (n i).gcd L
  let J := (n j).gcd L
  have hX := hn x (by simp)
  have hv : 0 < v := Nat.pos_of_ne_zero (fun h => hX (by rw [h₂,h,mul_zero]))
  have hL : L ≠ 0 := mul_ne_zero hH hv.ne'
  have hvL : H ∣ L := dvd_mul_right ..
  have he : H*v = n x*u := by rw [h₁,h₂]; ring
  have hnew : (insert x s).lcm n ∣ L := by
    apply Finset.lcm_dvd
    intro k hk
    rcases mem_insert.mp hk with rfl | hs
    · exact ⟨u,he⟩
    · exact ((dvd_lcm hs).trans hl).trans hvL
  have hns : ∀ k ∈ insert x s, n k ≠ 0 := fun _ hk => hn _ (mem_union_left _ hk)
  obtain ⟨Q,b,c,hQ,hN,hK,hb,hc,hdiv,hsplit,_,hd,_⟩ :=
    joint hij hdis hq hL (hqH.trans (pow_dvd_pow_of_dvd hvL 2)) hnew hn heq
  have hN' : H*v*Q = n i*b := by rw [hN,mul_right_comm _ Q b,← hb]
  have hK' : H*v*Q = n j*c := by rw [hK,mul_right_comm _ Q c,← hc]
  have hnorm := norm hx hij hdis hq hH hqH hl hn heq hv hQ he hN' hK'
  have hboth := (TripleDebt.combined hns hH hl h₁ h₂ hcop hT hin).trans hd
  have hold : D₂ q s n ^ 2 * D₁ q s n ∣ n x*G*J := by
    have hset : insert x s ∪ {i,j} = s ∪ (insert x {i,j}) := by ext; simp; tauto
    rw [hset] at heq hn
    have hx' : x ∉ ({i,j} : Finset ι) := fun hh =>
      disjoint_left.mp hdis (mem_insert_self ..) hh
    have hprod := ledger hq hn heq
    rw [prod_insert hx',prod_pair hij,hN,hK] at hprod
    have hD := coprime_debt 1 q s n hsplit
    have hE := coprime_debt 2 q s n hsplit
    apply (((hD.pow_left 2).mul_left hE).pow_right 2).dvd_of_dvd_mul_right
    rw [show n x*G*J*Q^2 = n x*(G*Q*(J*Q)) by ring]
    exact hprod
  have hG : G ≠ 0 := (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hL)).ne'
  have hJ : J ≠ 0 := (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hL)).ne'
  have hpay := TripleDebt.cubic hns hH hl h₁ h₂ hcop hT hin hG hJ hd hold
  obtain ⟨W,hW,hbound,hforce⟩ := upper hL hN hK hb hc hdiv hboth hi hg
  have hb0 : 0 < b := Nat.pos_of_ne_zero fun h => hL (by rw [hb,h,mul_zero])
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun h => hL (by rw [hc,h,mul_zero])
  have hr1 : n i*b = n x*(u*Q) := by rw [← hN',he,mul_assoc]
  have hr2 : n j*c = n i*b := hK'.symm.trans hN'
  exact ⟨odd hcop hsplit hnorm,hboth,hpay,b,c,Q,W,hQ,hN,hK,hb,hc,hdiv,hsplit,
    hnorm,scaled hx1 hb0 hxg hr1,scaled hi hc0 hg hr2,hW,hbound,hforce⟩

end OMA.Triple
