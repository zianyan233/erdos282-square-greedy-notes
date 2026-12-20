-- EXTENDS Markov.lean
/-
# Four-root stops over squarefree denominators

A rational three-variable Markov coefficient occurs in the tail. Three
Vieta replacements with scaled denominators give a finite bound on the
remaining roots for each first root. The estimates permit deleted labels.
-/
namespace OMA.Four
open Erdos282 OMA.Markov
variable {m n r s a b c B K h U V W L p q : ℕ}

private theorem monic (hn : 0 < n) (t J : ℕ)
    (he : m^2 + n^2*t = J*n*m) : n ∣ m :=
  OMA.Markov.monic_dvd hn he

/-- Scaled conjugates over the ring of integers. Here h = Bn/b. -/
theorem conjugates (hb : 0 < b) (_hc : 0 < c) (hB : 0 < B)
    (hh : B*n = h*b)
    (he : B*(a^2+b^2+c^2) = K*n*c) :
    ∃ U V W : ℕ, 0 < U ∧ 0 < V ∧ 0 < W ∧
      c*U = B*(a^2+b^2) ∧ b*V = B^3*a^2+B*U^2 ∧
      U*W = B^6*a^2+V^2 := by
  have hl : B*c < K*n := by
    apply Nat.lt_of_mul_lt_mul_right (a:=c)
    linarith only [he, show 0 < B*b^2 by positivity, Nat.zero_le (B*a^2)]
  obtain ⟨U,hu⟩ := Nat.exists_eq_add_of_le hl.le
  have hU0 : 0 < U := by omega
  have h1 : c*U = B*(a^2+b^2) := by
    linarith only [he,congrArg (fun x => x*c) hu]
  have h2 : B^3*b^2 + (B^3*a^2+B*U^2) = K*h*b*U := by
    linarith only [congrArg (fun x => B^2*x) h1,
      congrArg (fun x => B*U*x) hu, congrArg (fun x => K*U*x) hh]
  obtain ⟨V,hv⟩ : b ∣ B^3*a^2+B*U^2 := by
    apply (Nat.dvd_add_right (show b ∣ B^3*b^2 from
      dvd_mul_of_dvd_right (dvd_pow dvd_rfl two_ne_zero) _)).mp
    rw [h2]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hV0 : 0 < V := Nat.pos_of_mul_pos_left (show 0 < b*V by rw [← hv]; positivity)
  have h3 : B^3*b+V = K*h*U := by
    apply Nat.eq_of_mul_eq_mul_left hb
    linarith only [hv,h2]
  have h4 : B^4*U^2 + (B^6*a^2+V^2) = K*h*U*V := by
    linarith only [congrArg (fun x => B^3*x) hv, congrArg (fun x => V*x) h3]
  obtain ⟨W,hw⟩ : U ∣ B^6*a^2+V^2 := by
    apply (Nat.dvd_add_right (show U ∣ B^4*U^2 from
      dvd_mul_of_dvd_right (dvd_pow dvd_rfl two_ne_zero) _)).mp
    rw [h4]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hW0 : 0 < W := Nat.pos_of_mul_pos_left (show 0 < U*W by rw [←hw]; positivity)
  exact ⟨U,V,W,hU0,hV0,hW0,h1,hv.symm,hw.symm⟩

/-- The last two upper cuts are weakened by one and two deleted labels. -/
def Cuts (n r a b c : ℕ) : Prop :=
  (a^2+b^2+c^2)*(n-2)^2 < (n*c)^2 ∧
  (a^2+b^2)*(r-3)^2 < (r*b)^2

private theorem cut (ha : 0 < a) (hd : a ≤ n)
    (hu : (b+c)*(n-a)^2 < n^2*c) : n*b < 2*a*(b+c) := by
  have hn : 0 < n := by omega
  have hge : n^2 ≤ (n-a)^2 + 2*a*n := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hd
    rw [hj, Nat.add_sub_cancel_left]
    nlinarith
  apply Nat.lt_of_mul_lt_mul_right (a:=n)
  linarith only [hu,Nat.mul_le_mul_left (b+c) hge]

/-- hV is controlled by the coefficient denominator alone. -/
theorem small (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hn : 2 ≤ n) (hr : 3 ≤ r) (hB : 0 < B)
    (hl : n*c = r*b) (hh : B*n = h*b)
    (hu : c*U = B*(a^2+b^2)) (hv : b*V = B^3*a^2+B*U^2)
    (ht : Cuts n r a b c) :
    h*V < 36*B^4 ∧ r < 12*b^2 := by
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have h1 := cut (b:=a^2+b^2) (c:=c^2) (by decide : 0 < 2) hn
    (by rw [← mul_pow]; exact ht.1)
  have h2 := cut (b:=a^2) (c:=b^2) (by decide : 0 < 3) hr
    (by rw [← mul_pow]; exact ht.2)
  have h3 : h*a^2 < 6*U := by
    apply Nat.lt_of_mul_lt_mul_right (a:=c)
    have hr' : B*r = h*c := by
      apply Nat.eq_of_mul_eq_mul_right hb
      linarith only [congrArg (fun x => c*x) hh,congrArg (fun x => B*x) hl]
    linarith only [hu,Nat.mul_lt_mul_of_pos_left h2 hB,congrArg (fun x => x*a^2) hr']
  have h4 : U < 2*B*b := by
    apply Nat.lt_of_mul_lt_mul_left (a:=c)
    linarith only [hu,Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hab two_ne_zero) hB,
      Nat.mul_lt_mul_of_pos_left hbc (show 0 < B*b by positivity)]
  have h5 : n*(a^2+b^2) < 12*c^2 := by
    linarith only [h1,Nat.pow_lt_pow_left (hab.trans hbc) two_ne_zero,
      Nat.pow_lt_pow_left hbc two_ne_zero]
  have h6 : h*U^2 < 24*B^3*b := by
    apply Nat.lt_of_mul_lt_mul_right (a:=c^2*b)
    have he : h*U^2*(c^2*b) = B^3*(a^2+b^2)*(n*(a^2+b^2)) := by
      calc
        _ = (h*b)*(c*U)^2 := by ring
        _ = _ := by rw [hu, ← hh]; ring
    rw [he]
    linarith only [Nat.mul_lt_mul_of_pos_left h5 (show 0 < B^3*(a^2+b^2) by positivity),
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hab two_ne_zero)
        (show 0 < B^3*c^2 by positivity)]
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=b)
    linarith only [congrArg (fun x => h*x) hv,
      Nat.mul_lt_mul_of_pos_left (show h*a^2 < 12*B*b by linarith only [h3,h4])
        (show 0 < B^3 by positivity),Nat.mul_lt_mul_of_pos_left h6 hB]
  · nlinarith only [h2, Nat.pow_lt_pow_left hab two_ne_zero,
      Nat.mul_le_mul_left r (show 1 ≤ a^2 from pow_pos ha _)]

/-- Every triple with BL times its value integral has a finite
parameter box. L denotes the LCM of the three roots. -/
structure Box (B n r s L a b c h U V W : ℕ) : Prop where
  posA : 0 < a
  orderAB : a < b
  orderBC : b < c
  posU : 0 < U
  posV : 0 < V
  posW : 0 < W
  div : a ∣ h
  small : h*V < 36*B^4
  bound : r < 12*b^2
  last : s ∣ B*n*r
  w : U*W = B^6*a^2+V^2
  v : b*V = B^3*a^2+B*U^2
  u : c*U = B*(a^2+b^2)
  nEq : B*n = h*b
  lEq : n*c = L
  rEq : r*b = L
  sEq : s*a = L

private theorem support (_hB : 0 < B) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (he : B*((n*r)^2+(n*s)^2+(r*s)^2) = K*(n*r*s)) :
    ((n.lcm r).lcm s)^2 ∣ B*n*r*s ∧ s ∣ B*n*r := by
  have hn' : n ∣ B*(r*s) := monic hn (B^2*(r^2+s^2)) K
    (by linarith only [congrArg (fun x => B*x) he])
  have hr' : r ∣ B*(n*s) := monic hr (B^2*(n^2+s^2)) K
    (by linarith only [congrArg (fun x => B*x) he])
  have hs' : s ∣ B*(n*r) := monic hs (B^2*(n^2+r^2)) K
    (by linarith only [congrArg (fun x => B*x) he])
  let L := (n.lcm r).lcm s
  have h1 : L ∣ B*(r*s) := Nat.lcm_dvd
    (Nat.lcm_dvd hn' (dvd_mul_of_dvd_right (dvd_mul_right _ _) _))
    (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  have h2 : L ∣ B*(n*s) := Nat.lcm_dvd
    (Nat.lcm_dvd (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) hr')
    (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  have h3 : L ∣ B*(n*r) := Nat.lcm_dvd (Nat.lcm_dvd
    (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)) hs'
  refine ⟨?_, by rwa [mul_assoc B]⟩
  change L^2 ∣ _
  rw [pow_two]
  change L * ((n.lcm r).lcm s) ∣ _
  rw [← Nat.lcm_mul_left,← Nat.lcm_mul_left]
  refine Nat.lcm_dvd (Nat.lcm_dvd ?_ ?_) ?_
  · exact (Nat.mul_dvd_mul_right h1 n).trans (by rw [show B*(r*s)*n = B*n*r*s by ring])
  · exact (Nat.mul_dvd_mul_right h2 r).trans (by rw [show B*(n*s)*r = B*n*r*s by ring])
  · exact (Nat.mul_dvd_mul_right h3 s).trans (by rw [show B*(n*r)*s = B*n*r*s by ring])

def triple (n r s : ℕ) : ℚ := 1/(n:ℚ)^2 + (1/(r:ℚ)^2 + 1/(s:ℚ)^2)

theorem tail_box (hB : 0 < B) (hn : 2 ≤ n) (hnr : n < r) (hrs : r < s)
    (hL : L = (n.lcm r).lcm s)
    (hk : triple n r s = (K:ℚ)/((B:ℚ)*L))
    (ht : triple n r s < 1/(↑(n-2:ℕ):ℚ)^2)
    (hz : 1/(r:ℚ)^2 + 1/(s:ℚ)^2 < 1/(↑(r-3:ℕ):ℚ)^2) :
    ∃ a b c h U V W : ℕ, Box B n r s L a b c h U V W := by
  have hn' : 0 < n := by omega
  have hr : 0 < r := by omega
  have hs : 0 < s := by omega
  have hL0 : 0 < L := hL.symm ▸ Nat.lcm_pos (Nat.lcm_pos hn' hr) hs
  obtain ⟨a,ea⟩ : s ∣ L := hL.symm ▸ Nat.dvd_lcm_right _ _
  obtain ⟨b,eb⟩ : r ∣ L := by rw [hL]; exact (Nat.dvd_lcm_right n r).trans (Nat.dvd_lcm_left _ _)
  obtain ⟨c,ec⟩ : n ∣ L := by rw [hL]; exact (Nat.dvd_lcm_left n r).trans (Nat.dvd_lcm_left _ _)
  have ha : 0 < a := Nat.pos_of_mul_pos_left (show 0 < s*a by rwa [←ea])
  have hab : a < b := Nat.lt_of_mul_lt_mul_left (a:=r)
    (by rw [←eb,ea]; exact Nat.mul_lt_mul_of_pos_right hrs ha)
  have hb : 0 < b := by omega
  have hbc : b < c := Nat.lt_of_mul_lt_mul_left (a:=n)
    (by rw [←ec,eb]; exact Nat.mul_lt_mul_of_pos_right hnr hb)
  have hc : 0 < c := by omega
  have e1 : 1/(n:ℚ)^2 = (c:ℚ)^2/L^2 := by rw [ec]; push_cast; field_simp
  have e2 : 1/(r:ℚ)^2 = (b:ℚ)^2/L^2 := by rw [eb]; push_cast; field_simp
  have e3 : 1/(s:ℚ)^2 = (a:ℚ)^2/L^2 := by rw [ea]; push_cast; field_simp
  have ey : triple n r s = ((a:ℚ)^2+b^2+c^2)/L^2 := by
    rw [triple,e1,e2,e3]; ring
  have ez : 1/(r:ℚ)^2+1/(s:ℚ)^2 = ((a:ℚ)^2+b^2)/L^2 := by
    rw [e2,e3]; ring
  have hn2 : 0 < n-2 := by
    by_contra! he
    rw [show n-2 = 0 by omega] at ht
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      div_zero] at ht
    exact (show 0 < triple n r s by unfold triple; positivity).not_ge ht.le
  have hr3 : 0 < r-3 := by omega
  have hcuts : Cuts n r a b c := by
    rw [ey, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at ht
    rw [ez, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hz
    rw [Cuts,←ec,←eb]
    exact ⟨by exact_mod_cast ht,by exact_mod_cast hz⟩
  have he : B*(a^2+b^2+c^2) = K*n*c := by
    rw [ey] at hk
    field_simp at hk
    rw [mul_assoc,←ec]
    have : (B:ℚ)*((a:ℚ)^2+b^2+c^2) = (K:ℚ)*L := by linarith only [hk]
    exact_mod_cast this
  obtain ⟨j,hj⟩ : L ∣ n*r*s := by
    rw [hL]
    exact Nat.lcm_dvd (dvd_mul_of_dvd_left (Nat.lcm_dvd_mul _ _) _) (dvd_mul_left _ _)
  have he' : B*((n*r)^2+(n*s)^2+(r*s)^2) = K*j*(n*r*s) := by
    have e : (B:ℚ)*(n*r*s)*triple n r s = (K:ℚ)*j := by
      rw [hk]
      have hj' : (n:ℚ)*r*s = (L:ℚ)*j := by exact_mod_cast hj
      rw [hj']; field_simp
    unfold triple at e
    field_simp at e
    have : (B:ℚ)*(((n:ℚ)*r)^2+(n*s)^2+(r*s)^2) = (K:ℚ)*j*(n*r*s) := by
      linarith only [e]
    exact_mod_cast this
  obtain ⟨hd,hsl⟩ := support hB hn' hr hs he'
  rw [←hL] at hd
  obtain ⟨g,hg⟩ := hd
  have eh : B*n = (a*g)*b := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < r*s by positivity)
    calc
      _ = L^2*g := by rw [←hg]; ring
      _ = (s*a)*(r*b)*g := by rw [←ea,←eb,pow_two]
      _ = _ := by ring
  obtain ⟨U,V,W,hU,hV,hW,u,v,w⟩ := conjugates hb hc hB eh he
  obtain ⟨H,H'⟩ := small ha hab hbc hn (by omega) hB (ec.symm.trans eb) eh u v hcuts
  exact ⟨a,b,c,a*g,U,V,W,ha,hab,hbc,hU,hV,hW,dvd_mul_right _ _,H,H',hsl,w,v,u,eh,
    ec.symm,eb.symm,ea.symm⟩

/-- Squarefree input controls the denominator of a tail after an arbitrary
prefix. P can be any rational with B²P integral and nonnegative. -/
theorem split {A : ℕ} {P : ℚ} (hB : 0 < B) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (hL : L = (n.lcm r).lcm s) (hc : Nat.Coprime p q) (hq : Squarefree q)
    (hp : P = (A:ℚ)/(B:ℚ)^2) (he : (p:ℚ)/q = P + triple n r s) :
    q ∣ B*L ∧ ∃ K : ℕ, triple n r s = (K:ℚ)/((B:ℚ)*L) := by
  have hq0 := Nat.pos_of_ne_zero hq.ne_zero
  have hL0 : 0 < L := hL.symm ▸ Nat.lcm_pos (Nat.lcm_pos hn hr) hs
  obtain ⟨a,ea⟩ : s ∣ L := hL.symm ▸ Nat.dvd_lcm_right _ _
  obtain ⟨b,eb⟩ : r ∣ L := by rw [hL]; exact (Nat.dvd_lcm_right n r).trans (Nat.dvd_lcm_left _ _)
  obtain ⟨c,ec⟩ : n ∣ L := by rw [hL]; exact (Nat.dvd_lcm_left n r).trans (Nat.dvd_lcm_left _ _)
  have ha : 0 < a := Nat.pos_of_mul_pos_left (show 0 < s*a by rwa [←ea])
  have hb : 0 < b := Nat.pos_of_mul_pos_left (show 0 < r*b by rwa [←eb])
  have hcc : 0 < c := Nat.pos_of_mul_pos_left (show 0 < n*c by rwa [←ec])
  let H := a^2+b^2+c^2
  have ey : triple n r s = (H:ℚ)/L^2 := by
    have e1 : 1/(n:ℚ)^2 = (c:ℚ)^2/L^2 := by rw [ec]; push_cast; field_simp
    have e2 : 1/(r:ℚ)^2 = (b:ℚ)^2/L^2 := by rw [eb]; push_cast; field_simp
    have e3 : 1/(s:ℚ)^2 = (a:ℚ)^2/L^2 := by rw [ea]; push_cast; field_simp
    rw [triple,e1,e2,e3]; unfold H; push_cast; ring
  rw [hp,ey] at he
  have hpoly : p*(B*L)^2 = q*(A*L^2+H*B^2) := by
    field_simp at he
    have h : (p:ℚ)*((B:ℚ)*L)^2 = (q:ℚ)*((A:ℚ)*L^2+H*B^2) := by linarith only [he]
    exact_mod_cast h
  have hd : q ∣ B*L := by
    apply (hq.dvd_pow_iff_dvd two_ne_zero).mp
    apply hc.symm.dvd_of_dvd_mul_left
    rw [hpoly]; exact dvd_mul_right _ _
  refine ⟨hd,?_⟩
  obtain ⟨t,ht⟩ := hd
  have hE : A*L^2+H*B^2 = p*t*(B*L) := by
    apply Nat.eq_of_mul_eq_mul_left hq0
    rw [←hpoly, ht]; ring
  obtain ⟨u,v,huv,hu,hv⟩ := Nat.exists_coprime B L
  generalize eg : B.gcd L = g at hu hv
  have hg : 0 < g := eg ▸ Nat.gcd_pos_of_pos_left L hB
  have h' : A*v^2 + H*u^2 = p*t*u*v := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < g^2 by positivity)
    rw [hu,hv] at hE
    linarith only [hE]
  have hvH : v ∣ H := by
    apply (huv.symm.pow_right 2).dvd_of_dvd_mul_right
    apply (Nat.dvd_add_right (show v ∣ A*v^2 from
      dvd_mul_of_dvd_right (dvd_pow dvd_rfl two_ne_zero) _)).mp
    rw [h']
    exact dvd_mul_left _ _
  obtain ⟨w,hw⟩ := hvH
  refine ⟨u*w, ?_⟩
  rw [ey]
  have hu' : (H:ℚ)*B = (u:ℚ)*w*L := by
    rw [hw,hu,hv]; push_cast; ring
  push_cast
  field_simp
  linarith only [hu']

/-- The four-step arithmetic hypotheses have a version independent of m's
size and assume only two upper cuts adapted to deletion. -/
theorem squarefree_box {P : ℚ} {A : ℕ} (hB : 0 < B) (hn : 2 ≤ n)
    (hnr : n < r) (hrs : r < s) (hc : Nat.Coprime p q) (hq : Squarefree q)
    (hp : P = (A:ℚ)/(B:ℚ)^2) (he : (p:ℚ)/q = P + triple n r s)
    (ht : triple n r s < 1/(↑(n-2:ℕ):ℚ)^2)
    (hz : 1/(r:ℚ)^2 + 1/(s:ℚ)^2 < 1/(↑(r-3:ℕ):ℚ)^2) :
    q ∣ B*n*r ∧ ∃ L a b c h U V W : ℕ, Box B n r s L a b c h U V W := by
  let L := (n.lcm r).lcm s
  obtain ⟨hd,K,hk⟩ := split hB (by omega) (by omega) (by omega) (L:=L) rfl hc hq hp he
  obtain ⟨a,b,c,h,U,V,W,H⟩ := tail_box hB hn hnr hrs (L:=L) rfl hk ht hz
  refine ⟨?_,L,a,b,c,h,U,V,W,H⟩
  apply (hq.dvd_pow_iff_dvd two_ne_zero).mp
  have hl : L ∣ B*n*r := Nat.lcm_dvd
    (Nat.lcm_dvd (dvd_mul_of_dvd_left (dvd_mul_left n B) r) (dvd_mul_left r _)) H.last
  exact hd.trans (by rw [pow_two]; exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left
    (dvd_mul_right B n) r) hl)

theorem Box.bounds (H : Box B n r s L a b c h U V W)
    (hB : 0 < B) (hn : 0 < n) (hr : 0 < r) :
    n < 5 * 36^5 * B^32 ∧ r < 12 * B^2 * n^2 ∧ s ≤ B*n*r := by
  let C := 36*B^4
  have hC : 0 < C := by unfold C; positivity
  have hh : 0 < h := Nat.pos_of_mul_pos_right (show 0 < h*b by rw [← H.nEq]; positivity)
  have hV := H.posV
  have h1 : h ≤ C := (Nat.le_mul_of_pos_right _ hV).trans H.small.le
  have h2 : V ≤ C := (Nat.le_mul_of_pos_left _ hh).trans H.small.le
  have h3 : a ≤ C := (Nat.le_of_dvd hh H.div).trans h1
  have h4 : U ≤ 2*B^6*C^2 := by
    calc
      U ≤ U*W := Nat.le_mul_of_pos_right _ H.posW
      _ = B^6*a^2+V^2 := H.w
      _ ≤ B^6*C^2+B^6*C^2 := Nat.add_le_add (by gcongr)
        ((Nat.pow_le_pow_left h2 2).trans (Nat.le_mul_of_pos_left _ (by positivity)))
      _ = _ := by ring
  have h5 : b ≤ 5*B^13*C^4 := by
    calc
      b ≤ b*V := Nat.le_mul_of_pos_right _ hV
      _ = B^3*a^2+B*U^2 := H.v
      _ ≤ B^13*C^4+B*(2*B^6*C^2)^2 := by
        apply Nat.add_le_add
        · exact Nat.mul_le_mul (Nat.pow_le_pow_right hB (by decide))
            ((Nat.pow_le_pow_left h3 _).trans (Nat.pow_le_pow_right hC (by decide)))
        · gcongr
      _ = _ := by ring
  refine ⟨?_,?_, Nat.le_of_dvd (by positivity) H.last⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=B)
    have hs : h < C := (Nat.le_mul_of_pos_right _ hV).trans_lt H.small
    have hb := H.posA.trans H.orderAB
    rw [H.nEq]
    calc
      _ < C*b := Nat.mul_lt_mul_of_pos_right hs hb
      _ ≤ C*(5*B^13*C^4) := Nat.mul_le_mul_left _ h5
      _ = _ := by unfold C; ring
  · have hb : b ≤ B*n := by rw [H.nEq]; exact Nat.le_mul_of_pos_left _ hh
    exact H.bound.trans_le (by rw [mul_assoc 12, ←mul_pow]; gcongr)

end OMA.Four
#print axioms OMA.Four.squarefree_box
#print axioms OMA.Four.Box.bounds

namespace OMA.Four
open Erdos282 OMA.Markov
variable {m n r s p q k : ℕ} {x y : ℚ} {A : Set ℕ}

def squares : Set ℕ := {n | IsSquare n}
noncomputable abbrev R (x : ℚ) := greedyUnitFractionRem squares x

structure Ready (A : Set ℕ) (x : ℚ) (k : ℕ) : Prop where
  pos : 0 < x
  sub : A ⊆ squares
  all : ∀ j : ℕ, k < j → j^2 ∈ A
  past : ∀ d ∈ A, 1/x ≤ (d:ℚ) → k^2 < d

def upper (x : ℚ) (m : ℕ) := x < 1/(↑(m-1:ℕ):ℚ)^2

def Follows (x : ℚ) (k n : ℕ) : Prop :=
  k < n ∧ 1/(n:ℚ)^2 ≤ x ∧ (n = k+1 ∨ upper x n)

theorem initial (hx : x ∈ Set.Ioo 0 1) : Ready squares x 1 := by
  refine ⟨hx.1,Set.Subset.rfl, fun j _ => ⟨j,pow_two _⟩, ?_⟩
  intro d _ he
  have hi : 1 < 1/x := (lt_div_iff₀ hx.1).mpr (by simpa using hx.2)
  simpa using (show 1 < d by exact_mod_cast hi.trans_le he)

theorem Ready.exists (ha : Ready A x k) : ∃ n, Follows x k n := by
  obtain ⟨n,hn,hl,hm,_,_⟩ := OMA.Markov.next_root ha.pos ha.sub k ha.all
  have hk : k < n := by
    have ht := ha.past _ hn (by rw [Nat.cast_pow]; exact hl)
    by_contra! he
    exact ht.not_ge (Nat.pow_le_pow_left he _)
  have hn0 : 0 < n := by omega
  refine ⟨n,hk,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ ha.pos, mul_comm] at hl
    exact hl
  · by_cases he : n=k+1
    · exact .inl he
    right
    by_contra hu
    have hp : 0 < n-1 := by omega
    have ht : 1/x ≤ (↑((n-1)^2:ℕ):ℚ) := by
      rw [Nat.cast_pow,div_le_iff₀ ha.pos,mul_comm]
      exact (div_le_iff₀ (by positivity)).mp (le_of_not_gt hu)
    exact (Nat.pow_lt_pow_left (by omega : n-1 < n) two_ne_zero).not_ge
      (hm _ (ha.all _ (by omega)) ht)

theorem Ready.advance (ha : Ready A x k) (h : Follows x k n) :
    greedyUnitFractionRem A x 0 = x-1/(n:ℚ)^2 ∧
    (∀ i, greedyUnitFractionRem A x (i+1) =
      greedyUnitFractionRem (A \ {n^2}) (x-1/(n:ℚ)^2) i) ∧
    (0 < x-1/(n:ℚ)^2 → Ready (A \ {n^2}) (x-1/(n:ℚ)^2) n) := by
  obtain ⟨hkn,hl,hu⟩ := h
  have hn : 0 < n := by omega
  have hmin (d : ℕ) (hd : d ∈ A) (he : 1/x ≤ (d:ℚ)) : n^2 ≤ d := by
    have ht := ha.past _ hd he
    obtain ⟨j,hj⟩ := ha.sub hd
    rw [←pow_two] at hj
    rw [hj] at he ht ⊢
    have hkj : k < j := by
      by_contra! hle
      exact ht.not_ge (Nat.pow_le_pow_left hle _)
    apply Nat.pow_le_pow_left
    by_contra! hlt
    have hp : 0 < n-1 := by omega
    have hhi := hu.resolve_left (by omega)
    unfold upper at hhi
    have hle : (j:ℚ)^2 ≤ (↑(n-1:ℕ):ℚ)^2 := by
      exact_mod_cast Nat.pow_le_pow_left (by omega : j ≤ n-1) 2
    rw [Nat.cast_pow, div_le_iff₀ ha.pos] at he
    rw [lt_div_iff₀ (by positivity)] at hhi
    linarith only [he,hhi,mul_le_mul_of_nonneg_right hle ha.pos.le]
  have hd : sInf {d | d ∈ A ∧ 1/x ≤ (d:ℚ)} = n^2 := by
    apply IsLeast.csInf_eq
    refine ⟨⟨ha.all n hkn, ?_⟩, fun d ht => hmin d ht.1 ht.2⟩
    rw [Nat.cast_pow,div_le_iff₀ ha.pos,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hl
  refine ⟨?_,?_,?_⟩
  · rw [greedyUnitFractionRem,if_neg ha.pos.not_ge]
    simp only [hd,Nat.cast_pow]
  · intro i
    rw [greedyUnitFractionRem,if_neg ha.pos.not_ge]
    simp only [hd,Nat.cast_pow]
  · intro hy
    refine ⟨hy,fun d ht => ha.sub ht.1,?_,?_⟩
    · exact fun j hj => ⟨ha.all j (hkn.trans hj),(Nat.pow_lt_pow_left hj two_ne_zero).ne'⟩
    · intro d hmem he
      have hle : n^2 ≤ d := hmin d hmem.1
        ((one_div_le_one_div_of_le hy (sub_le_self x (by positivity))).trans he)
      exact hle.lt_of_ne (Ne.symm hmem.2)

/-- Arithmetic test for an exact four-term greedy word. -/
structure Pattern (x : ℚ) (m n r s : ℕ) : Prop where
  start : 1 < m
  next : m < n
  third : n < r
  last : r < s
  value : x = 1/(m:ℚ)^2 + triple n r s
  firstCut : upper x m
  secondCut : n = m+1 ∨ upper (triple n r s) n
  thirdCut : r = n+1 ∨ upper (1/(r:ℚ)^2+1/(s:ℚ)^2) r

private theorem positive {i : ℕ} (hp : 0 < greedyUnitFractionRem A x i) : 0 < x := by
  by_contra! hh
  rw [greedyUnitFractionRem, if_pos hh] at hp
  exact lt_irrefl _ hp

theorem extract (hx : x ∈ Set.Ioo 0 1)
    (hp : 0 < R x 2) (hz : R x 3 = 0) : ∃ m n r s, Pattern x m n r s := by
  unfold R at hp hz
  have h0 := initial hx
  obtain ⟨m,hm⟩ := h0.exists
  obtain ⟨_,e0,H1⟩ := h0.advance hm
  rw [e0 1] at hp
  rw [e0 2] at hz
  have h1 := H1 (positive hp)
  obtain ⟨n,hn⟩ := h1.exists
  obtain ⟨_,e1,H2⟩ := h1.advance hn
  rw [e1 0] at hp
  rw [e1 1] at hz
  have h2 := H2 (positive hp)
  obtain ⟨r,hr⟩ := h2.exists
  obtain ⟨e2,e2',H3⟩ := h2.advance hr
  rw [e2] at hp
  rw [e2' 0] at hz
  have h3 := H3 hp
  obtain ⟨s,hs⟩ := h3.exists
  rw [(h3.advance hs).1] at hz
  have hsum : x = 1/(m:ℚ)^2 + triple n r s := by unfold triple; linarith only [hz]
  refine ⟨m,n,r,s,hm.1,hn.1,hr.1,hs.1,hsum,?_,?_,?_⟩
  · rcases hm.2.2 with he|hu
    · rw [he]; simpa [upper] using hx.2
    · exact hu
  · rw [show triple n r s = x-1/(m:ℚ)^2 by linarith only [hsum]]
    exact hn.2.2
  · rw [show 1/(r:ℚ)^2+1/(s:ℚ)^2 = x-1/(m:ℚ)^2-1/(n:ℚ)^2 by linarith only [hz]]
    exact hr.2.2

theorem Pattern.realize (H : Pattern x m n r s) (hx : x ∈ Set.Ioo 0 1) :
    0 < R x 2 ∧ R x 3 = 0 := by
  obtain ⟨hm,hn,hr,hs,hv,h0,h1,h2⟩ := H
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  let y := triple n r s
  let z := 1/(r:ℚ)^2 + 1/(s:ℚ)^2
  let w := 1/(s:ℚ)^2
  have hy : 0 < y := by unfold y triple; positivity
  have hz : 0 < z := by unfold z; positivity
  have hw : 0 < w := by unfold w; positivity
  have ey : x-1/(m:ℚ)^2 = y := by unfold y; linarith only [hv]
  have ez : y-1/(n:ℚ)^2 = z := by unfold y triple z; ring
  have ew : z-1/(r:ℚ)^2 = w := by unfold z w; ring
  obtain ⟨_,a,b⟩ := (initial hx).advance (n:=m)
    ⟨hm,(sub_pos.mp (ey.symm ▸ hy : 0 < x-1/(m:ℚ)^2)).le,.inr h0⟩
  rw [ey] at a b
  obtain ⟨_,c,d⟩ := (b hy).advance (n:=n) ⟨hn,le_add_of_nonneg_right hz.le,h1⟩
  rw [ez] at c d
  obtain ⟨e,f,g⟩ := (d hz).advance (n:=r) ⟨hr,le_add_of_nonneg_right hw.le,h2⟩
  rw [ew] at e f g
  have hs1 : 0 < s-1 := by omega
  have hw' : upper w s := by
    unfold upper w
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast Nat.pow_lt_pow_left (by omega : s-1 < s) two_ne_zero
  have e' := ((g hw).advance (n:=s) ⟨hs,le_rfl,.inr hw'⟩).1
  unfold R
  rw [a 1,c 0,e,a 2,c 1,f 0,e']
  exact ⟨hw,sub_self w⟩

end OMA.Four
#print axioms OMA.Four.Pattern.realize
namespace OMA.Four
open Erdos282 OMA.Markov
variable {m n r s p q L a b c h U V W : ℕ} {x : ℚ}

theorem Pattern.box (hc : Nat.Coprime p q) (hq : Squarefree q)
    (H : Pattern ((p:ℚ)/q) m n r s) :
    q ∣ m*n*r ∧ ∃ L a b c h U V W : ℕ, Box m n r s L a b c h U V W := by
  obtain ⟨hm,hn,hr,hs,hv,h0,h1,h2⟩ := H
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := by omega
  have hy : triple n r s < 1/(↑(n-2:ℕ):ℚ)^2 := by
    rcases h1 with he|hu
    · rw [show n-2 = m-1 by omega]
      unfold upper at h0
      linarith only [hv,h0,show 0 < 1/(m:ℚ)^2 by positivity]
    · apply lt_trans hu
      have hf : 0 < n-2 := by omega
      apply one_div_lt_one_div_of_lt (by positivity)
      exact_mod_cast Nat.pow_lt_pow_left (by omega : n-2 < n-1) two_ne_zero
  have hz : 1/(r:ℚ)^2+1/(s:ℚ)^2 < 1/(↑(r-3:ℕ):ℚ)^2 := by
    rcases h2 with he|hu
    · rw [show r-3 = n-2 by omega]
      unfold triple at hy
      linarith only [hy,show 0 < 1/(n:ℚ)^2 by positivity]
    · apply lt_trans hu
      have hf : 0 < r-3 := by omega
      apply one_div_lt_one_div_of_lt (by positivity)
      exact_mod_cast Nat.pow_lt_pow_left (by omega : r-3 < r-1) two_ne_zero
  exact squarefree_box (A:=1) hm0 (by omega) hr hs hc hq (by simp) hv hy hz

/-- Arithmetic reconstruction from two bounded integers and two divisors.
The final Pattern check rejects spurious values from natural division. -/
def Test (x : ℚ) (m h V a U : ℕ) : Prop :=
  let b := (m^3*a^2+m*U^2)/V
  let c := m*(a^2+b^2)/U
  let n := h*b/m
  Pattern x m n (n*c/b) (n*c/a)

def Scan (x : ℚ) (m : ℕ) : Prop :=
  ∃ h ∈ Finset.Ico 1 (36*m^4), ∃ V ∈ Finset.Ico 1 (36*m^4), h*V < 36*m^4 ∧
    ∃ a ∈ h.divisors, ∃ U ∈ (m^6*a^2+V^2).divisors, Test x m h V a U

theorem Box.scan (H : Box m n r s L a b c h U V W) (hp : Pattern x m n r s) :
    Scan x m := by
  have hm : 0 < m := Nat.zero_lt_of_lt hp.start
  have hn : 0 < n := hm.trans hp.next
  have ha := H.posA
  have hb := ha.trans H.orderAB
  have hh : 0 < h := Nat.pos_of_mul_pos_right (show 0 < h*b by rw [←H.nEq]; positivity)
  have hu := H.posU
  have hv := H.posV
  refine ⟨h,Finset.mem_Ico.mpr ⟨hh,(Nat.le_mul_of_pos_right _ hv).trans_lt H.small⟩,
    V,Finset.mem_Ico.mpr ⟨hv,(Nat.le_mul_of_pos_left _ hh).trans_lt H.small⟩,
    H.small,a,Nat.mem_divisors.mpr ⟨H.div,hh.ne'⟩,U,Nat.mem_divisors.mpr
      ⟨⟨W,H.w.symm⟩,by positivity⟩,?_⟩
  have er : n*c = r*b := H.lEq.trans H.rEq.symm
  have es : n*c = s*a := H.lEq.trans H.sEq.symm
  unfold Test
  dsimp only
  rw [←H.v,Nat.mul_div_cancel _ hv,←H.u,Nat.mul_div_cancel _ hu,←H.nEq,
    Nat.mul_div_cancel_left _ hm, show n*c/b = r by rw [er,Nat.mul_div_cancel _ hb],
    show n*c/a = s by rw [es,Nat.mul_div_cancel _ ha]]
  exact hp

private theorem agree (hx : x ∈ Set.Ioo 0 1) (hm : 1 < m)
    (hl : 1/(m:ℚ)^2 ≤ x) (hu : upper x m) (H : Pattern x n r s L) : m = n := by
  have hr : 0 < r := Nat.zero_lt_of_lt H.next
  have hs : 0 < s := hr.trans H.third
  have hL : 0 < L := hs.trans H.last
  have hy : 0 < triple r s L := by unfold triple; positivity
  have he1 := ((initial hx).advance (n:=m) ⟨hm,hl,.inr hu⟩).1
  have he2 := ((initial hx).advance (n:=n)
    ⟨H.start,by rw [H.value]; exact le_add_of_nonneg_right hy.le,.inr H.firstCut⟩).1
  have h : 1/(m:ℚ)^2 = 1/(n:ℚ)^2 := by linarith only [he1,he2]
  rw [one_div,one_div,inv_inj] at h
  have hh : m^2 = n^2 := by exact_mod_cast h
  exact Nat.pow_left_injective two_ne_zero hh

/-- A finite exact classification for each first-root interval. The scan
bound depends only on m. There is no bound assumed on the denominator q. -/
theorem squarefree_four_iff (hx : (p:ℚ)/q ∈ Set.Ioo 0 1) (hc : Nat.Coprime p q)
    (hq : Squarefree q) (hm : 1 < m)
    (hl : 1/(m:ℚ)^2 ≤ (p:ℚ)/q) (hu : upper ((p:ℚ)/q) m) :
    (0 < R ((p:ℚ)/q) 2 ∧ R ((p:ℚ)/q) 3 = 0) ↔ Scan ((p:ℚ)/q) m := by
  constructor
  · rintro ⟨hp,hz⟩
    obtain ⟨m',n,r,s,H⟩ := extract hx hp hz
    obtain rfl := agree hx hm hl hu H
    obtain ⟨_,_,_,_,_,_,_,_,_,hb⟩ := H.box hc hq
    exact hb.scan H
  · rintro ⟨h,_,V,_,_,a,_,U,_,hT⟩
    exact Pattern.realize hT hx

theorem squarefree_height (hx : (p:ℚ)/q ∈ Set.Ioo 0 1) (hc : Nat.Coprime p q)
    (hq : Squarefree q) (hp : 0 < R ((p:ℚ)/q) 2) (hz : R ((p:ℚ)/q) 3 = 0) :
    ∃ m n r s, Pattern ((p:ℚ)/q) m n r s ∧
      n < 5*36^5*m^32 ∧ r < 12*m^2*n^2 ∧ s ≤ m*n*r ∧ q ∣ m*n*r ∧
      q < 12*(5*36^5)^3*m^99 := by
  obtain ⟨m,n,r,s,H⟩ := extract hx hp hz
  obtain ⟨hd,_,_,_,_,_,_,_,_,hb⟩ := H.box hc hq
  have hm := Nat.zero_lt_of_lt H.start
  have hn := hm.trans H.next
  have hr := hn.trans H.third
  obtain ⟨h1,h2,h3⟩ := hb.bounds hm hn hr
  refine ⟨m,n,r,s,H,h1,h2,h3,hd,?_⟩
  calc
    q ≤ m*n*r := Nat.le_of_dvd (by positivity) hd
    _ < m*n*(12*m^2*n^2) := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
    _ = 12*m^3*n^3 := by ring
    _ ≤ 12*m^3*(5*36^5*m^32)^3 := by gcongr
    _ = _ := by ring

end OMA.Four
#print axioms OMA.Four.squarefree_four_iff
#print axioms OMA.Four.squarefree_height
namespace OMA.Four

set_option maxHeartbeats 1000000 in
private theorem first_prime : Nat.Prime 670543337 := by
  apply lucas_primality 670543337 5
  · reduce_mod_char
  intro d hd hdiv
  rw [show 670543337-1 = 2^3*29*557*5189 by decide] at hdiv
  simp only [hd.dvd_mul, hd.squarefree.dvd_pow_iff_dvd (by decide : (3:ℕ) ≠ 0),
    Nat.prime_dvd_prime_iff_eq hd (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hd (by norm_num : Nat.Prime 29),
    Nat.prime_dvd_prime_iff_eq hd (by norm_num : Nat.Prime 557),
    Nat.prime_dvd_prime_iff_eq hd (by norm_num : Nat.Prime 5189)] at hdiv
  rcases hdiv with (((rfl|rfl)|rfl)|rfl) <;> reduce_mod_char <;> decide

set_option maxHeartbeats 1000000 in
private theorem second_prime : Nat.Prime 1947257850649 := by
  apply lucas_primality 1947257850649 14
  · reduce_mod_char
  intro d hd hdiv
  rw [show 1947257850649-1 = 2^3*3*11^2*670543337 by decide] at hdiv
  simp only [hd.dvd_mul, hd.squarefree.dvd_pow_iff_dvd (by decide : (3:ℕ) ≠ 0),
    hd.squarefree.dvd_pow_iff_dvd two_ne_zero,
    Nat.prime_dvd_prime_iff_eq hd (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hd (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hd (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hd first_prime] at hdiv
  rcases hdiv with (((rfl|rfl)|rfl)|rfl) <;> reduce_mod_char <;> decide

private theorem large_squarefree : Squarefree 294475924064818643951570 := by
  let s : Finset ℕ := {2,5,13,17,4517,15149,1947257850649}
  have hpr : ∀ p ∈ s, Nat.Prime p := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton]
    rintro p (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    all_goals first | exact second_prime | norm_num
  have hprod : 294475924064818643951570 = ∏ p ∈ s, p := by norm_num [s]
  rw [hprod]
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp => (hpr p hp).squarefree
  intro p hp q hq hne
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hpr p hp) (hpr q hq)).mpr hne)

/-- A squarefree four-term stop with an initial root of two and
a second root exceeding five billion. -/
theorem large_example :
    let p : ℕ := 73618981016204660996597
    let q : ℕ := 294475924064818643951570
    let x : ℚ := (p:ℚ)/q
    p.Coprime q ∧ Squarefree q ∧ x ∈ Set.Ioo (1/4) (1/2) ∧
    Pattern x 2 5816382805 430343984993429 17322113180283449644210 ∧
    0 < R x 2 ∧ R x 3 = 0 := by
  intro p q x
  have hp : Pattern x 2 5816382805 430343984993429 17322113180283449644210 := by
    constructor <;> norm_num [upper,triple,x,p,q]
  exact ⟨by norm_num [p,q,Nat.Coprime],large_squarefree,
    by norm_num [x,p,q],hp,hp.realize (by norm_num [x,p,q])⟩

end OMA.Four
#print axioms OMA.Four.large_example

namespace OMA.Four
variable {m u n r s : ℕ}

/-- Two integer congruences preserved under alternating exchanges. -/
structure Star (m u : ℕ) : Prop where
  pos : 0 < u
  order : u < m
  left : m ∣ u^2+1
  right : u ∣ m^6+1

private theorem exchange {d k t l w : ℕ} (hd : 2 ≤ d) (hl : 0 < l)
    (ht : t < l) (he : l^d+1=t*w) (hk : l ∣ t^k+1) :
    l < w ∧ l ∣ w^k+1 := by
  have h1 : t*w ≡ 1 [MOD l] := by
    rw [←he]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (show l ∣ l^d from dvd_pow dvd_rfl
      (by omega : d ≠ 0))).add_right 1
  constructor
  · by_contra! h
    have h2 := Nat.mul_le_mul ht.le h
    have h3 := Nat.pow_le_pow_right hl hd
    nlinarith only [h2,h3,he]
  · have h2 := h1.pow k
    rw [mul_pow,one_pow] at h2
    have h3 := (Nat.modEq_zero_iff_dvd.mpr hk).mul_right (w^k)
    rw [add_mul, one_mul, zero_mul] at h3
    rw [add_comm]
    exact Nat.modEq_zero_iff_dvd.mp ((h2.symm.add_right _).trans h3)

theorem Star.grow (H : Star m u) : ∃ n v : ℕ, m < n ∧ Star n v ∧
    u*v = m^6+1 ∧ m*n = v^2+1 := by
  obtain ⟨v,hv⟩ := H.right
  have hm := H.pos.trans H.order
  obtain ⟨h1,h2⟩ := exchange (by decide) hm H.order hv H.left
  obtain ⟨n,hn⟩ := h2
  obtain ⟨h3,h4⟩ := exchange (by decide) (hm.trans h1) h1 hn
    (show v ∣ m^6+1 from ⟨u,by rw [hv,mul_comm]⟩)
  exact ⟨n,v,h1.trans h3,⟨hm.trans h1,h3,⟨m,by rw [hn,mul_comm]⟩,h4⟩,hv.symm,hn.symm⟩

theorem Star.roots (H : Star m u) : ∃ n r : ℕ, n = m^2+u^2 ∧ u*r = (m*n)^2+1 ∧
    m^2 < n ∧ n^2 < r ∧ m*n*r ∣ (n*r)^2+(m*r)^2+(m*n)^2+1 := by
  let n := m^2 + u^2
  have hu := H.pos
  have hm := hu.trans H.order
  have hmn : m^2 < n := Nat.lt_add_of_pos_right (by positivity)
  have hn : 0 < n := by omega
  have hzero (a b : ℕ) : a*b ≡ 0 [MOD a] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hn1 : n ≡ m^2 [MOD u] := by
    simp [n,pow_two]
  have hd : u ∣ (m*n)^2+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have hh := ((hn1.mul_left m).pow 2).add_right 1
    rw [show (m*m^2)^2 = m^6 by ring] at hh
    exact hh.trans (Nat.modEq_zero_iff_dvd.mpr H.right)
  obtain ⟨r,hr⟩ := hd
  have hrn : n^2 < r := by
    have hmu : u ≤ m^2 := H.order.le.trans (by nlinarith)
    apply Nat.lt_of_mul_lt_mul_left (a:=u)
    nlinarith only [Nat.mul_le_mul_right (n^2) hmu,hr]
  have hmr : m ∣ (n*r)^2+1 := by
    have h1 : n ≡ u^2 [MOD m] := by
      simp [n,pow_two]
    have h2 : u*r ≡ 1 [MOD m] := by
      rw [←hr]
      simpa using (Nat.modEq_zero_iff_dvd.mpr (show m ∣ (m*n)^2 from
        dvd_pow (dvd_mul_right _ _) two_ne_zero)).add_right 1
    have h3 : n*r ≡ u [MOD m] := by
      apply (h1.mul_right r).trans
      rw [pow_two,mul_assoc]
      simpa using h2.mul_left u
    exact Nat.modEq_zero_iff_dvd.mp (((h3.pow 2).add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr H.left))
  have hnr : n ∣ (m*r)^2+1 := by
    have h2 : u*r ≡ 1 [MOD n] := by
      rw [←hr]
      simpa using (Nat.modEq_zero_iff_dvd.mpr (show n ∣ (m*n)^2 from
        dvd_pow (dvd_mul_left _ _) two_ne_zero)).add_right 1
    have h3 : (m*r)^2+(u*r)^2 ≡ 0 [MOD n] := by
      rw [show (m*r)^2+(u*r)^2 = n*r^2 by unfold n; ring]
      exact hzero _ _
    exact Nat.modEq_zero_iff_dvd.mp
      (((by simpa using h2.pow 2 : (u*r)^2 ≡ 1 [MOD n]).symm.add_left _).trans h3)
  have hcmn : Nat.Coprime m n := by
    apply Nat.coprime_of_dvd
    intro p hp hpm hpn
    have hpr : p ∣ (n*r)^2 := dvd_pow (dvd_mul_of_dvd_left hpn _) two_ne_zero
    exact hp.not_dvd_one ((Nat.dvd_add_right hpr).mp (hpm.trans hmr))
  have hr' : r ∣ (m*n)^2 + 1 := hr ▸ dvd_mul_left _ _
  have hcr : Nat.Coprime (m*n) r := by
    apply Nat.coprime_of_dvd
    intro p hp hpm hpr
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow hpm two_ne_zero)).mp (hpr.trans hr'))
  refine ⟨n,r,rfl,hr.symm,hmn,hrn,hcr.mul_dvd_of_dvd_of_dvd
    (hcmn.mul_dvd_of_dvd_of_dvd ?_ ?_) ?_⟩
  · rw [show (n*r)^2+(m*r)^2+(m*n)^2+1 = ((n*r)^2+1)+m*(m*(r^2+n^2)) by ring]
    exact dvd_add hmr (dvd_mul_right _ _)
  · rw [show (n*r)^2+(m*r)^2+(m*n)^2+1 = ((m*r)^2+1)+n*(n*(r^2+m^2)) by ring]
    exact dvd_add hnr (dvd_mul_right _ _)
  · rw [show (n*r)^2+(m*r)^2+(m*n)^2+1 = ((m*n)^2+1)+r*(r*(n^2+m^2)) by ring]
    exact dvd_add hr' (dvd_mul_right _ _)

end OMA.Four
#print axioms OMA.Four.Star.roots

namespace OMA.Four
variable {m n r u : ℕ}

private theorem drop (hm : 1 < m) (h : m^2 < n) :
    upper (1/(m:ℚ)^2 + 3/(n:ℚ)^2) m := by
  have hm' : (2:ℚ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℚ) := by linarith
  have hl : (m:ℚ)^2 < n := by exact_mod_cast h
  unfold upper
  rw [Nat.cast_sub (by omega),Nat.cast_one]
  calc
    _ < 1/(m:ℚ)^2 + 3/((m:ℚ)^2)^2 := by gcongr
    _ < _ := by
      have hm1 : 0 < (m:ℚ)-1 := by linarith
      field_simp
      nlinarith [mul_nonneg (sq_nonneg (m:ℚ)) (sub_nonneg.mpr hm')]

/-- The exchange family gives greedy four-term words in the lower window. -/
theorem Star.word (H : Star m u) :
    ∃ n r : ℕ, ∃ x : ℚ,
      Pattern x m n r (m*n*r) ∧ x.den ∣ m*n*r ∧ x ∈ Set.Ioo 0 (1/2) ∧
      0 < R x 2 ∧ R x 3 = 0 := by
  obtain ⟨n,r,_,he,h1,h2,p,hp⟩ := H.roots
  have hu := H.pos
  have hm := H.order
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  have hmn : m < n := by nlinarith
  have hnr : n < r := by nlinarith
  have hn : 0 < n := by omega
  have hr : 0 < r := by omega
  have hrs : r < m*n*r := by
    have hmn' : 1 < m*n := by nlinarith
    nlinarith only [Nat.mul_lt_mul_of_pos_right hmn' hr]
  let s := m*n*r
  have hs : 0 < s := hr.trans hrs
  let x := 1/(m:ℚ)^2+triple n r s
  have hv : x = 1/(m:ℚ)^2+triple n r s := rfl
  have hl : x = (p:ℚ)/s := by
    have hi : ((n:ℚ)*r)^2+((m:ℚ)*r)^2+((m:ℚ)*n)^2+1 = (m:ℚ)*n*r*p := by
      exact_mod_cast hp
    rw [hv,triple]
    unfold s
    push_cast
    field_simp
    linarith only [hi]
  have hd : x.den ∣ s := by
    rw [hl]
    apply Int.natCast_dvd_natCast.mp
    simpa [Rat.divInt_eq_div] using Rat.den_dvd (p:ℤ) (s:ℤ)
  have hp0 : 0 < x := by unfold x triple; positivity
  have hr' : 1/(r:ℚ)^2 < 1/(n:ℚ)^2 := by
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast Nat.pow_lt_pow_left hnr two_ne_zero
  have hs' : 1/(s:ℚ)^2 < 1/(r:ℚ)^2 := by
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast Nat.pow_lt_pow_left hrs two_ne_zero
  have hu1 : x < 1/(m:ℚ)^2 + 3/(n:ℚ)^2 := by
    rw [hv,triple]
    rw [show 3/(n:ℚ)^2 = 3*(1/(n:ℚ)^2) by ring]
    linarith only [hr',hs']
  have hp1 : x < 1/2 := by
    have hl1 : (2:ℚ) ≤ m := by exact_mod_cast hm1
    have hl2 : (5:ℚ) ≤ n := by exact_mod_cast (show 5 ≤ n by nlinarith)
    apply hu1.trans
    calc
      _ ≤ 1/(2:ℚ)^2 + 3/(5:ℚ)^2 := by gcongr
      _ < _ := by norm_num
  have hu2 : triple n r s < 1/(n:ℚ)^2 + 3/(r:ℚ)^2 := by
    unfold triple
    rw [show 3/(r:ℚ)^2 = 3*(1/(r:ℚ)^2) by ring]
    linarith only [hs',show 0 < 1/(s:ℚ)^2 by positivity]
  have hu3 : upper (1/(r:ℚ)^2+1/(s:ℚ)^2) r := by
    have hr1 : 0 < (r:ℚ)-1 := by
      have ht : (1:ℚ) < r := by exact_mod_cast (show 1 < r by omega)
      linarith
    have ha : r ≤ (m*n)^2+1 := by
      rw [←he]
      exact Nat.le_mul_of_pos_left _ hu
    have hb : (r:ℚ)-1 ≤ ((m:ℚ)*n)^2 :=
      sub_le_iff_le_add.mpr (by exact_mod_cast ha)
    have hc : ((r:ℚ)-1)*r^2 ≤ (s:ℚ)^2 := by
      unfold s; push_cast
      rw [mul_pow ((m:ℚ)*n) r]
      gcongr
    unfold upper
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    calc
      _ ≤ 1/(r:ℚ)^2+1/(((r:ℚ)-1)*r^2) :=
        add_le_add_right (one_div_le_one_div_of_le (by positivity) hc) _
      _ < _ := by field_simp; linarith
  have hpat : Pattern x m n r s :=
    ⟨hm1,hmn,hnr,hrs,hv,hu1.trans (drop hm1 h1),
      .inr (hu2.trans (drop (by omega) h2)),.inr hu3⟩
  exact ⟨n,r,x,hpat,hd,⟨hp0,hp1⟩,hpat.realize ⟨hp0,by linarith⟩⟩

/-- At four steps, a squared reduced
denominator dividing the root product allows arbitrarily large first roots
across different inputs. No squarefree denominator assumption is made here. -/
theorem unbounded (N : ℕ) :
    ∃ m n r s : ℕ, ∃ x : ℚ, N < m ∧ Pattern x m n r s ∧ x.den^2 ∣ m*n*r*s ∧
      (x:ℝ) ∈ Set.Ico 0 (Real.pi^2/6-1) ∧ 0 < R x 2 ∧ R x 3 = 0 := by
  have large : ∀ i : ℕ, ∃ m u, i < m ∧ Star m u := by
    intro i
    induction i with
    | zero => exact ⟨2,1,by decide,by constructor <;> decide⟩
    | succ i ih =>
      obtain ⟨m,u,hi,H⟩ := ih
      obtain ⟨n,v,hg,H',_⟩ := H.grow
      exact ⟨n,v,by omega,H'⟩
  obtain ⟨m,u,hm,H⟩ := large N
  obtain ⟨n,r,x,H',hd,⟨hx,hu⟩,he⟩ := H.word
  refine ⟨m,n,r,m*n*r,x,hm,H',by rw [pow_two]; exact Nat.mul_dvd_mul hd hd,?_,he⟩
  have hh : (x:ℝ) < 1/2 := by simpa using (Rat.cast_lt (K:=ℝ)).mpr hu
  exact ⟨by exact_mod_cast hx.le,by nlinarith [Real.pi_gt_three]⟩

end OMA.Four
#print axioms OMA.Four.unbounded
