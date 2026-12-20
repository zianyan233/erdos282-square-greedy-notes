import Departure

/-!
# Simultaneous inert prime constraints on the post-Pell suffix
-/

open Finset Erdos282 Departure
namespace SqInert

variable {s : Finset ℕ} {p z b m t : ℕ} {x : ℚ} {A : Set ℕ}

theorem traceSum (h : Trace A x s) : x = ∑ i ∈ s, 1/(i:ℚ)^2 := by
  induction h with
  | done => simp
  | step _ _ fresh _ ih => rw [sum_insert fresh, ← ih]; ring

/-- A simple denominator factor, possibly before cancelling the numerator. -/
def Simple (p : ℕ) (x : ℚ) : Prop :=
  ∃ a b c : ℕ, ¬ p ∣ a ∧ ¬ p ∣ b ∧ x*(p*b:ℕ) + (p*c:ℕ) = (a:ℚ)

/-- The roots attaining the largest p-part. -/
def top (p : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.filter (fun i => ¬ p ∣ s.lcm id / i)

theorem inertSum (pp : p.Prime) (mod : p % 4 = 3)
    (pos : ∀ i ∈ s, 0 < i) (h : Simple p (∑ i ∈ s, 1/(i:ℚ)^2)) :
    p ∣ s.lcm id ∧ 3 ≤ (top p s).card ∧ ∀ i ∈ top p s, p ∣ i := by
  let L := s.lcm id
  have lp : 0 < L := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr
    (fun i hi => (pos i hi).ne'))
  let f := fun i => L / i
  have e (i : ℕ) (hi : i ∈ s) : f i * i = L :=
    Nat.div_mul_cancel (show i ∣ L from dvd_lcm (f := id) hi)
  obtain ⟨a,b,c,ha,hb,eq⟩ := h
  have clear : (∑ i ∈ s, f i ^ 2)*(p*b) + p*c*L^2 = a*L^2 := by
    have sum : (∑ i ∈ s, (f i:ℚ)^2) = (∑ i ∈ s, 1/(i:ℚ)^2)*(L:ℚ)^2 := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      have di : (f i:ℚ)*i = L := by exact_mod_cast e i hi
      have pi := pos i hi
      rw [← di]; field_simp
    have hq : (∑ i ∈ s, (f i:ℚ)^2)*(p*b:ℕ) + (p*c:ℕ)*(L:ℚ)^2 = a*(L:ℚ)^2 := by
      rw [sum]
      linear_combination (L:ℚ)^2*eq
    exact_mod_cast hq
  have dv : p ∣ L := by
    apply pp.dvd_of_dvd_pow (n := 2)
    apply (pp.dvd_mul.mp _).resolve_left ha
    rw [← clear]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have dz : p ∣ ∑ i ∈ s, f i ^ 2 := by
    obtain ⟨k,hk⟩ := dv
    have v : p ∣ (∑ i ∈ s, f i ^ 2)*b + c*L^2 := by
      refine ⟨a*k^2, Nat.eq_of_mul_eq_mul_left pp.pos ?_⟩
      linear_combination clear + a*(L+p*k)*hk
    have q := (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow (show p ∣ L from ⟨k,hk⟩)
      (by decide : 2 ≠ 0)) c)).mp v
    exact (pp.dvd_mul.mp q).resolve_right hb
  have mem (i : ℕ) (hi : i ∈ top p s) : i ∈ s ∧ ¬ p ∣ f i := mem_filter.mp hi
  have nonempty : (top p s).Nonempty := by
    by_contra hn
    have all (i : ℕ) (hi : i ∈ s) : p ∣ f i := by
      by_contra h'
      exact hn ⟨i, mem_filter.mpr ⟨hi,h'⟩⟩
    have less : L ∣ L / p := by
      apply Finset.lcm_dvd
      intro i hi
      change i ∣ L / p
      obtain ⟨k,hk⟩ := all i hi
      rw [← e i hi, hk, mul_assoc, Nat.mul_div_cancel_left _ pp.pos]
      exact dvd_mul_left _ _
    exact (Nat.div_lt_self lp pp.one_lt).not_ge
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd lp dv) pp.pos) less)
  let _ : Fact p.Prime := ⟨pp⟩
  have nz (i : ℕ) (hi : i ∈ top p s) : (f i:ZMod p) ≠ 0 :=
    fun h' => (mem i hi).2 ((ZMod.natCast_eq_zero_iff _ _).mp h')
  have zero : ∑ i ∈ top p s, (f i:ZMod p)^2 = 0 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr dz
    push_cast at z
    unfold top
    rw [sum_filter_of_ne]
    · exact z
    · intro i _ hn hd
      exact hn (by rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd]; simp)
  refine ⟨dv,?_,fun i hi => (pp.dvd_mul.mp
    ((e i (mem i hi).1).symm ▸ dv : p ∣ f i*i)).resolve_left (mem i hi).2⟩
  by_contra! small
  have sz := card_pos.mpr nonempty
  rcases (show (top p s).card = 1 ∨ (top p s).card = 2 by omega) with h1 | h2
  · obtain ⟨i,hi⟩ := card_eq_one.mp h1
    have u := nz i (by rw [hi]; simp)
    simp [hi,u] at zero
  · obtain ⟨i,j,ne,hi⟩ := card_eq_two.mp h2
    have u := nz i (by rw [hi]; simp)
    rw [hi,sum_pair ne] at zero
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq u (eq_neg_of_add_eq_zero_left zero) mod

def Near (p z : ℕ) := ∃ a, z = 1 + p*a ∧ ¬ p ∣ a

theorem plusUnit (pp : p.Prime) (mod : p % 4 = 3) (h : Near p z) :
    ¬ p ∣ z ∧ ¬ p ∣ z+1 := by
  obtain ⟨a,rfl,_⟩ := h
  have nd : ¬ p ∣ 2 := fun d => by have := Nat.le_of_dvd (by decide : 0 < 2) d; omega
  rw [show 1+p*a+1 = 2+p*a by omega, Nat.dvd_add_left (dvd_mul_right p a),
    Nat.dvd_add_left (dvd_mul_right p a)]
  exact ⟨pp.not_dvd_one,nd⟩

theorem persist (pp : p.Prime) (mod : p % 4 = 3) (h : Near p z) (j : ℕ) :
    Near p (tower j z) := by
  induction j generalizing z with
  | zero => exact h
  | succ j ih =>
    apply ih
    have un := (plusUnit pp mod h).2
    obtain ⟨a,e,ha⟩ := h
    have nd : ¬ p ∣ 2 := fun d => by have := Nat.le_of_dvd (by decide : 0 < 2) d; omega
    refine ⟨2*a*(z+1),?_,pp.not_dvd_mul (pp.not_dvd_mul nd ha) un⟩
    unfold grow
    rw [e]
    have : 2*(1+p*a)^2 = 1 + p*(2*a*(1+p*a+1)) + 1 := by ring
    omega

theorem simpleRest (pp : p.Prime) (mod : p % 4 = 3) (h : Near p z)
    (hz : 8 ≤ z) (odd : z % 4 = 1) : Simple p (rest z) := by
  obtain ⟨uz,uv⟩ := plusUnit pp mod h
  obtain ⟨a,e,ha⟩ := h
  have r : 2 * exitRoot z + z = 2 * z^3 + 1 := by
    have : z ≤ z^3 := le_self_pow₀ (by omega) (by decide)
    unfold exitRoot
    omega
  have um : ¬ p ∣ exitRoot z := by
    intro hd
    have eq := congrArg (Nat.cast : ℕ → ZMod p) r
    have ze := congrArg (Nat.cast : ℕ → ZMod p) e
    push_cast at eq ze
    rw [ZMod.natCast_self,zero_mul,add_zero] at ze
    rw [ze,(ZMod.natCast_eq_zero_iff _ _).mpr hd] at eq
    have de : (↑(2:ℕ) : ZMod p) = 0 := by push_cast; linear_combination -eq
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp de)
    omega
  let d := z^4*a*(z+1)
  have ud := pp.not_dvd_mul (pp.not_dvd_mul (mt pp.dvd_of_dvd_pow uz :
    ¬ p ∣ z^4) ha) uv
  have ue : ¬ p ∣ exitRoot z^2 := mt pp.dvd_of_dvd_pow um
  refine ⟨exitRoot z^2,d*exitRoot z^2,d,ue,pp.not_dvd_mul ud ue,?_⟩
  have id : (p:ℚ)*d = (z:ℚ)^4*((z:ℚ)^2-1) := by
    unfold d
    rw [e]; push_cast; ring
  have zp : (8:ℚ) ≤ z := by exact_mod_cast hz
  have zp' : 0 < (z:ℚ)^2-1 := by nlinarith
  have mp : 0 < exitRoot z := Nat.pos_of_ne_zero (fun h' => um (h' ▸ dvd_zero _))
  unfold rest
  push_cast
  rw [← mul_assoc (p:ℚ), id]
  field_simp
  all_goals ring

/-- One odd m selects any finite set of primes. For L their product, take
2^b m congruent to 1+L modulo L² and to 2^b modulo 2^(b+1). -/
theorem select (b : ℕ) (P : Finset ℕ) (h : ∀ p ∈ P, p.Prime ∧ p % 4 = 3) :
    ∃ m : ℕ, Odd m ∧ ∀ p ∈ P, Near p (2^b*m) := by
  let L := ∏ p ∈ P, p
  have co : Nat.Coprime 2 L := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    have := (h p hp).2
    exact (Nat.coprime_primes Nat.prime_two (h p hp).1).mpr (by omega)
  obtain ⟨T,hT,kT⟩ := Nat.chineseRemainder (co.pow (b+1) 2) (2^b) (1+L)
  obtain ⟨m,rfl⟩ := (hT.dvd_iff (Nat.pow_dvd_pow 2 (Nat.le_succ b))).mpr (dvd_refl _)
  have odd : Odd m := by
    rw [pow_succ] at hT
    have ht : 2^b*m ≡ 2^b*1 [MOD 2^b*2] := by simpa using hT
    exact Nat.odd_iff.mpr (Nat.ModEq.mul_left_cancel' (by positivity) ht)
  refine ⟨m,odd,fun p hp => ?_⟩
  have pp := (h p hp).1
  let l := ∏ q ∈ P.erase p, q
  have Lp : L = p*l := (Finset.mul_prod_erase P id hp).symm
  have lc : ¬ p ∣ l := by
    apply pp.coprime_iff_not_dvd.mp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact (Nat.coprime_primes pp (h q (mem_of_mem_erase hq)).1).mpr
      (mem_erase.mp hq).1.symm
  have po : 0 < m := by obtain ⟨v,hv⟩ := odd; omega
  have pt : 1 ≤ 2^b*m := by change 0 < 2^b*m; positivity
  have hm := kT.sub pt (Nat.le_add_right 1 L) (Nat.ModEq.refl 1)
  rw [Nat.add_sub_cancel_left] at hm
  have pl : p ∣ L := ⟨l,Lp⟩
  have d := (hm.dvd_iff (dvd_pow pl (by decide : 2 ≠ 0))).mpr pl
  obtain ⟨a,ha⟩ := d
  refine ⟨a,by omega,fun pa => lc ?_⟩
  have w := hm.of_dvd ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mpr pl)
  rw [ha,Lp,pow_two] at w
  exact ((Nat.ModEq.mul_left_cancel' pp.ne_zero w).dvd_iff (dvd_refl p)).mp pa

theorem many (r : ℕ) : ∃ P : Finset ℕ, P.card = r ∧ ∀ p ∈ P, p.Prime ∧ p % 4 = 3 := by
  have inf := Nat.infinite_setOfPred_prime_and_eq_mod
    ((ZMod.isUnit_iff_coprime 3 4).mpr (by decide))
  obtain ⟨P,hP,sz⟩ := inf.exists_subset_card_eq r
  refine ⟨P,sz,fun p hp => ?_⟩
  obtain ⟨pp,h⟩ := hP hp
  have e := congrArg ZMod.val h
  rw [ZMod.val_natCast,ZMod.val_natCast] at e
  exact ⟨pp,e⟩

theorem thirdHeight {k : ℕ} (sp : Spaced k s) (cnt : 3 ≤ (top p s).card) :
    ∃ w ∈ top p s, k^27 < 4^19*w^8 := by
  obtain ⟨D,sub,size⟩ := Finset.exists_subset_card_eq cnt
  let F := D.orderEmbOfFin size
  have mem (i : Fin 3) : F i ∈ top p s := sub (D.orderEmbOfFin_mem size i)
  have root (i : Fin 3) : F i ∈ s := (mem_filter.mp (mem i)).1
  have pair {i j : Fin 3} (lt : i < j) : F i ^ 3 < 4 * F j ^ 2 :=
    sp.2 _ (root i) _ (root j) (F.strictMono lt)
  have g₀ : k ^ 3 < 4 * F 0 ^ 2 := (sp.1 _ (root 0)).2
  have g₁ := pair (show (0:Fin 3) < 1 by decide)
  have g₂ := pair (show (1:Fin 3) < 2 by decide)
  refine ⟨F 2,mem 2,?_⟩
  calc
    k^27 = (k^3)^9 := by ring
    _ < (4 * F 0 ^ 2)^9 := Nat.pow_lt_pow_left g₀ (by decide)
    _ = 4^9 * (F 0 ^ 3)^6 := by ring
    _ ≤ 4^9 * (4 * F 1 ^ 2)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g₁.le _)
    _ = 4^15 * (F 1 ^ 3)^4 := by ring
    _ ≤ 4^15 * (4 * F 2 ^ 2)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g₂.le _)
    _ = 4^19 * F 2 ^ 8 := by ring

/-- All prime requirements hold on the very same trace. -/
def Debts (b m : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → Near p (2^b*m) →
    p ∣ s.lcm id ∧ 3 ≤ (top p s).card ∧ (∀ i ∈ top p s, p ∣ i) ∧
    ∃ w ∈ top p s, exitRoot (tower b (2^b*m))^27 < 4^19*w^8

theorem debts (hb : 3 ≤ b) (hm : Odd m)
    (tr : Trace A (rest (tower b (2^b*m))) s)
    (sp : Spaced (exitRoot (tower b (2^b*m))) s) : Debts b m s := by
  intro p pp mod near
  let T := 2^b*m
  have mp : 0 < m := by obtain ⟨v,hv⟩ := hm; omega
  have u : 8 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hb
  have le : 8 ≤ T := by unfold T; nlinarith
  have z8 : 8 ≤ tower b T := le.trans
    ((le_self_pow₀ (by omega : 1 ≤ T) (by positivity : 2^b ≠ 0)).trans
      (towerSize b (by omega : 2 ≤ T)))
  have odd : tower b T % 4 = 1 := by
    rw [show b = b-1+1 by omega, tower]
    have gt : 3 ≤ grow T := by
      unfold grow
      have : 4 ≤ T^2 := by nlinarith
      omega
    have mo : grow T % 2 = 1 := by
      unfold grow
      have : 1 ≤ T^2 := by nlinarith
      omega
    exact (towerOdd _ (by omega : 2 ≤ grow T) mo).resolve_right (by omega)
  have a := simpleRest pp mod (persist pp mod near b) z8 odd
  rw [traceSum tr] at a
  obtain ⟨d,c,v⟩ := inertSum pp mod (fun i hi => (Nat.zero_le _).trans_lt (sp.1 i hi).1) a
  exact ⟨d,c,v,thirdHeight sp c⟩

/-- j preliminary squarings before the b-step Pell block, where b = 2^j a. -/
def layer : ℕ → ℕ → ℕ → ℚ
  | 0, a, m => 1/((2:ℚ)^a)^2 + start a (2^a*m)
  | j+1, a, m => 1/((2:ℚ)^a)^2 + layer j (2*a) m

variable {a j k : ℕ}

theorem layerSize (ha : 2 ≤ a) (hm : 0 < m) (j : ℕ) :
    0 < layer j a m ∧ layer j a m ≤ 2/((2:ℚ)^a)^2 := by
  induction j generalizing a with
  | zero =>
    have u : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha
    have z : (4:ℚ) ≤ ((2^a*m:ℕ):ℚ) := by exact_mod_cast (by nlinarith : 4 ≤ 2^a*m)
    have h : 1 ≤ ((2^a*m:ℕ):ℚ)^2-1 := by nlinarith
    have p : 0 < ((2^a*m:ℕ):ℚ)^2-1 := by linarith
    rw [layer]
    unfold start
    refine ⟨by positivity,?_⟩
    have := one_div_le_one_div_of_le (by positivity : 0 < ((2:ℚ)^a)^2)
      (le_mul_of_one_le_right (by positivity) h)
    exact (add_le_add_right this _).trans (le_of_eq (by ring))
  | succ j ih =>
    obtain ⟨pos,hi⟩ := ih (by omega : 2 ≤ 2*a)
    have u : (4:ℚ) ≤ 2^a := by
      exact_mod_cast (show 4 ≤ 2^a from Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha)
    rw [show (2:ℚ)^(2*a) = (2^a)^2 by rw [mul_comm 2 a,pow_mul]] at hi
    rw [layer]
    refine ⟨by positivity,?_⟩
    have : (2:ℚ)/(((2:ℚ)^a)^2)^2 ≤ 1/((2:ℚ)^a)^2 := by
      field_simp; nlinarith
    exact (add_le_add_right (hi.trans this) _).trans (le_of_eq (by ring))

theorem layerPeel (ha : 2 ≤ a) (hm : 0 < m) (av : Available A k)
    (lt : k < 2^a) (hit : greedyUnitFractionRem A (layer j a m) t = 0) :
    ∃ r B i, t = r+j ∧ Available B i ∧ i < 2^(2^j*a) ∧
      greedyUnitFractionRem B (layer 0 (2^j*a) m) r = 0 := by
  induction j generalizing a A k t with
  | zero => exact ⟨t,A,k,rfl,av,by simpa using lt,by simpa using hit⟩
  | succ j ih =>
    obtain ⟨pos,hi⟩ := layerSize (by omega : 2 ≤ 2*a) hm j
    have u : (4:ℚ) ≤ 2^a := by
      exact_mod_cast (show 4 ≤ 2^a from Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha)
    have bound : layer (j+1) a m * (((2^a:ℕ):ℚ)-1)^2 < 1 := by
      rw [layer,Nat.cast_pow,Nat.cast_ofNat]
      rw [show (2:ℚ)^(2*a) = (2^a)^2 by rw [mul_comm 2 a,pow_mul]] at hi
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (add_le_add_right hi _) (sq_nonneg _))
      field_simp
      nlinarith [show (0:ℚ) ≤ ((2:ℚ)^a)^2*(2^a-4) by
        exact mul_nonneg (sq_nonneg _) (by linarith)]
    obtain ⟨q,tq,aq,hq⟩ := strip av lt pos (by rw [layer]; push_cast; ring) bound hit
    have gt : (2:ℕ)^a < 2^(2*a) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    obtain ⟨r,B,i,rr,aa,gt',hh⟩ := ih (by omega) aq gt hq
    rw [pow_succ, mul_assoc]
    exact ⟨r,B,i,by omega,aa,gt',hh⟩

/-- The first three roots are 1,2,3 in the upper admissible window. -/
def upperSeed (j a m : ℕ) : ℚ := 1+1/4+1/9+layer j a m

theorem windows (ha : 2 ≤ a) (hm : 0 < m) (j : ℕ) :
    (layer j a m:ℝ) ∈ Set.Ico 0 (Real.pi^2/6-1) ∧
    (upperSeed j a m:ℝ) ∈ Set.Ico 1 (Real.pi^2/6) ∧ layer j a m ≤ 1/8 := by
  obtain ⟨p,l⟩ := layerSize ha hm j
  have u : (4:ℚ) ≤ 2^a := by
    exact_mod_cast (show 4 ≤ 2^a from Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha)
  have q : layer j a m ≤ 1/8 := l.trans (by field_simp; nlinarith)
  have r : (layer j a m:ℝ) ≤ 1/8 := by
    have h : (layer j a m:ℝ) ≤ ((1/8:ℚ):ℝ) := by exact_mod_cast q
    norm_num at h; exact h
  have s : (0:ℝ) < layer j a m := by exact_mod_cast p
  refine ⟨⟨s.le,by nlinarith [Real.pi_gt_three]⟩,?_,q⟩
  unfold upperSeed
  push_cast
  constructor <;> nlinarith [Real.pi_gt_three]

def Cost (b m j t : ℕ) : Prop :=
  let T := 2^b*m
  let z := tower b T
  (grow T)^(2^(b-1)) ≤ z ∧ b+j+8 ≤ t+1 ∧
  ∃ B s, Available B (exitRoot z) ∧ Trace B (rest z) s ∧ Spaced (exitRoot z) s ∧
    s.card + b + j + 4 ≤ t+1 ∧ 4 ≤ (s.filter (fun i => 2^(2*b) ∣ 2*i)).card ∧
    (∃ w ∈ s, 2^(2*b) ∣ 2*w ∧ exitRoot z ^ 81 < 4^65*w^16) ∧ Debts b m s

theorem combine (ha : 2 ≤ a) (hb : 3 ≤ 2^j*a) (hm : Odd m)
    (av : Available A k) (lt : k < 2^a)
    (hit : greedyUnitFractionRem A (layer j a m) t = 0) :
    Cost (2^j*a) m j t := by
  have mp : 0 < m := by obtain ⟨v,hv⟩ := hm; omega
  obtain ⟨r,B,i,rr,aa,lt',hh⟩ := layerPeel ha mp av lt hit
  rw [layer] at hh
  obtain ⟨_,len,C,s,u,tr,sp,sz,c,ht⟩ := forcedTail aa lt' hb hm hh
  refine ⟨?_,by omega,C,s,u,tr,sp,by omega,c,ht,debts hb hm tr sp⟩
  let b := 2^j*a
  let T := 2^b*m
  have gt : 2 ≤ grow T := by
    have p : 8 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hb
    have l : 8 ≤ T := by unfold T; nlinarith
    have : 4 ≤ T^2 := by nlinarith
    unfold grow; omega
  change (grow T)^(2^(b-1)) ≤ tower b T
  rw [show tower b T = tower (b-1) (grow T) by
    conv_lhs => rw [show b = b-1+1 by unfold b; omega,tower]]
  exact towerSize _ gt

theorem both (ha : 2 ≤ a) (hb : 3 ≤ 2^j*a) (hm : Odd m) :
    (greedyUnitFractionRem {d | IsSquare d} (layer j a m) t = 0 → Cost (2^j*a) m j t) ∧
    (greedyUnitFractionRem {d | IsSquare d} (upperSeed j a m) t = 0 →
      ∃ r, t = r+3 ∧ Cost (2^j*a) m j r) := by
  have mp : 0 < m := by obtain ⟨v,hv⟩ := hm; omega
  have av : Available {d | IsSquare d} 0 :=
    ⟨Set.Subset.rfl,fun i _ => ⟨i, pow_two i⟩⟩
  have u : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha
  refine ⟨combine ha hb hm av (by omega),fun hit => ?_⟩
  have p := (layerSize ha mp j).1
  have l := (windows ha mp j).2.2
  let y := 1/9+layer j a m
  let x := 1/4+y
  obtain ⟨t₁,eq₁,a₁,h₁⟩ := strip av (by decide : 0 < 1)
    (by unfold x y; positivity : 0 < x) (by unfold upperSeed x y; push_cast; ring)
    (by norm_num) hit
  obtain ⟨t₂,eq₂,a₂,h₂⟩ := strip a₁ (by decide : 1 < 2)
    (by unfold y; positivity : 0 < y) (by unfold x; push_cast; ring)
    (by unfold x y; norm_num; linarith) h₁
  obtain ⟨r,eq₃,a₃,h₃⟩ := strip a₂ (by decide : 2 < 3) p
    (by unfold y; push_cast; ring) (by unfold y; norm_num; linarith) h₂
  exact ⟨r,by omega,combine ha hb hm a₃ (by omega) h₃⟩

/-- The original Round 1 seeds are the special case with one initial
root 4 followed by the b-step tail, for arbitrary b. -/
theorem original (hb : 3 ≤ b) (hm : Odd m)
    (hit : greedyUnitFractionRem {d | IsSquare d} (seed b m) t = 0) : Cost b m 1 t := by
  obtain ⟨_,len,C,s,u,tr,sp,sz,c,ht⟩ := forcedSuffix hb hm hit
  refine ⟨?_,by omega,C,s,u,tr,sp,by omega,c,ht,debts hb hm tr sp⟩
  let T := 2^b*m
  have mp : 0 < m := by obtain ⟨v,hv⟩ := hm; omega
  have p : 8 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hb
  have l : 8 ≤ T := by unfold T; nlinarith
  have gt : 2 ≤ grow T := by
    have : 4 ≤ T^2 := by nlinarith
    unfold grow; omega
  change (grow T)^(2^(b-1)) ≤ tower b T
  rw [show tower b T = tower (b-1) (grow T) by
    conv_lhs => rw [show b = b-1+1 by omega,tower]]
  exact towerSize _ gt

end SqInert
#print axioms SqInert.traceSum
#print axioms SqInert.inertSum
#print axioms SqInert.plusUnit
#print axioms SqInert.persist
#print axioms SqInert.simpleRest
#print axioms SqInert.select
#print axioms SqInert.many
#print axioms SqInert.thirdHeight
#print axioms SqInert.debts
#print axioms SqInert.layerSize
#print axioms SqInert.layerPeel
#print axioms SqInert.windows
#print axioms SqInert.combine
#print axioms SqInert.both
#print axioms SqInert.original
