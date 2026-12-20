-- EXTENDS Recycling.lean
/-
# A necessary congruence at shifted equalities of an infinite strict orbit

The initial state records the first six actual choices for 1/2.
The state (a,L) always means the positive rational a / L².
-/
namespace OMA.Gate
open Erdos282 OMA.Recycling Filter Real

def digit (s : ℕ × ℕ) : ℕ := Nat.sqrt (s.2^2 / s.1) + 1
def advance (s : ℕ × ℕ) : ℕ × ℕ :=
  let g := s.2.gcd (digit s)
  let u := s.2 / g
  let v := digit s / g
  (s.1*v^2-u^2,s.2*v)

def state : ℕ → ℕ × ℕ
  | 0 => (151,660)
  | i+1 => advance (state i)

def a (i : ℕ) := (state i).1
def L (i : ℕ) := (state i).2
def k (i : ℕ) := digit (state i)
def g (i : ℕ) := (L i).gcd (k i)
def u (i : ℕ) := L i / g i
def v (i : ℕ) := k i / g i
def r (i : ℕ) : ℚ := (a i:ℚ)/(L i:ℚ)^2
def allowance (i : ℕ) := (L i^2).gcd (g i^2 * a i)
def residue (i : ℕ) := v i^2 - u i^2 % (v i^2)

theorem coordinates (i : ℕ) (hl : 0 < L i) :
    L i = u i * g i ∧ k i = v i * g i ∧ (u i).Coprime (v i) ∧
    0 < u i ∧ 0 < v i ∧ 0 < g i ∧ L (i+1) = (L i).lcm (k i) := by
  have hk : 0 < k i := Nat.succ_pos _
  have hg : 0 < g i := Nat.gcd_pos_of_pos_left _ hl
  have hu : L i = u i * g i := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have hv : k i = v i * g i := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
  refine ⟨hu,hv,?_,Nat.pos_of_mul_pos_right (hu ▸ hl),Nat.pos_of_mul_pos_right (hv ▸ hk),hg,?_⟩
  · obtain ⟨s,t,h,hs,ht⟩ := Nat.exists_coprime (L i) (k i)
    have he : u i = s := Nat.eq_of_mul_eq_mul_right hg (hu.symm.trans hs)
    have hf : v i = t := Nat.eq_of_mul_eq_mul_right hg (hv.symm.trans ht)
    rwa [he,hf]
  · change L i * v i = _
    apply Nat.eq_of_mul_eq_mul_left hg
    change (L i).gcd (k i) * _ = (L i).gcd (k i) * _
    rw [Nat.gcd_mul_lcm,mul_left_comm]
    exact congrArg (L i * ·) ((mul_comm _ _).trans hv.symm)

theorem lower (i : ℕ) (ha : 0 < a i) : L i^2 < a i*k i^2 := by
  rw [mul_comm]
  exact (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_sqrt' _)

theorem transition (i : ℕ) (ha : 0 < a i) (hl : 0 < L i) :
    0 < a (i+1) ∧ 0 < L (i+1) ∧ a (i+1) + u i^2 = a i * v i^2 ∧
    r i - 1/(k i:ℚ)^2 = r (i+1) := by
  obtain ⟨hu,hv,_,hu0,hv0,hg,_⟩ := coordinates i hl
  have he := lower i ha
  rw [hu,hv,mul_pow,mul_pow,← mul_assoc] at he
  have h := lt_of_mul_lt_mul_right he (by omega)
  have hb : 0 < a (i+1) := Nat.sub_pos_of_lt h
  have hd : L (i+1) = L i * v i := rfl
  have hb' : a (i+1) + u i^2 = a i * v i^2 := Nat.sub_add_cancel h.le
  refine ⟨hb,by rw [hd]; positivity,hb',?_⟩
  have hc : (a (i+1):ℚ) + (u i:ℚ)^2 = (a i:ℚ) * (v i:ℚ)^2 := by exact_mod_cast hb'
  unfold r
  rw [hd,hu,hv]
  push_cast
  rw [show (a (i+1):ℚ) = (a i:ℚ)*(v i:ℚ)^2-(u i:ℚ)^2 by linarith only [hc]]
  field_simp

theorem positive (i : ℕ) : 0 < a i ∧ 0 < L i ∧ r i ≤ 1/16 := by
  induction i with
  | zero => exact ⟨by decide,by decide,by change (151:ℚ)/660^2 ≤ _; norm_num⟩
  | succ i ih =>
    obtain ⟨ha,hl,_,hr⟩ := transition i ih.1 ih.2.1
    refine ⟨ha,hl,?_⟩
    rw [← hr]
    exact (sub_le_self _ (by positivity)).trans ih.2.2

theorem step (i : ℕ) : r i - 1/(k i:ℚ)^2 = r (i+1) :=
  (transition i (positive i).1 (positive i).2.1).2.2.2

theorem pos (i : ℕ) : 0 < r i := by
  obtain ⟨ha,hl,_⟩ := positive i
  unfold r
  positivity

theorem lo (i : ℕ) : 1/(k i:ℚ)^2 < r i := sub_pos.mp (by rw [step]; exact pos _)

theorem large (i : ℕ) : 5 ≤ k i := by
  have h := (lo i).trans_le (positive i).2.2
  have h0 : 0 < k i := Nat.succ_pos _
  rw [div_lt_div_iff₀ (by positivity) (by norm_num),one_mul,one_mul] at h
  have h' : 16 < k i ^ 2 := by exact_mod_cast h
  nlinarith

theorem hi (i : ℕ) : r i ≤ 1/((k i:ℚ)-1)^2 := by
  obtain ⟨ha,hl,_⟩ := positive i
  have hk := large i
  have hc : (1:ℚ) < k i := by exact_mod_cast (show 1 < k i by omega)
  have he : (k i - 1)^2 * a i ≤ L i ^ 2 := by
    apply (Nat.le_div_iff_mul_le ha).mp
    change (Nat.sqrt (L i^2 / a i) + 1 - 1)^2 ≤ _
    rw [Nat.add_sub_cancel,pow_two]
    exact Nat.sqrt_le _
  unfold r
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      ← Nat.cast_one (R:=ℚ),← Nat.cast_sub (show 1 ≤ k i by omega),mul_comm]
  exact_mod_cast he

theorem rising : StrictMono k := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h5 : (5:ℚ) ≤ k i := by exact_mod_cast large i
  have hpos : (0:ℚ) < (k i:ℚ)-1 := by linarith
  have h : (1:ℚ)/((k i:ℚ)-1)^2 < 2/(k i:ℚ)^2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have he : 1/(k (i+1):ℚ)^2 < 1/(k i:ℚ)^2 := by
    linarith only [lo (i+1),step i,hi i,h,show 2/(k i:ℚ)^2=2*(1/(k i:ℚ)^2) by ring]
  have hi0 := large (i+1)
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,one_mul] at he
  have hh : k i^2 < k (i+1)^2 := by exact_mod_cast he
  nlinarith

def Hit (i : ℕ) := ∃ N : ℕ, 0 < N ∧ r (i+1) = 1/(N:ℚ)^2

theorem coprime (i : ℕ) : (a (i+1)).Coprime (v i) := by
  obtain ⟨ha,hl,_⟩ := positive i
  have ht := (transition i ha hl).2.2.1
  have hc := (coordinates i hl).2.2.1
  apply Nat.coprime_of_dvd
  intro p hp hpa hpv
  have hu : p ∣ u i^2 := by
    apply (Nat.dvd_add_right hpa).mp
    rw [ht]
    exact dvd_mul_of_dvd_right (dvd_pow hpv two_ne_zero) _
  exact hp.not_dvd_one (by rw [← hc.gcd_eq_one]; exact Nat.dvd_gcd (hp.dvd_of_dvd_pow hu) hpv)

theorem cost_dvd (i : ℕ) (hh : Hit i) :
    a (i+1) ∣ allowance i ∧ ∃ T : ℕ, 0 < T ∧ a (i+1) = T^2 ∧ T ∣ L i := by
  obtain ⟨N,hN,he⟩ := hh
  obtain ⟨ha,hl,_⟩ := positive i
  obtain ⟨hb,hl',ht,_⟩ := transition i ha hl
  have hw : a (i+1)*N^2 = L (i+1)^2 := by
    unfold r at he
    rw [div_eq_div_iff (by positivity) (by positivity),one_mul] at he
    exact_mod_cast he
  have hN' : N ∣ L (i+1) := (Nat.pow_dvd_pow_iff two_ne_zero).mp
    (by rw [← hw]; exact dvd_mul_left _ _)
  have hd : a (i+1) ∣ L i^2 := by
    apply ((coprime i).pow_right 2).dvd_of_dvd_mul_right
    rw [← mul_pow,show L i*v i = L (i+1) from rfl,← hw]
    exact dvd_mul_right _ _
  have ht' : a (i+1) ∣ g i^2 * a i := by
    apply ((coprime i).pow_right 2).dvd_of_dvd_mul_right
    rw [mul_assoc,← ht,mul_add,← mul_pow (g i) (u i),mul_comm (g i) (u i),
      ← (coordinates i hl).1]
    exact dvd_add (dvd_mul_left _ _) hd
  obtain ⟨T,hT⟩ := hN'
  have heq : a (i+1) = T^2 := Nat.eq_of_mul_eq_mul_right (pow_pos hN 2)
    (by rw [hw,hT,mul_pow,mul_comm])
  refine ⟨Nat.dvd_gcd hd ht',T,?_,heq,(Nat.pow_dvd_pow_iff two_ne_zero).mp (heq ▸ hd)⟩
  exact Nat.pos_of_mul_pos_left (hT ▸ hl')

theorem lower_cost (i : ℕ) : residue i ≤ a (i+1) := by
  obtain ⟨ha,hl,_⟩ := positive i
  obtain ⟨hb,_,ht,_⟩ := transition i ha hl
  have hv := (coordinates i hl).2.2.2.2.1
  have hh : u i^2 / v i^2 < a i :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
  have h₁ := Nat.mul_le_mul_left (v i^2) (show u i^2 / v i^2 + 1 ≤ a i from hh)
  rw [mul_add,mul_one,mul_comm (v i^2) (a i)] at h₁
  have h₂ := Nat.mod_add_div (u i^2) (v i^2)
  unfold residue
  omega

def Candidate (i : ℕ) : Prop :=
  ∃ T : ℕ, 0 < T ∧ T ∣ L i ∧ T^2 ∣ allowance i ∧ (T.Coprime (v i)) ∧
    v i^2 ∣ u i^2 + T^2

theorem necessary (i : ℕ) (hh : Hit i) : Candidate i ∧ residue i ≤ allowance i := by
  obtain ⟨hd,T,hT,he,hl⟩ := cost_dvd i hh
  have hL := (positive i).2.1
  have hp : 0 < allowance i := Nat.gcd_pos_of_pos_left _ (by positivity)
  refine ⟨⟨T,hT,hl,he ▸ hd,?_,?_⟩,(lower_cost i).trans (Nat.le_of_dvd hp hd)⟩
  · exact (coprime i).of_dvd_left (by rw [he]; exact dvd_pow_self _ two_ne_zero)
  · rw [← he,add_comm,(transition i (positive i).1 hL).2.2.1]
    exact dvd_mul_left _ _

theorem strict (i : ℕ) (hm : ¬Hit i) : r (i+1) < 1/((k (i+1):ℚ)-1)^2 := by
  have hn := large (i+1)
  apply lt_of_le_of_ne (hi _)
  intro h
  exact hm ⟨k (i+1)-1,by omega,by rw [Nat.cast_sub (by omega),Nat.cast_one,h]⟩

theorem replay {i : ℕ} (h : ∀ j, i ≤ j → r j < 1/((k j:ℚ)-1)^2)
    (t : ℕ) (A : Set ℕ) (ha : A ⊆ {m | IsSquare m})
    (hf : ∀ j, i ≤ j → k j ^ 2 ∈ A) :
    greedyUnitFractionRem A (r i) t = r (i+t+1) := by
  induction t generalizing i A with
  | zero =>
    have hk := large i
    have hl := ordinary ha (hf i le_rfl) (by omega) (lo i) (h i le_rfl)
    rw [greedyUnitFractionRem,if_neg (pos i).not_ge]
    simp only [hl,Nat.cast_pow,step,Nat.add_zero]
  | succ t ih =>
    have hk := large i
    have hl := ordinary ha (hf i le_rfl) (by omega) (lo i) (h i le_rfl)
    rw [greedyUnitFractionRem,if_neg (pos i).not_ge]
    simp only [hl,Nat.cast_pow,step]
    rw [show i+(t+1)+1=i+1+t+1 by omega]
    refine ih (fun j hj => h j (by omega)) _ (fun _ hm => ha hm.1) ?_
    intro j hj
    refine ⟨hf _ (by omega),?_⟩
    exact (Nat.pow_lt_pow_left (rising hj) two_ne_zero).ne'

theorem window (i : ℕ) : (r i:ℝ) ∈ Set.Ico 0 (π^2/6-1) ∪ Set.Ico 1 (π^2/6) := by
  refine Or.inl ⟨by exact_mod_cast (pos i).le,?_⟩
  have h : (r i:ℝ) ≤ 1/16 := by
    have hh : (r i:ℝ) ≤ ((1/16:ℚ):ℝ) := by exact_mod_cast (positive i).2.2
    norm_num at hh
    exact hh
  nlinarith [Real.pi_gt_three]

theorem frequent (sq : type_of% @Erdos282.erdos_282.variants.sq) (j : ℕ) :
    ∃ i, j ≤ i ∧ Hit i ∧ Candidate i ∧ residue i ≤ allowance i := by
  by_contra bad
  have hh (m : ℕ) (hm : j+1 ≤ m) : r m < 1/((k m:ℚ)-1)^2 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact strict i (fun hi => bad ⟨i,by omega,hi,necessary i hi⟩)
  obtain ⟨t,ht⟩ := (sq (r (j+1)) (window _)).exists
  rw [replay hh t _ Set.Subset.rfl (fun i _ => ⟨k i,pow_two _⟩)] at ht
  exact (pos _).ne' ht

theorem obstruction (h : ∀ᶠ i in atTop, allowance i < residue i ∨ ¬Candidate i) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  intro sq
  obtain ⟨j,hj⟩ := eventually_atTop.mp h
  obtain ⟨i,hi,_,hc,hl⟩ := frequent sq j
  exact (hj i hi).elim hl.not_gt (fun he => he hc)

end OMA.Gate
#print axioms OMA.Gate.obstruction

namespace OMA.Gate
open Erdos282 Filter

/-- No reference to the following digit or state. The gcd fixes h,
then U is fixed and t can be searched among the divisors of g. -/
def Sieve (i : ℕ) : Prop :=
  ∃ h U t : ℕ, 0 < h ∧ 0 < t ∧ (u i^2).gcd (a i) = h^2 ∧
    u i = U*h ∧ t ∣ g i ∧ U.Coprime t ∧ v i^2 ∣ U^2+t^2

theorem sieve (i : ℕ) (hit : Hit i) : Sieve i := by
  obtain ⟨ha,hl,_⟩ := positive i
  obtain ⟨hL,_,hcop,hu,_,_,_⟩ := coordinates i hl
  obtain ⟨_,T,hT,heq,hd⟩ := cost_dvd i hit
  have hv := (transition i ha hl).2.2.1
  rw [heq] at hv
  let h := (u i).gcd T
  obtain ⟨U,t,hc,hU,ht⟩ := Nat.exists_coprime (u i) T
  change u i = U*h at hU
  change T = t*h at ht
  have hh : 0 < h := Nat.gcd_pos_of_pos_left _ hu
  have hc' := (hcop.of_dvd_left (Nat.gcd_dvd_left (u i) T)).pow 2 2
  have eq : (U^2+t^2)*h^2 = a i*v i^2 := by
    rw [add_mul,← mul_pow,← mul_pow,← hU,← ht,add_comm,hv]
  refine ⟨h,U,t,hh,Nat.pos_of_mul_pos_right (ht ▸ hT),?_,hU,?_,hc,?_⟩
  · apply Nat.dvd_antisymm
    · have hd1 := Nat.gcd_dvd_left (u i^2) (a i)
      have hd2 : (u i^2).gcd (a i) ∣ T^2 :=
        (Nat.dvd_add_left hd1).mp (by rw [hv]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
      have hh' := Nat.dvd_gcd hd1 hd2
      rw [hU,ht,mul_pow,mul_pow,Nat.gcd_mul_right,(hc.pow 2 2).gcd_eq_one,one_mul] at hh'
      rw [hU,mul_pow]
      exact hh'
    · exact Nat.dvd_gcd (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 2)
        (hc'.dvd_of_dvd_mul_right (by rw [← eq]; exact dvd_mul_left _ _))
  · apply hc.symm.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_right hh
    rwa [← ht,mul_right_comm,← hU,← hL]
  · exact hc'.symm.dvd_of_dvd_mul_right (by rw [eq]; exact dvd_mul_left _ _)

theorem obstruction_sieve
    (h : ∀ᶠ i in atTop, allowance i < residue i ∨ ¬Sieve i ∨ ¬Candidate i) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  intro sq
  obtain ⟨j,hj⟩ := eventually_atTop.mp h
  obtain ⟨i,hi,hit,hc,hl⟩ := frequent sq j
  rcases hj i hi with he|he|he
  · exact hl.not_gt he
  · exact he (sieve i hit)
  · exact he hc

end OMA.Gate
#print axioms OMA.Gate.obstruction_sieve
