import Classes

/-! Multiplicative intervals of exceptions for every permitted nonsquare class. -/

open Finset Erdos282 Filter SqSparse SqInert Real
noncomputable section
namespace SqAmplify

variable {A b m q : ℕ}

theorem allowed_example (hb : 3 ≤ b) (hm : Odd m) :
    ∃ A, allowed b m A := by
  let v := point (modulus b m) 0
  have hv : 4 ≤ v := by
    have := (modulus_size hb hm).2
    simp only [v,point,mul_zero,add_zero,mul_one]
    omega
  have hv2 : 16 ≤ v^2 := by nlinarith
  refine ⟨v^2-1,by omega,?_,?_,?_⟩
  · rintro ⟨a,ha⟩
    have h1 : a*a+1=v^2 := by omega
    have lt : a < v := by
      by_contra! hh
      nlinarith [Nat.pow_le_pow_left hh 2]
    nlinarith [Nat.pow_le_pow_left (show a+1 ≤ v by omega) 2]
  · simpa only [denom,pow_zero,one_pow,one_mul,v] using modulus_dvd (modulus b m) 0 0
  · intro p pp mod hn
    have hvp : Near p v := point_near hb hm pp mod hn 0
    have un := (plusUnit pp mod hvp).2
    obtain ⟨a,ha,hu⟩ := hvp
    have id : v^2-1 = p*(a*(v+1)) := by
      rw [ha]
      exact Nat.sub_eq_of_eq_add (by ring)
    have hc := pp.not_dvd_mul hu un
    have nz : a*(v+1) ≠ 0 := by intro e; exact hc (e ▸ dvd_zero _)
    rw [id,Nat.factorization_mul pp.ne_zero nz,Finsupp.add_apply,pp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd hc]
    exact ⟨0,rfl⟩

/-- Each of the inputs in one multiplicative interval is admissible.
Its individual hit implies an extreme external square divisor. -/
theorem family_in_class (hb : 3 ≤ b) (hm : Odd m) (hc : allowed b m A) (H : ℕ) :
    ∃ h : ℕ, H < A*h^2 ∧ ∀ i : ℕ, 256^i ≤ A*h^2 →
      (unit (4^i*(A*h^2)) : ℝ) ∈ Set.Ico 0 (Real.pi^2/6-1) ∧
      (stops (4^i*(A*h^2)) → spike b m (4^i*(A*h^2))) := by
  have _pos : 0 < (4:ℕ)^(2*b+8) := by positivity
  let B := H + Departure.exitRoot (Z b m)^3 + 4^(2*b+8) + 8
  obtain ⟨v,y,hv,_,hy,hv2⟩ := pell_large hc.1 hc.2.1 B
  have hv8 : 8 ≤ v := by unfold B at hv; omega
  have hx : Departure.exitRoot (Z b m)^3 < v := by unfold B at hv; omega
  let n := Nat.log 4 v
  let j := n+1
  have large : 2*b+8 ≤ n := Nat.le_log_of_pow_le (by decide : 1 < (4:ℕ))
    (by unfold B at hv; omega)
  have lo : 2^(2*n) ≤ v := by
    rw [pow_mul]
    exact Nat.pow_log_le_self 4 (by omega)
  have up : v < (2^j)^2 := by
    rw [← pow_mul,mul_comm j,pow_mul]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < (4:ℕ)) v
  let q := A*(2^j*y)^2
  have eq : q = denom j v := by
    unfold q denom
    rw [hv2,Nat.add_sub_cancel_left]
    ring
  have qhi : q < (2:ℕ)^(6*j) := by
    rw [eq,mul_comm 6,pow_mul]
    calc
      _ ≤ (2^j)^2 * v^2 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ < (2^j)^2 * ((2^j)^2)^2 := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left up (by decide)) (by positivity)
      _ = _ := by ring
  have qlo : H < q := by
    rw [eq]
    have h : H < v := by unfold B at hv; omega
    have h2 : v+1 ≤ v^2 := by nlinarith
    exact lt_of_lt_of_le (by omega : H < v^2-1) (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨2^j*y,qlo,?_⟩
  intro i hi
  have hi' : 8*i < 6*j := by
    by_contra! hh
    apply (hi.trans_lt qhi).not_ge
    simpa only [pow_mul,show (2:ℕ)^8 = 256 by decide] using
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hh)
  have eq' : 4^i*q = denom (j+i) v := by
    rw [eq]
    unfold denom
    rw [pow_add (2:ℕ) j i,mul_pow,← pow_mul (2:ℕ) i 2,mul_comm i 2,pow_mul (2:ℕ) 2 i]
    norm_num
    ring
  change (unit (4^i*q) : ℝ) ∈ _ ∧ (stops (4^i*q) → spike b m (4^i*q))
  rw [eq']
  refine ⟨unit_admissible _ hv8,spike_of_stop hc (modulus_size hb hm).1 hy hv2 hv8 hx
    (by unfold j; omega) ?_ ?_⟩
  · exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show j+i ≤ 2*n by unfold j at *; omega)).trans lo
  · exact up.trans_le (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_add_right j i)) 2)

def RunGap : Prop :=
  ∃ b m A H : ℕ, 3 ≤ b ∧ Odd m ∧ allowed b m A ∧ ∀ h : ℕ, H < A*h^2 →
    ∃ i : ℕ, 256^i ≤ A*h^2 ∧ ¬ spike b m (4^i*(A*h^2))

theorem disproof_of_run_gap (gap : RunGap) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  obtain ⟨_,_,_,H,hb,hm,hc,h⟩ := gap
  obtain ⟨a,ha,hf⟩ := family_in_class hb hm hc H
  obtain ⟨i,hi,hn⟩ := h a ha
  obtain ⟨ok,necessary⟩ := hf i hi
  intro sq
  obtain ⟨t,ht⟩ := eventually_atTop.mp (sq _ (Or.inl ok))
  exact hn (necessary ⟨t,ht t le_rfl⟩)

/-- Relate the square-only test to the old arithmetic bound directly. -/
theorem spike_large (hq : 0 < q) (h : spike b m q) :
    ∃ s, compatible b m s ∧ q * R s^2 < S s := by
  obtain ⟨s,hc,hl,eq,w,u,d,_,hu,_,gt⟩ := h
  have lt : q < w := by
    by_contra! hh
    exact gt.not_ge ((Nat.pow_le_pow_left hh 4).trans (Nat.pow_le_pow_right hq hu))
  have hr : 0 < R s := Nat.radical_pos _
  refine ⟨s,hc,?_⟩
  apply lt_of_mul_lt_mul_left _ hq.le
  calc
    _ = q^2 * R s^2 := by ring
    _ < w^2 * R s^2 := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left lt (by decide))
      (by positivity)
    _ ≤ _ := (square_price hq hl eq d).2

theorem ceiling_implies_run_gap {C : ℝ} (hb : 3 ≤ b) (hm : Odd m) (hc : ceiling2 b m C) :
    RunGap := by
  obtain ⟨A,ha⟩ := allowed_example hb hm
  obtain ⟨H,hH⟩ := exists_nat_gt (exp C)
  refine ⟨b,m,A,H,hb,hm,ha,?_⟩
  intro h hh
  have p : 0 < A*h^2 := by omega
  refine ⟨0,by rw [pow_zero]; exact p,?_⟩
  rw [pow_zero,one_mul]
  intro hs
  obtain ⟨s,ok,lt⟩ := spike_large p hs
  have hr : 0 < R s := Nat.radical_pos _
  have hg := log_lt_log (by positivity) (show ((A*h^2:ℕ):ℝ) * R s^2 < S s by exact_mod_cast lt)
  rw [log_mul (by positivity) (by positivity),log_pow] at hg
  norm_num only [Nat.cast_ofNat] at hg
  have big := (Real.lt_log_iff_exp_lt (by positivity : 0 < ((A*h^2:ℕ):ℝ))).mpr
    (hH.trans (Nat.cast_lt.mpr hh))
  linarith [hc s ok]

theorem prior_implies_run_gap (h : SparseRadical) : RunGap := by
  obtain ⟨_,_,_,hb,hm,hc⟩ := prior_ceiling h
  exact ceiling_implies_run_gap hb hm hc

end SqAmplify
