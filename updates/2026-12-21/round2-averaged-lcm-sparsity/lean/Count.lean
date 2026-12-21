import Sieve

/-! Counting common exceptional squarefree factors at several scales. -/

open Finset Erdos282 Departure SqSparse Real Filter
noncomputable section
namespace SqAmplify

open scoped Classical

def scale (D j c : ℕ) := (2^j)^2 * (2*D) * c
def stops (q : ℕ) := ∃ t, greedyUnitFractionRem {d | IsSquare d} (unit q) t = 0

/-- Independent of the greedy recursion and of the progression.
A witness may have any number of roots and any lcm. -/
def exceptional (b m V j c : ℕ) : Prop :=
  ∃ s, compatible b m s ∧ 0 < L s ∧ scale (modulus b m) j c * S s = L s^2 ∧
    V^(2^j) * R s ^ 2 < S s

def common (b m V : ℕ) (J : Finset ℕ) :=
  (range (V^2+1)).filter (fun c => Squarefree c ∧ (modulus b m).Coprime c ∧
    ∀ j ∈ J, exceptional b m V j c)

def covered (D N : ℕ) (J : Finset ℕ) :=
  (sifted D N).filter (fun i => ∀ j ∈ J, stops (denom j (point D (N+i))))

def valid (b m N : ℕ) (J : Finset ℕ) : Prop :=
  3 ≤ b ∧ Odd m ∧ 2592 * (modulus b m)^2 ≤ N ∧
  exitRoot (Z b m)^3 ≤ (modulus b m)^2*N ∧
  J.Nonempty ∧ ∀ j ∈ J, 2*b+4 ≤ j ∧ 2^j ≤ (modulus b m)^2*N

variable {D b m V j N i : ℕ} {J : Finset ℕ}

theorem kernel_mono (hD : 4 ≤ D) : StrictMono (kernel D) := by
  intro i k lt
  have h : leftFactor D i < leftFactor D k :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left lt (by omega)) _
  have h' : rightFactor D i ≤ rightFactor D k :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ h.le) _
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (by unfold rightFactor; omega))
    (Nat.mul_le_mul_left _ h')

theorem denom_mono (j : ℕ) (h4 : 4 ∣ D) (hD : 4 ≤ D) :
    StrictMono (fun i => denom j (point D i)) := by
  intro i k lt
  dsimp only
  rw [denom_kernel h4,denom_kernel h4]
  exact Nat.mul_lt_mul_of_pos_left (kernel_mono hD lt) (by positivity)

theorem kernel_range (h4 : 4 ∣ D) (hD : 4 ≤ D) (hi : i < N) :
    kernel D (N+i) ≤ (D^2*N)^2 := by
  have e := denom_kernel h4 0 (N+i)
  simp only [denom,pow_zero,one_pow,one_mul] at e
  have h := Nat.pow_le_pow_left (point_bounds hD hi).2 2
  have l := Nat.mul_le_mul_right (kernel D (N+i)) hD
  have e' := (Nat.sub_le (point D (N+i)^2) 1).trans h
  rw [e] at e'
  nlinarith only [e',l,Nat.zero_le (kernel D (N+i))]

theorem range_bound (h4 : 4 ∣ D) (hD : 4 ≤ D) (hi : i < N) (j : ℕ) :
    (2^j*(D^2*N))^2 ≤ scale D j (kernel D (N+i)) ∧
    scale D j (kernel D (N+i)) ≤ 4*(2^j*(D^2*N))^2 := by
  unfold scale
  rw [← denom_kernel h4,denom,mul_pow, mul_left_comm 4]
  obtain ⟨lo,up⟩ := point_bounds hD hi
  exact ⟨Nat.mul_le_mul_left _ (by have := Nat.pow_lt_pow_left lo (by decide : 2 ≠ 0); omega),
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (by nlinarith [Nat.pow_le_pow_left up 2]))⟩

/-- The same kernel is counted once even when every scale needs
a different witness or the stopping heights are incomparable. -/
theorem joint_count (h : valid b m N J) :
    (covered (modulus b m) N J).card ≤ (common b m ((modulus b m)^2*N) J).card := by
  obtain ⟨hb,hm,_,hx,_,hj⟩ := h
  obtain ⟨h4,hD⟩ := modulus_size hb hm
  apply card_le_card_of_injOn (fun i => kernel (modulus b m) (N+i))
  · intro i hi
    obtain ⟨hg,st⟩ := mem_filter.mp hi
    obtain ⟨hr,hs⟩ := mem_filter.mp hg
    have ir := mem_range.mp hr
    have cp := coprime_mod h4 (N+i)
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (kernel_range h4 hD ir)),
      hs,cp.1.mul_right cp.2,?_⟩
    intro j hJ
    obtain ⟨low,up⟩ := hj j hJ
    have hp := (point_bounds hD ir).1
    have hu : 8 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 3 ≤ j)
    obtain ⟨s,hc,eq,hl,loss⟩ :=
      extract hb hm low (hu.trans (up.trans hp.le)) rfl (hx.trans_lt hp) (up.trans hp.le) (st j hJ)
    rw [denom_kernel h4] at eq
    exact ⟨s,hc,hl,eq,lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp.le _)) loss⟩
  · intro i _ k _ eq
    exact Nat.add_left_cancel ((kernel_mono hD).injective eq)

theorem joint_lower (h : valid b m N J) (sq : type_of% @Erdos282.erdos_282.variants.sq) :
    N ≤ 18 * (common b m ((modulus b m)^2*N) J).card := by
  have cnt := joint_count h
  obtain ⟨hb,hm,hn,_,_,hj⟩ := h
  obtain ⟨h4,hD⟩ := modulus_size hb hm
  have sub : sifted (modulus b m) N ⊆ covered (modulus b m) N J := by
    intro i hi
    refine mem_filter.mpr ⟨hi,?_⟩
    intro j hJ
    obtain ⟨low,up⟩ := hj j hJ
    have hu : 8 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 3 ≤ j)
    have hv := hu.trans (up.trans (point_bounds hD (mem_range.mp (mem_filter.mp hi).1)).1.le)
    obtain ⟨t,ht⟩ := eventually_atTop.mp (sq _ (Or.inl (unit_admissible j hv)))
    exact ⟨t,ht t le_rfl⟩
  exact (sieve h4 hD hn).trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans cnt))

def JointDeficit : Prop :=
  ∃ b m N J, valid b m N J ∧ 18 * (common b m ((modulus b m)^2*N) J).card < N

theorem disproof_of_joint (h : JointDeficit) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  obtain ⟨_,_,_,_,hv,lt⟩ := h
  exact fun sq => lt.not_ge (joint_lower hv sq)

/-- A comparison of arithmetic estimates only. It does not use a
disproof or any fact about the existence of terminating words. -/
def ceiling2 (b m : ℕ) (C : ℝ) :=
  ∀ s, compatible b m s → log (S s) ≤ 2*log (R s) + C

theorem no_common {C : ℝ} (hc : ceiling2 b m C) (hv : 0 < V)
    (big : exp C < V) (nonempty : J.Nonempty) : common b m V J = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro c h
  obtain ⟨j,hj⟩ := nonempty
  obtain ⟨s,hshape,_,_,ex⟩ := (mem_filter.mp h).2.2.2 j hj
  have hR : 0 < R s := Nat.radical_pos _
  have hlt : V * R s^2 < S s :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _
      (le_self_pow₀ hv (by positivity : 2^j ≠ 0))) ex
  have loglt := log_lt_log (by positivity) (show (V:ℝ) * R s^2 < S s by exact_mod_cast hlt)
  rw [log_mul (by positivity) (by positivity), log_pow] at loglt
  have hbig := (Real.lt_log_iff_exp_lt (by positivity : 0 < (V:ℝ))).mpr big
  norm_num at loglt
  linarith [hc s hshape]

theorem from_ceiling {C : ℝ} (hb : 3 ≤ b) (hm : Odd m) (hc : ceiling2 b m C) :
    JointDeficit := by
  obtain ⟨B,hB⟩ := exists_nat_gt (exp C)
  let D := modulus b m
  let j := 2*b+4
  let N := 2592*D^2 + exitRoot (Z b m)^3 + 2^j + B + 1
  have hd : 4 ≤ D := (modulus_size hb hm).2
  have hn : N ≤ D^2*N := Nat.le_mul_of_pos_left _ (by positivity)
  have _gx : 0 < (2:ℕ)^j := by positivity
  have hx : exitRoot (Z b m)^3 ≤ D^2*N := le_trans (by unfold N; omega) hn
  have hj : 2^j ≤ D^2*N := le_trans (by unfold N; omega) hn
  have hp : 0 < N := by unfold N; positivity
  have big : exp C < ↑(D^2*N) :=
    hB.trans_le (Nat.cast_le.mpr ((show B ≤ N by unfold N; omega).trans hn))
  refine ⟨b,m,N,{j},⟨hb,hm,by change 2592*D^2 ≤ N; unfold N; omega,hx,
    singleton_nonempty _,?_⟩,?_⟩
  · intro a ha
    rw [mem_singleton.mp ha]
    exact ⟨le_rfl,hj⟩
  · rw [no_common hc (hp.trans_le hn) big (singleton_nonempty _)]
    simpa using hp

theorem prior_ceiling (h : SparseRadical) :
    ∃ (b m : ℕ) (C : ℝ), 3 ≤ b ∧ Odd m ∧ ceiling2 b m C := by
  obtain ⟨θ,ψ,C,_,ht,_,hp,h⟩ := h
  obtain ⟨b,m,hb,hm,_,bound⟩ := h 0
  refine ⟨b,m,C,hb,hm,?_⟩
  intro s hs
  have hR : 0 ≤ log (R s) := log_natCast_nonneg _
  rcases bound s hs.1 hs.2 with hu|⟨_,hu⟩
  · nlinarith
  · nlinarith


theorem prior_implies_deficit (h : SparseRadical) : JointDeficit := by
  obtain ⟨_,_,_,hb,hm,hc⟩ := prior_ceiling h
  exact from_ceiling hb hm hc

end SqAmplify
