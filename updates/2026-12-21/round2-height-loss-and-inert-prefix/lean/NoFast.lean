import Inert

/-! An exclusion directly on the selected integers, valid for arbitrary switching. -/
namespace SqNoFast
open SqHeight SqOrbit SqFour SqProjective SqMenu SqUniform Filter
noncomputable section

variable {n : ℕ → ℕ} {r : ℕ → ℚ} {L D : ℕ}

/-- In a bounded list of rational four-tuples, the parameter chosen for
one occurrence has no required relation to any other parameter. -/
def Templates (n : ℕ → ℕ) (L D : ℕ) : Prop :=
  ∃ A B : Fin L → Fin 4 → Poly,
    (∀ t k, IsCoprime (A t k) (B t k)) ∧ (∀ t, 5*deg (A t 0) (B t 0) ≤ D) ∧
    ∀ᶠ i in atTop, ∃ t z, ∀ k : Fin 4, (A t k).eval z = (n (i+k.val):ℚ)*(B t k).eval z

theorem cover (h : Templates n L D) : Cover n L D := by
  classical
  obtain ⟨A,B,co,bd,h⟩ := h
  let p (t : Fin L) (i : ℕ) := ∃ z, ∀ k : Fin 4,
    (A t k).eval z = (n (i+k.val):ℚ)*(B t k).eval z
  let Live (t : Fin L) := (Set.ofPred (p t)).Infinite
  have live : ∀ᶠ i in atTop, ∃ t, Live t ∧ p t i := by
    have ev : ∀ᶠ i in atTop, ∀ t, p t i → Live t := by
      apply eventually_all.mpr
      intro t
      by_cases u : Live t
      · exact Eventually.of_forall (fun _ _ => u)
      have fin : (Set.ofPred (p t)).Finite := Set.not_infinite.mp u
      obtain ⟨b,hb⟩ := fin.bddAbove
      filter_upwards [eventually_gt_atTop b] with i gt
      exact fun e => (gt.not_ge (hb (show i ∈ Set.ofPred (p t) from e))).elim
    filter_upwards [ev,h] with i good pair
    obtain ⟨t,pair⟩ := pair
    exact ⟨t,good t pair,pair⟩
  obtain ⟨_,t0,ok,_⟩ := live.exists
  let f (t : Fin L) := if Live t then t else t0
  have inf (t) : (Set.ofPred (p (f t))).Infinite := by
    unfold f
    split
    · assumption
    · exact ok
  refine ⟨fun t => Nat.nth (p (f t)),fun t => ?_,?_⟩
  · choose x hx using Nat.nth_mem_of_infinite (inf t)
    refine ⟨Nat.nth_strictMono (inf t),x,A (f t) 0,B (f t) 0,⟨co _ _,fun i => hx i 0⟩,
      bd _,fun k hk => ?_⟩
    exact ⟨A (f t) ⟨k,hk⟩,B (f t) ⟨k,hk⟩,co _ _,fun i => hx i ⟨k,hk⟩⟩
  filter_upwards [live] with i hi
  obtain ⟨t,ht,hp⟩ := hi
  refine ⟨t,?_⟩
  change i ∈ Set.range (Nat.nth (p (f t)))
  rw [Nat.range_nth_of_infinite (inf t),show f t = t by simp [f,ht]]
  exact hp

theorem chooseLength (L : ℕ) (dp : 0 < D) :
    ∃ k : ℕ, 0 < k ∧ 5*(base L D)^k < 2^((L+3)*k)*D^k := by
  let b := base L D
  let a := 2^(L+3)*D
  have l : 2 ≤ a := by
    have q := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ L+3 by omega)
    exact q.trans (Nat.le_mul_of_pos_right _ dp)
  have bp : 0 < b := Nat.sub_pos_of_lt (show 1 < a by omega)
  have ba : b < a := Nat.sub_lt (by omega) one_pos
  have qp : (0:ℚ) < b := by positivity
  have gt : (1:ℚ) < a/(b:ℚ) := (one_lt_div qp).mpr (by exact_mod_cast ba)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (5:ℚ) gt
  refine ⟨k,?_,?_⟩
  · by_contra! z
    have : k = 0 := by omega
    norm_num [this] at hk
  rw [div_pow,lt_div_iff₀ (by positivity)] at hk
  have h : 5*b^k < a^k := by exact_mod_cast hk
  simpa only [a,b,mul_pow,pow_mul] using h

/-- In particular, no covered orbit has arbitrarily long late stretches
of uniformly near-quadratic digit growth. The length depends only on L,D. -/
theorem uniformLength (L : ℕ) (dp : 0 < D) :
    ∃ K : ℕ, 0 < K ∧ ∀ {n : ℕ → ℕ} {r : ℕ → ℚ}, Run n r → Cover n L D →
      ∀ᶠ i in atTop, n (i+K)^2 < n i^(2^K) := by
  obtain ⟨k,kp,exp⟩ := chooseLength L dp
  let K := (L+3)*k
  refine ⟨K,by unfold K; positivity,?_⟩
  intro n r g cov
  obtain ⟨c,cp,ch⟩ := g.cost
  have big : Tendsto (fun i : ℕ => (i:ℚ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [SqUniform.iterate g dp cov,ch,big.eventually (eventually_gt_atTop (8*c)),
    eventually_gt_atTop 1] with i all hi gt ig
  have np : (1:ℚ) < n i := by exact_mod_cast ig.trans_le (g.inc.id_le _)
  have b : H r i ≤ (n i:ℚ)^5 := by
    apply le_of_mul_le_mul_left _ cp
    unfold H
    exact le_trans (by have := htPos (r i); nlinarith) hi
  have a : (n (i+K):ℚ)^2 ≤ H r (i+K) := (SqLoss.root g _).trans (by
    unfold H; linarith [htPos (r (i+K))])
  have t : (n (i+K):ℚ)^2 < (n i:ℚ)^(2^K) := by
    by_contra! bad
    have u := pow_le_pow_left₀ (by positivity) (bad.trans a) (D^k)
    have v := (u.trans (all k)).trans (pow_le_pow_left₀
      (zero_le_one.trans (SqUniform.one _ _)) b _)
    rw [← pow_mul,← pow_mul] at v
    exact (pow_lt_pow_right₀ np exp).not_ge v
  exact_mod_cast t

theorem noFast (g : Run n r) (dp : 0 < D) (c : Templates n L D)
    (fast : ∀ K : ℕ, 0 < K → ∃ᶠ i in atTop, n i^(2^K) ≤ n (i+K)^2) : False := by
  obtain ⟨K,kp,h⟩ := uniformLength L dp
  obtain ⟨_,bad,lt⟩ := ((fast K kp).and_eventually (h g (cover c))).exists
  exact lt.not_ge bad

end
end SqNoFast
