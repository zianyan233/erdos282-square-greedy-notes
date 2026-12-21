import Wronskian

/-!
# Jet and height obstructions for the actual square greedy algorithm

The certificate uses the reduced rational and a set of roots. It applies
both at a stop and to the amount already subtracted at any finite time.
-/

open Finset Erdos282 SqInertUpstream SqWitt SqSpectral SqWronskian
namespace SqCertificate

/-- Tests which do not require a rational summation identity as input. -/
def Tests {ι : Type*} (s : Finset ι) (n : ι → ℕ) (a q : ℕ) : Prop :=
  let L := s.lcm n
  let f := fun i => L/n i
  let S := value s f
  (deepMass S ≤ total S ∧ total S + supportCost S + Real.log q ≤
    Real.log a + 2*Real.log L) ∧
  (∀ p : ℕ, p.Prime →
    let T := s.filter (fun i => ¬ p ∣ f i)
    ((p:ℤ) ∣ base p T f ∧ (p:ℤ) ∣ second p T f ↔
      q.factorization p + 2 ≤ a.factorization p + 2 * L.factorization p)) ∧
  (∀ P : ℕ, q*P^2 ∣ a*L^2 →
    let r := fun i => f i % P
    let b := fun i => f i / P
    ∀ i ∈ s, P.Coprime (r i) → 0 < value s r → value s r < P^2 →
      ∃ j ∈ s, ¬ (P:ℤ) ∣ wr (r i) (r j) (b i) (b j))

theorem finite_sum {ι : Type*} {s : Finset ι} {n : ι → ℕ} {a q : ℕ}
    (ha : 0 < a) (hq : 0 < q) (hn : ∀ i ∈ s, 0 < n i)
    (he : (a:ℚ)/q = ∑ i ∈ s, 1/(n i:ℚ)^2) : Tests s n a q := by
  let L := s.lcm n
  have hl : 0 < L := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i hi => (hn i hi).ne')
  have hd : ∀ i ∈ s, n i ∣ L := fun _ hi => dvd_lcm hi
  have hh : q * value s (fun i => L/n i) = a*L^2 := OMA.TerminalLCM.clear hq.ne' hl.ne' hd he
  refine ⟨reciprocal_height ha hq hl hh, fun _ hp => local_test hp ha hq hl hd he, ?_⟩
  intro P hP r b i _ hc hpos hsmall
  apply nonzero_row hc _ hpos hsmall
  rw [← hh] at hP
  have heq : (fun j => r j + P*b j) = fun j => L/n j :=
    funext fun j => Nat.mod_add_div (L/n j) P
  rw [heq]
  exact Nat.dvd_of_mul_dvd_mul_left hq hP

theorem rational {x : ℚ} {s : Finset ℕ} (hx : 0 < x) (hn : ∀ i ∈ s, 0 < i)
    (he : x = ∑ i ∈ s, 1/(i:ℚ)^2) : Tests s id x.num.natAbs x.den := by
  have hr := rat_eq_natAbs_div_den hx
  have ha : 0 < x.num.natAbs := Nat.pos_of_ne_zero fun h => by
    rw [h,Nat.cast_zero,zero_div] at hr
    exact hx.ne' hr
  exact finite_sum ha x.den_pos hn (hr.symm.trans he)

theorem stop {x : ℚ} {t : ℕ} (hx : 0 < x)
    (hz : greedyUnitFractionRem {d | IsSquare d} x t = 0) :
    ∃ (s : Finset ℕ) (hs : s.Nonempty),
      (∀ n ∈ s, 0 < n) ∧ s.card ≤ t+1 ∧
      sInf {d : ℕ | IsSquare d ∧ 1/x ≤ (d:ℚ)} = (s.min' hs)^2 ∧
      Tests s id x.num.natAbs x.den := by
  obtain ⟨s,hs,hn,hc,_,he,hf⟩ := extract_upstream_trace hx hz
  exact ⟨s,hs,hn,hc,hf,rational hx hn he⟩

/-- The terms actually spent by time t. The available set is updated
even when the first chosen denominator is followed by another step. -/
theorem spent (U : Finset ℕ) {x : ℚ} (hx : 0 < x) (t : ℕ) :
    ∃ s : Finset ℕ, s.Nonempty ∧ Disjoint U s ∧ (∀ n ∈ s, 0 < n) ∧ s.card ≤ t+1 ∧
      x - greedyUnitFractionRem (SqAvail U) x t = ∑ i ∈ s, 1/(i:ℚ)^2 := by
  obtain ⟨m,hm,hmu,hpick,hge,_⟩ := least_sqAvail_root U hx
  rw [greedyUnitFractionRem, if_neg hx.not_ge]
  dsimp only
  rw [hpick, Nat.cast_pow]
  have hsingle : ({m} : Finset ℕ).Nonempty ∧ Disjoint U {m} ∧
      (∀ n ∈ ({m} : Finset ℕ), 0 < n) := by simp [hmu,hm]
  cases t with
  | zero => exact ⟨{m},hsingle.1,hsingle.2.1,hsingle.2.2,by simp,by simp⟩
  | succ t =>
    have h0 : 0 ≤ x - 1/(m:ℚ)^2 := by
      rw [sub_nonneg, div_le_iff₀ (by positivity : 0 < (m:ℚ)^2)]
      linarith [(div_le_iff₀ hx).mp hge]
    dsimp only
    rw [sqAvail_diff]
    rcases h0.eq_or_lt with he|hp
    · refine ⟨{m},hsingle.1,hsingle.2.1,hsingle.2.2,by simp,?_⟩
      rw [← he,greedyUnitFractionRem,if_pos le_rfl,sub_zero,sum_singleton]
      linarith
    obtain ⟨s,_,hd,hn,hc,hs⟩ := spent (insert m U) hp t
    have hf := (disjoint_insert_left.mp hd).1
    refine ⟨insert m s,insert_nonempty ..,
      disjoint_insert_right.mpr ⟨hmu,(disjoint_insert_left.mp hd).2⟩,?_,?_,?_⟩
    · simpa using And.intro hm hn
    · rw [card_insert_of_notMem hf]
      omega
    rw [sum_insert hf,← hs]
    ring

theorem upstream (x : ℚ) (hx : 0 < x) (t : ℕ) :
    let y := x - greedyUnitFractionRem {d | IsSquare d} x t
    0 < y ∧ ∃ s : Finset ℕ, s.card ≤ t+1 ∧ (∀ i ∈ s, 0 < i) ∧
      y = ∑ i ∈ s, 1/(i:ℚ)^2 ∧ Tests s id y.num.natAbs y.den := by
  intro y
  obtain ⟨s,hs,_,hn,hc,he⟩ := spent ∅ hx t
  rw [sqAvail_empty] at he
  have hy : 0 < y := by
    unfold y
    rw [he]
    exact sum_pos (fun i hi => by have := hn i hi; positivity) hs
  exact ⟨hy,s,hc,hn,he,rational hy hn he⟩

/-- An isolated pair in an actual stopping trace obeys the same
logarithmic derivative separation, with a partially paid modulus. -/
theorem upstream_pair {r : ℚ} {k : ℕ} (hr : 0 < r)
    (hz : greedyUnitFractionRem {d | IsSquare d} r k = 0) :
    ∃ s : Finset ℕ, s.card ≤ k+1 ∧ r = ∑ i ∈ s, 1/(i:ℚ)^2 ∧
      ∀ M d t x y u v V q : ℕ, 0 < M → 0 < V → 0 < x → 0 < y → 0 < q →
      M = d*t → r.den = d*q → M.Coprime q → M.Coprime V → M.Coprime 2 →
      M*x ∈ s → M*y ∈ s → M*x ≠ M*y →
      (∀ i ∈ (s.erase (M*x)).erase (M*y), i ∣ V) →
      M.Coprime (y*u) → M*t ∣ u^2+v^2 → x*v ≡ y*u [MOD M] →
      wr x y u v ≠ 0 → (↑(M*t) : ℚ)/((x:ℚ)*y) ≤ |(v:ℚ)/y - (u:ℚ)/x| := by
  obtain ⟨s,_,_,hc,_,he,_⟩ := extract_upstream_trace hr hz
  refine ⟨s,hc,he,?_⟩
  intro M d t x y u v V q hM hV hx hy hq hmd hd hmq hmv ho hxs hys hne hn hu href hs hw
  have hy' := mem_erase.mpr ⟨hne.symm,hys⟩
  apply separation hx hy _ hw
  refine (pair_height (a := r.num.natAbs) (n := id) hM hV hx hy hq hmd hmq hmv ho hn ?_
    hu href hs).1
  rw [← hd, ← rat_eq_natAbs_div_den hr, he, ← add_sum_erase s _ hxs,
    ← add_sum_erase _ _ hy', add_assoc]
  rfl

end SqCertificate
