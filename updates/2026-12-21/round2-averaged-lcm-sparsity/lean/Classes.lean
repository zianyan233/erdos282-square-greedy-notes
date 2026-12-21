import Count
import Mathlib.NumberTheory.Pell

/-! Extreme square divisors on an entire geometric progression in one
fixed square class. No radical occurs in the definition of the test. -/

open Finset Erdos282 SqInert SqSparse Departure Filter
noncomputable section
namespace SqAmplify

def allowed (b m A : ℕ) : Prop :=
  0 < A ∧ ¬ IsSquare A ∧ modulus b m ∣ A ∧
    ∀ p : ℕ, p.Prime → p % 4 = 3 → Near p (2^b*m) → Odd (A.factorization p)

def spike (b m q : ℕ) : Prop :=
  ∃ s, compatible b m s ∧ 0 < L s ∧ q*S s = L s^2 ∧
    ∃ w u : ℕ, w^2 ∣ L s ∧ w.Coprime q ∧ 4 ≤ u ∧ q < u^6 ∧ q^u < w^4

variable {A b m v y j q p : ℕ} {s : Finset ℕ}

theorem pell_large (ha : 0 < A) (hn : ¬ IsSquare A) (B : ℕ) :
    ∃ v y : ℕ, B < v ∧ 1 < v ∧ 0 < y ∧ v^2 = 1 + A*y^2 := by
  induction B with
  | zero =>
    obtain ⟨a,hx,hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
      (show 0 < (A:ℤ) by positivity) (fun h => hn (Int.isSquare_natCast_iff.mp h))
    refine ⟨a.x.toNat,a.y.toNat,by omega,by omega,by omega,?_⟩
    have h := a.prop_x
    rw [← Int.toNat_of_nonneg (by omega : 0 ≤ a.x),
      ← Int.toNat_of_nonneg hy.le] at h
    exact_mod_cast h
  | succ B ih =>
    obtain ⟨v,y,hb,hv,hy,e⟩ := ih
    have grow : v < 1+2*A*y^2 := by nlinarith [show 0 < A*y^2 by positivity]
    refine ⟨1+2*A*y^2,2*v*y,by omega,by omega,by positivity,?_⟩
    nlinarith only [congrArg (fun t : ℕ => 4*A*y^2*t) e]

theorem tower_coprime (hv : 8 ≤ v) (ho : v % 2 = 1) (j : ℕ) :
    (tower j v).Coprime (denom j v) := by
  have ht : v^2-1 ∣ (tower j v)^2-1 := by
    clear ho
    induction j generalizing v with
    | zero => exact dvd_refl _
    | succ j ih =>
      have hg : v ≤ grow v := by
        unfold grow
        have : v+1 ≤ 2*v^2 := by nlinarith
        omega
      apply dvd_trans _ (ih (hv.trans hg))
      refine ⟨4*v^2, Nat.sub_eq_of_eq_add ?_⟩
      have hv2 : 1 ≤ v^2 := by nlinarith
      have he : grow v + 1 = 2*v^2 := Nat.sub_add_cancel (by omega)
      have he' := Nat.sub_add_cancel hv2
      nlinarith only [congrArg (fun t : ℕ => t^2) he,he,
        congrArg (fun t : ℕ => t * (4*v^2)) he']
  have hw : 8 ≤ tower j v := hv.trans
    ((le_self_pow₀ (by omega : 1 ≤ v) (by positivity : 2^j ≠ 0)).trans (towerSize _ (by omega)))
  have c : (v^2-1).Coprime ((tower j v)^2) := by
    obtain ⟨d,hd⟩ := ht
    have eq : (tower j v)^2 = 1 + (v^2-1)*d := by
      have : 1 ≤ (tower j v)^2 := by nlinarith
      omega
    rw [eq,Nat.coprime_add_mul_left_right]
    exact Nat.coprime_one_right _
  have oddw : Odd (tower j v) := by
    rw [Nat.odd_iff]
    rcases towerOdd j (show 2 ≤ v by omega) ho with h|⟨rfl,_⟩
    · omega
    · exact ho
  exact (((Nat.coprime_two_right.mpr oddw).pow_right j).pow_right 2).mul_right
    (c.symm.of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)))

theorem gets_top (pp : p.Prime) (mod : p % 4 = 3)
    (hq : 0 < q) (ho : Odd (q.factorization p))
    (hl : 0 < L s) (eq : q*S s = L s^2) :
    p ∣ L s ∧ 3 ≤ (top p s).card ∧ ∀ i ∈ top p s, p ∣ i := by
  have hs : 0 < S s := Nat.pos_of_ne_zero fun z => by
    rw [z,mul_zero] at eq
    exact (show 0 < L s^2 by positivity).ne eq
  have val := congrArg (fun x : ℕ => x.factorization p) eq
  simp only [Nat.factorization_mul hq.ne' hs.ne', Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at val
  obtain ⟨a,e⟩ := ho
  have h1 : p ∣ L s := (pp.dvd_iff_one_le_factorization hl.ne').mpr (by omega)
  have h2 : p ∣ S s := (pp.dvd_iff_one_le_factorization hs.ne').mpr (by omega)
  have h3 := (OMA.TerminalLCM.maxima_many (s := s) (n := id) pp hl.ne' rfl h1 h2).2 mod
  refine ⟨h1,h3,?_⟩
  intro i hi
  obtain ⟨hmem,hu⟩ := mem_filter.mp hi
  have d : i ∣ L s := dvd_lcm (f := id) hmem
  have hdiv : p ∣ L s / i * i := (Nat.div_mul_cancel d).symm ▸ h1
  exact (pp.dvd_mul.mp hdiv).resolve_left hu

theorem spike_of_stop (hc : allowed b m A) (h4 : 4 ∣ modulus b m)
    (hy : 0 < y) (hpell : v^2 = 1+A*y^2) (hv : 8 ≤ v)
    (hx : exitRoot (Z b m)^3 < v) (hj : 2*b+4 ≤ j)
    (lo : 2^j ≤ v) (up : v < (2^j)^2)
    (stop : stops (denom j v)) : spike b m (denom j v) := by
  obtain ⟨ha,_,hd,oddp⟩ := hc
  obtain ⟨t,hit⟩ := stop
  rw [← start_unit j hv] at hit
  obtain ⟨s,h⟩ := from_hit b hv lo hit
  have hq := denom_pos j hv
  have eq : denom j v = A*(2^j*y)^2 := by
    unfold denom
    rw [hpell, Nat.add_sub_cancel_left]
    ring
  have sp : Spaced (exitRoot (Z b m)) s := by
    have eg : 0 < exitRoot (Z b m) := by
      by_contra! he
      have hm0 : 0 < modulus b m := Nat.pos_of_ne_zero fun z => by
        rw [z,zero_dvd_iff] at hd
        omega
      unfold modulus den at hm0
      rw [show exitRoot (Z b m) = 0 by omega] at hm0
      simp at hm0
    refine ⟨fun a hmem => ?_,h.2.1⟩
    have h1 : v ≤ a := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^j)).trans (h.1 a hmem)
    have h2 := hx.trans_le h1
    have h3 : exitRoot (Z b m) ≤ exitRoot (Z b m)^3 := le_self_pow₀ eg (by decide)
    exact ⟨h3.trans_lt h2, h2.trans_le (by nlinarith)⟩
  have hl : 0 < L s := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun a hmem =>
    ((Nat.zero_le _).trans_lt (sp.1 a hmem).1).ne')
  have clear : denom j v * S s = L s ^ 2 := by
    have es : unit (denom j v) = value s := (start_unit j hv).symm.trans h.2.2.1.symm
    simpa [S,L] using OMA.TerminalLCM.clear (a := 1) (n := id) hq.ne' hl.ne'
      (fun _ ha => dvd_lcm (f := id) ha) es
  have debts : Debts b m s := by
    intro p pp mod near
    have o : Odd ((denom j v).factorization p) := by
      obtain ⟨k,hk⟩ := oddp p pp mod near
      rw [eq,Nat.factorization_mul ha.ne' (by positivity), Nat.factorization_pow,
        Finsupp.add_apply, Finsupp.smul_apply,smul_eq_mul]
      exact ⟨k+(2^j*y).factorization p,by omega⟩
    obtain ⟨d,c,a⟩ := gets_top pp mod hq o hl clear
    exact ⟨d,c,a,thirdHeight sp c⟩
  have ht : 4 ≤ (high b s).card := by have := h.2.2.2.2; omega
  have hdvd : modulus b m ∣ L s^2 := by
    rw [← clear,eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  have odd : v % 2 = 1 := by
    have hh : 4 ∣ A*y^2 := dvd_mul_of_dvd_left (h4.trans hd) _
    by_contra he
    have : 2 ∣ v := by omega
    have : 4 ∣ v^2 := by rw [sq]; exact mul_dvd_mul this this
    omega
  have hs : 4 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ j)
  refine ⟨s,⟨⟨sp,ht,debts⟩,dvd_mul_of_dvd_right hdvd _⟩,hl,clear,tower j v,2^j,
    dvd_lcm (f := id) h.2.2.2.1,tower_coprime hv odd j,hs,?_,?_⟩
  · unfold denom
    calc
      _ ≤ (2^j)^2 * v^2 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ < (2^j)^2 * ((2^j)^2)^2 := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left up (by decide)) (by positivity)
      _ = _ := by ring
  · have hlt : denom j v < v^4 := by
      calc
        _ ≤ v^2 * (v^2-1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lo 2)
        _ < v^2 * v^2 := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by positivity) (by decide))
          (by positivity)
        _ = _ := by ring
    calc
      _ < (v^4)^(2^j) := Nat.pow_lt_pow_left hlt (by positivity)
      _ = (v^(2^j))^4 := by rw [← pow_mul, mul_comm 4, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left (towerSize j (by omega)) _

end SqAmplify
