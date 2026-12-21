import Inert
import Upstream

/-!
# A forward test for the Pell exceptional pair

The four large even roots lie strictly before an odd terminal pair.
The comparison after departure is applied to the complete remaining
word. Uniformity in its length is an explicit extra assumption.
-/

open Finset Real Erdos282 Departure SqInert UniqueFactorizationMonoid
noncomputable section
namespace SqSparse

def PellEnd (s : Finset ℕ) : Prop :=
  ∃ g A : ℕ, A^2+1 = 2*g^2 ∧ g ∈ s ∧ g*A ∈ s ∧
    ∀ i ∈ s, i ≤ g ∨ i = g*A

def L (s : Finset ℕ) := s.lcm id
def S (s : Finset ℕ) := ∑ i ∈ s, (L s / i)^2
def R (s : Finset ℕ) : ℕ := radical (L s * S s)
def Z (b m : ℕ) := tower b (2^b*m)
def num (z : ℕ) := 4*z^2+1-3*z
def den (z : ℕ) := 4*z^4*(z-1)*exitRoot z^2

variable {z b m : ℕ} {s : Finset ℕ}

theorem size (hb : 3 ≤ b) (hm : Odd m) :
    8 ≤ Z b m ∧ Z b m % 2 = 1 := by
  have mp : 0 < m := by obtain ⟨v,hv⟩ := hm; omega
  have h8 : 8 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hb
  have ht : 8 ≤ 2^b*m := h8.trans (Nat.le_mul_of_pos_right _ mp)
  refine ⟨ht.trans ((le_self_pow₀ (by omega : 1 ≤ 2^b*m) (by positivity : 2^b ≠ 0)).trans
    (towerSize b (by omega))),?_⟩
  unfold Z
  generalize 2^b*m = T at *
  rw [show tower b T = tower (b-1) (grow T) by
    conv_lhs => rw [show b = b-1+1 by omega,tower]]
  have hg : 2 ≤ grow T ∧ grow T % 2 = 1 := by
    unfold grow
    have : 64 ≤ T^2 := by nlinarith
    omega
  rcases towerOdd (b-1) hg.1 hg.2 with h|h <;> omega

theorem exit_bounds (hz : 8 ≤ z) : 0 < exitRoot z ∧ z^3 ≤ 2 * exitRoot z ∧
    exitRoot z ≤ z^3 := by
  have : z ≤ z^3 := le_self_pow₀ (by omega) (by decide)
  unfold exitRoot
  omega

theorem fraction (hz : 8 ≤ z) (ho : z % 2 = 1) :
    z^2 ≤ num z ∧ num z ≤ 4*z^2 ∧ 0 < den z ∧ den z ≤ 4*z^11 ∧
      (num z:ℚ) / den z = rest z := by
  obtain ⟨hm,_,hu⟩ := exit_bounds hz
  have hsub : 3*z ≤ 4*z^2+1 := by nlinarith
  have hn : num z + 3*z = 4*z^2+1 := Nat.sub_add_cancel hsub
  have hpred : 0 < z-1 := by omega
  refine ⟨by nlinarith,by omega,by unfold den; positivity,?_,?_⟩
  · unfold den
    calc
      _ ≤ 4*z^4*z*(z^3)^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : z-1 ≤ z)) (Nat.pow_le_pow_left hu _)
      _ = _ := by ring
  have eq : 2*exitRoot z + z = 2*z^3+1 := by
    have : z ≤ z^3 := le_self_pow₀ (by omega) (by decide)
    unfold exitRoot
    omega
  have hcast : 2*(exitRoot z:ℚ) + z = 2*(z:ℚ)^3+1 := by exact_mod_cast eq
  have hc : (exitRoot z:ℚ) = ((2:ℚ)*z^3+1-z)/2 := by linarith
  have hnc : (num z:ℚ) + 3*z = 4*(z:ℚ)^2+1 := by exact_mod_cast hn
  have hq : (8:ℚ) ≤ z := by exact_mod_cast hz
  have hsq : 0 < (z:ℚ)^2-1 := by nlinarith
  have h1 : 0 < (z:ℚ)-1 := by linarith
  unfold den rest
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ z)]
  push_cast
  field_simp
  rw [hc,show (num z:ℚ) = 4*(z:ℚ)^2+1-3*z by linarith]
  ring

theorem pell_odd {A g : ℕ} (h : A^2+1 = 2*g^2) :
    ¬ 2 ∣ g ∧ ¬ 2 ∣ g*A ∧ g ≤ A := by
  have hh := congrArg (Nat.cast : ℕ → ZMod 4) h
  push_cast at hh
  have test : ∀ a b : ZMod 4, a^2+1=2*b^2 → 2*b ≠ 0 ∧ 2*(b*a) ≠ 0 := by decide
  have hn (n : ℕ) (h : (2:ZMod 4)*n ≠ 0) : ¬ 2 ∣ n := by
    rintro ⟨k,rfl⟩
    push_cast at h
    exact h (by rw [← mul_assoc, show (2:ZMod 4)*2 = 0 by decide, zero_mul])
  obtain ⟨hg,ha⟩ := test _ _ hh
  exact ⟨hn g hg,hn (g*A) (by simpa using ha),by nlinarith⟩

/-- A Pell pair cannot use even one of the compulsory even roots. -/
theorem pell_height (sp : Spaced (exitRoot z) s) (hp : PellEnd s)
    {w : ℕ} (hw : w ∈ s) (he : 2 ∣ w) :
    (∀ g A : ℕ, A^2+1 = 2*g^2 → (∀ i ∈ s, i ≤ g ∨ i = g*A) → w < g) ∧
      w^3 < 4*L s := by
  have earlier (g A : ℕ) (h : A^2+1 = 2*g^2) (ht : ∀ i ∈ s, i ≤ g ∨ i = g*A) :
      w < g := by
    obtain ⟨h₁,h₂,_⟩ := pell_odd h
    rcases ht w hw with hle|eq
    · exact lt_of_le_of_ne hle fun heq => h₁ (heq ▸ he)
    exact False.elim (h₂ (eq ▸ he))
  refine ⟨earlier,?_⟩
  obtain ⟨g,A,eq,hg,hga,ht⟩ := hp
  have hL : 0 < L s := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i hi =>
    (show 0 < i from lt_of_le_of_lt (Nat.zero_le _) (sp.1 i hi).1).ne')
  apply (sp.2 w hw g hg (earlier g A eq ht)).trans_le
  apply Nat.mul_le_mul_left
  rw [sq]
  exact (Nat.mul_le_mul_left g (pell_odd eq).2.2).trans
    (Nat.le_of_dvd hL (dvd_lcm (f := id) hga))

/-- These restrictions on proposed tails involve no greedy recursion,
summation equality, or exceptional-set assertion. -/
def Shape (b m : ℕ) (s : Finset ℕ) : Prop :=
  Spaced (exitRoot (Z b m)) s ∧
    4 ≤ (s.filter (fun i => 2^(2*b) ∣ 2*i)).card ∧ Debts b m s

theorem large_lcm (hb : 3 ≤ b) (hm : Odd m) (hs : Shape b m s) :
    243 * log (Z b m) < 211 * log 2 + 16 * log (L s) ∧
    (PellEnd s → 729 * log (Z b m) < 665 * log 2 + 16 * log (L s)) := by
  have hz := (size hb hm).1
  have hz0 : 0 < Z b m := by omega
  obtain ⟨h0,hx,_⟩ := exit_bounds hz
  obtain ⟨sp,h4,_⟩ := hs
  obtain ⟨w,hw,hd,hh⟩ := fourthHeight sp h4
  have he : 2 ∣ w := by
    have : 4 ∣ 2*w := (Nat.pow_dvd_pow 2 (show 2 ≤ 2*b by omega)).trans hd
    omega
  have hw0 : 0 < w := h0.trans (sp.1 w hw).1
  have hl : 0 < L s := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i hi =>
    (h0.trans (sp.1 i hi).1).ne')
  have huw : w ≤ L s := Nat.le_of_dvd hl (dvd_lcm (f := id) hw)
  have h₁ := log_le_log (by positivity) (show (Z b m:ℝ)^3 ≤ 2*(exitRoot (Z b m):ℝ)
    by exact_mod_cast hx)
  have h₂ := log_lt_log (by positivity)
    (show (exitRoot (Z b m):ℝ)^81 < ((2:ℝ)^2)^65 * (w:ℝ)^16 by
      norm_num only [show (2:ℝ)^2=4 by norm_num]
      exact_mod_cast hh)
  rw [log_pow, log_mul (by norm_num) (by positivity)] at h₁
  rw [log_pow, log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at h₂
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  refine ⟨by linarith [log_le_log (Nat.cast_pos.mpr hw0) (Nat.cast_le.mpr huw)],?_⟩
  intro hp
  have h₃ := log_lt_log (by positivity)
    (show (w:ℝ)^3 < 4*(L s:ℝ) by exact_mod_cast (pell_height sp hp hw he).2)
  rw [log_pow, log_mul (by norm_num) (by positivity), show (4:ℝ) = 2^2 by norm_num,log_pow] at h₃
  norm_num only [Nat.cast_ofNat] at h₃
  linarith

theorem tail_bounds (hz : 8 ≤ z) (ho : z % 2 = 1) (sp : Spaced (exitRoot z) s)
    (hs : rest z = ∑ i ∈ s, 1/(i:ℚ)^2) :
    2 * log (L s) - 9 * log z - log 4 ≤ log (S s) ∧
      log (R s) ≤ log (L s) + 2 * log z + log 4 ∧
      SqCertificate.Tests s id (num z) (den z) := by
  obtain ⟨hl,hu,hq,hq',hr⟩ := fraction hz ho
  have hn : 0 < num z := lt_of_lt_of_le (by positivity) hl
  have hv : ∀ i ∈ s, 0 < i := fun i hi => (exit_bounds hz).1.trans (sp.1 i hi).1
  have hL : 0 < L s := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i hi => (hv i hi).ne')
  have he : den z * S s = num z * L s ^ 2 :=
    OMA.TerminalLCM.clear (n := id) hq.ne' hL.ne' (fun _ hi => dvd_lcm hi) (hr.trans hs)
  have hS : 0 < S s := Nat.pos_of_ne_zero fun h => by
    rw [h,mul_zero] at he
    exact (show 0 < num z * L s ^ 2 by positivity).ne he
  have hd : R s ∣ num z * L s := by
    apply (exists_dvd_pow_iff_radical_dvd (by positivity : L s*S s ≠ 0)).mp
    refine ⟨3,num z^2*den z,?_⟩
    calc
      (num z * L s)^3 = num z^2 * L s * (num z * L s^2) := by ring
      _ = _ := by rw [← he]; ring
  have hR : 0 < R s := Nat.radical_pos _
  have h₁ := log_le_log (by positivity)
    (show (z:ℝ)^2 ≤ num z by exact_mod_cast hl)
  have h₂ := log_le_log (by positivity)
    (show (num z:ℝ) ≤ 4*(z:ℝ)^2 by exact_mod_cast hu)
  have h₃ := log_le_log (by positivity)
    (show (den z:ℝ) ≤ 4*(z:ℝ)^11 by exact_mod_cast hq')
  have h₄ := congrArg log
    (show (den z:ℝ)*S s = (num z:ℝ) * (L s:ℝ)^2 by exact_mod_cast he)
  have h₅ := log_le_log (by positivity)
    (show (R s:ℝ) ≤ (num z:ℝ) * L s by exact_mod_cast Nat.le_of_dvd (by positivity) hd)
  rw [log_pow] at h₁
  rw [log_mul (by norm_num) (by positivity),log_pow] at h₂ h₃
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow] at h₄
  rw [log_mul (by positivity) (by positivity)] at h₅
  norm_num only [Nat.cast_ofNat] at h₁ h₂ h₃ h₄
  exact ⟨by linarith, by linarith,SqCertificate.finite_sum hn hq hv (hr.trans hs)⟩

theorem forced (hb : 3 ≤ b) (hm : Odd m) {t : ℕ}
    (hit : greedyUnitFractionRem {d | IsSquare d} (seed b m) t = 0) :
    ∃ s, Shape b m s ∧ rest (Z b m) = ∑ i ∈ s, 1/(i:ℚ)^2 ∧
      SqCertificate.Tests s id (num (Z b m)) (den (Z b m)) ∧
      243 * log (Z b m) < 211 * log 2 + 16 * log (L s) ∧
      (PellEnd s → 729 * log (Z b m) < 665 * log 2 + 16 * log (L s)) := by
  obtain ⟨_,_,_,s,_,tr,sp,_,h4,_⟩ := forcedSuffix hb hm hit
  have hshape : Shape b m s := ⟨sp,h4,debts hb hm tr sp⟩
  have hs := traceSum tr
  obtain ⟨hz,ho⟩ := size hb hm
  exact ⟨s,hshape,hs,(tail_bounds hz ho sp hs).2.2,large_lcm hb hm hshape⟩

/-- The conductor bound is requested only when the denominator test
passes. It allows a different exponent on the Pell locus. No bound
on the number of terms is given. -/
def SparseRadical : Prop :=
  ∃ θ ψ C : ℝ, 0 ≤ θ ∧ θ < 342/275 ∧ 0 ≤ ψ ∧ ψ < 1314/761 ∧
    ∀ H : ℝ, ∃ b m : ℕ, 3 ≤ b ∧ Odd m ∧ H < log (Z b m) ∧
      ∀ s : Finset ℕ, Shape b m s → den (Z b m) ∣ num (Z b m) * L s ^ 2 →
        log (S s) ≤ θ*log (R s) + C ∨
        (PellEnd s ∧ log (S s) ≤ ψ*log (R s) + C)

/-- Generic log comparison. K is 243 or 729 according to the position
of the last compulsory even root. -/
theorem ceiling {K D θ C W U Y V : ℝ} (ht : 0 ≤ θ) (hu : θ < 2)
    (hk : 144+32*θ < (2-θ)*K)
    (hg : K*W < D + 16*U)
    (hs : 2*U - 9*W - log 4 ≤ Y) (hr : V ≤ U + 2*W + log 4)
    (hb : Y ≤ θ*V + C) :
    W ≤ ((2-θ)*D + 16*((1+θ)*log 4 + C)) / ((2-θ)*K - (144+32*θ)) := by
  rw [le_div_iff₀ (sub_pos.mpr hk)]
  have h := mul_lt_mul_of_pos_left hg (sub_pos.mpr hu)
  linarith only [h,hs,hb,mul_le_mul_of_nonneg_left hr ht]

theorem disproof_of_sparse (hrad : SparseRadical) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  obtain ⟨θ,ψ,C,hθ,hθ',hψ,hψ',h⟩ := hrad
  let bound := fun θ K D : ℝ =>
    ((2-θ)*D + 16*((1+θ)*log 4 + C)) / ((2-θ)*K - (144+32*θ))
  obtain ⟨b,m,hb,hm,hmax,hbnd⟩ :=
    h (max (bound θ 243 (211*log 2)) (bound ψ 729 (665*log 2)))
  intro hsq
  have hm0 : 0 < m := by obtain ⟨u,hu⟩ := hm; omega
  obtain ⟨t,ht⟩ := Filter.eventually_atTop.mp
    (hsq (seed b m) (Or.inl (admissible hb hm0).2))
  obtain ⟨s,hshape,he,_,hg,hp⟩ := forced hb hm (ht t le_rfl)
  obtain ⟨hz,ho⟩ := size hb hm
  obtain ⟨hs,hr,_⟩ := tail_bounds hz ho hshape.1 he
  have hl : L s ≠ 0 := lcm_ne_zero_iff.mpr fun i hi =>
    ((exit_bounds hz).1.trans (hshape.1.1 i hi).1).ne'
  obtain ⟨_,_,hq,_,hfrac⟩ := fraction hz ho
  have hd : den (Z b m) ∣ num (Z b m)*L s^2 :=
    ⟨S s, (OMA.TerminalLCM.clear (n := id) hq.ne' hl (fun _ hi => dvd_lcm hi)
      (hfrac.trans he)).symm⟩
  rcases hbnd s hshape hd with hu|⟨hpel,hu⟩
  · have hc := ceiling hθ (by linarith) (by linarith) hg hs hr hu
    exact hmax.not_ge (hc.trans (le_max_left ..))
  have hc := ceiling hψ (by linarith) (by linarith) (hp hpel) hs hr hu
  exact hmax.not_ge (hc.trans (le_max_right ..))

end SqSparse
