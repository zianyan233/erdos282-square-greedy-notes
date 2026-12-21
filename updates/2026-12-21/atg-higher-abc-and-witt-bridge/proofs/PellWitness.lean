import Pair

/-!
# Unbounded locally compatible Pell data

Each parameter here starts its own strict orbit. The conclusion only
concerns the boundary at index one on that orbit.
-/

open SqInertStrictOrbit SqWindow
namespace SqPellWitness

theorem unbounded (B : ℕ) :
    ∃ g A : ℕ, B < g ∧ 0 < A ∧ A^2+1 = 2*g^2 := by
  induction B with
  | zero => exact ⟨1,1,by decide⟩
  | succ B ih =>
    obtain ⟨g,A,hg,hA,h⟩ := ih
    refine ⟨2*A+3*g,3*A+4*g,by omega,by omega,?_⟩
    nlinarith only [h]

theorem local_hit {g A : ℕ} (hg : 6 ≤ g) (he : A^2+1 = 2*g^2) :
    orbN 2 A 0 = g ∧ orbN 2 A 1 = g*A+1 ∧ boundary 2 A 1 := by
  have h₀ : orbN 2 A 0 = g := by
    change Nat.sqrt (A^2 / 2) + 1 = g
    have hlo : g - 1 ≤ Nat.sqrt (A^2/2) := by
      rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by decide)]
      have he' : g-1+1 = g := by omega
      nlinarith
    have hhi : Nat.sqrt (A^2/2) < g := by
      rw [Nat.sqrt_lt,Nat.div_lt_iff_lt_mul (by decide)]
      linarith
    omega
  have h₁ : orbA 2 A 1 = 1 := by
    have hh := orbA_step (M₀ := A) (by decide : 0 < 2) 0
    rw [h₀] at hh
    change orbA 2 A 1 + A^2 = 2*g^2 at hh
    omega
  have hm : orbM 2 A 1 = g*A := by rw [orbM_step,h₀,mul_comm]; rfl
  have hn : orbN 2 A 1 = g*A+1 := by
    change Nat.sqrt (orbM 2 A 1 ^ 2 / orbA 2 A 1) + 1 = _
    rw [h₁,hm,Nat.div_one,Nat.sqrt_eq']
  refine ⟨h₀,hn,?_⟩
  unfold boundary orbR
  rw [h₁,hm,hn,Nat.add_sub_cancel,Nat.cast_one]

theorem passing_gates (B : ℕ) :
    ∃ g A : ℕ, B < g ∧ A^2+1 = 2*g^2 ∧ A ≤ g^2 ∧
      orbN 2 A 0 = g ∧ orbN 2 A 1 - 1 = g*A ∧ boundary 2 A 1 ∧
      orbG 2 A 0 = g ∧ g < 4*orbG 2 A 0 ^ 4 ∧
      g*A ∣ orbM 2 A 1 ∧ g ∣ orbHist 2 A 0 * orbG 2 A 0 := by
  obtain ⟨g,A,hg,hA,he⟩ := unbounded (B+6)
  obtain ⟨hn,hk,hb⟩ := local_hit (by omega) he
  have hd := orb_hit_divisibility (by decide : 0 < 2) hA (by omega) 0 hb
  have hk' : orbN 2 A 1 - 1 = g*A := by omega
  have hgcd : orbG 2 A 0 = g := by
    unfold orbG
    rw [hn,hk']
    exact Nat.gcd_eq_left (dvd_mul_right ..)
  rw [hn,hk'] at hd
  refine ⟨g,A,by omega,he,by nlinarith,hn,hk',hb,hgcd,?_,hd⟩
  rw [hgcd]
  have : g ≤ g^4 := le_self_pow₀ (by omega) (by decide)
  omega

end SqPellWitness
