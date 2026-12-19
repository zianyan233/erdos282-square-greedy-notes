import Mathlib

/-!
The Laurent polynomial obstruction in R3_SEPARATION.md, after z = √t
and h = 4√2 H. The reduction to this algebra is a separate paper argument.
-/

namespace OMA.Scaled
open Polynomial
variable {k : Type*} [Field k] [CharZero k]

def bracket (h z : k) := (z^2+2)*(4+3*z^2+h*z^3)^2 - 32*(1+z^2)^2

noncomputable def quintic (h : k) : k[X] :=
  C (h^2) * X^5 + C (6*h) * X^4 + C (2*h^2+9) * X^3 +
    C (20*h) * X^2 + C 10 * X^1 + C (16*h)

omit [CharZero k] in
theorem factor (h z : k) :
    bracket h z = z^3 * (quintic h).eval z := by
  simp only [bracket, quintic, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

omit [CharZero k] in
theorem forbidden_point {z h : k} (hb : bracket h z = 0) (hz : 1 + z^2 = 0) :
    h*z = 1 := by
  have hp : z^2 = -1 := by linear_combination hz
  have hc : z^3 = -z := by rw [pow_succ, hp, neg_one_mul]
  unfold bracket at hb
  rw [hz, hp, hc] at hb
  have hzero : (h*z-1)^2 = 0 := by linear_combination hb
  simpa [sub_eq_zero] using hzero

variable [IsAlgClosed k]

theorem quintic_root {h : k} (hh : h ≠ 0) :
    ∃ z : k, z ≠ 0 ∧ 1 + z^2 ≠ 0 ∧ bracket h z = 0 := by
  let p := quintic h
  have h5 : p.coeff 5 = h^2 := by
    simp only [p, quintic, coeff_add, coeff_C_mul_X_pow, coeff_C]
    norm_num
  have h4 : p.coeff 4 = 6*h := by
    simp only [p, quintic, coeff_add, coeff_C_mul_X_pow, coeff_C]
    norm_num
  have nd : p.natDegree = 5 := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (h5.symm ▸ pow_ne_zero 2 hh)
    unfold p quintic
    compute_degree
  have hp : p ≠ 0 := fun H => by simp [H] at nd
  have splitp := IsAlgClosed.splits p
  have hs := splitp.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [nextCoeff_of_natDegree_pos (by omega : 0 < p.natDegree), nd, show 5-1=4 by rfl,
    h4, leadingCoeff, nd, h5] at hs
  by_contra! hbad
  have hrep : p.roots = Multiset.replicate 5 h⁻¹ := by
    apply Multiset.eq_replicate.mpr
    refine ⟨splitp.natDegree_eq_card_roots.symm.trans nd, ?_⟩
    intro z hz
    have he : p.eval z = 0 := (mem_roots hp).mp hz
    have hn : z ≠ 0 := by
      rintro rfl
      simp [p, quintic, hh] at he
    have hb : bracket h z = 0 := by rw [factor, show (quintic h).eval z = 0 from he, mul_zero]
    have ht : 1 + z^2 = 0 := by
      by_contra hne
      exact hbad z hn hne hb
    have hm := forbidden_point hb ht
    field_simp
    simpa [mul_comm] using hm
  rw [hrep, Multiset.sum_replicate, nsmul_eq_mul] at hs
  field_simp at hs
  norm_num at hs

theorem scaled_obstruction (h : k) :
    ∃ z : k, z ≠ 0 ∧ 1 + z^2 ≠ 0 ∧ 4+3*z^2+h*z^3 ≠ 0 ∧ bracket h z = 0 := by
  obtain ⟨z,hz,ht,hb⟩ : ∃ z : k, z ≠ 0 ∧ 1 + z^2 ≠ 0 ∧ bracket h z = 0 := by
    by_cases hh : h = 0
    · subst h
      obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-10/9 : k) (n:=2) (by decide)
      refine ⟨z, ?_, ?_, ?_⟩
      · rintro rfl
        norm_num at hz
      · rw [hz]
        norm_num
      · unfold bracket
        rw [hz]
        norm_num
    · exact quintic_root hh
  refine ⟨z,hz,ht,?_,hb⟩
  intro hn
  unfold bracket at hb
  rw [hn] at hb
  simp [ht] at hb

end OMA.Scaled

#print axioms OMA.Scaled.factor
#print axioms OMA.Scaled.forbidden_point
#print axioms OMA.Scaled.quintic_root
#print axioms OMA.Scaled.scaled_obstruction
