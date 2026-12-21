import Orbit

/-! Two adjacent constant gaps would parametrize a quartic by rational functions. -/
namespace SqQuartic
open Polynomial SqHeight SqGap SqOrbit
noncomputable section

variable {A B M U J L : Poly} {k l : ℚ}

theorem scalar {a : ℚ} (h : a ≠ 0) (B : Poly) : IsCoprime (C a) B :=
  ⟨C a⁻¹,0,by rw [zero_mul,add_zero,← map_mul,inv_mul_cancel₀ h,C_1]⟩

theorem noCurve (co : IsCoprime A B) (non : 0 < max A.natDegree B.natDegree)
    (kp : 0 < k) (sep : k < 4*l)
    (eq : C k*U^2 = A^4-C k*A^2*B^2+C (k*l)*B^4) : False := by
  let d := max A.natDegree B.natDegree
  let M := 2*A^2-C k*B^2
  let c := k*(4*l-k)
  have cp : 0 < c := mul_pos kp (sub_pos.mpr sep)
  have lp : 0 < l := by linarith
  have a : A.natDegree ≤ d := le_max_left _ _
  have b : B.natDegree ≤ d := le_max_right _ _
  have complete : C (4*k)*U^2 = M^2+C c*(B^2)^2 := by
    unfold M c
    rw [map_mul C 4,map_ofNat,map_mul,map_sub,map_mul,map_ofNat]
    rw [map_mul] at eq
    linear_combination 4*eq
  have bound : 2*d ≤ U.natDegree := by
    by_contra! h
    have lo : (C (4*k)*U^2).natDegree < 2*(2*d) := by
      rw [natDegree_C_mul (by positivity),natDegree_pow]; omega
    have hd : M.natDegree ≤ 2*d := by
      unfold M
      apply (natDegree_sub_le _ _).trans
      rw [show (2:Poly) = C 2 by rw [map_ofNat],natDegree_C_mul (by norm_num),
        natDegree_C_mul kp.ne',natDegree_pow,natDegree_pow]
      omega
    have hn := coeff_eq_zero_of_natDegree_lt lo
    have br : (B^2).natDegree ≤ 2*d := by rw [natDegree_pow]; omega
    rw [complete,coeff_add,coeff_C_mul,coeff_pow_of_natDegree_le hd,
      coeff_pow_of_natDegree_le br,coeff_pow_of_natDegree_le b] at hn
    have zb : B.coeff d = 0 := by
      by_contra ne
      nlinarith [show 0 < c*(B.coeff d ^ 2)^2 by positivity]
    have zm : M.coeff (2*d) = 0 := by rw [zb] at hn; simpa using hn
    unfold M at zm
    rw [coeff_sub,show (2:Poly) = C 2 by rw [map_ofNat],coeff_C_mul,coeff_C_mul,
      coeff_pow_of_natDegree_le a,coeff_pow_of_natDegree_le b,zb] at zm
    have za : A.coeff d = 0 := by simpa using zm
    rcases le_total A.natDegree B.natDegree with h|h
    · unfold d at zb
      rw [max_eq_right h, coeff_natDegree, leadingCoeff_eq_zero] at zb
      simp [zb,natDegree_zero] at non h
      omega
    · unfold d at za
      rw [max_eq_left h, coeff_natDegree, leadingCoeff_eq_zero] at za
      simp [za,natDegree_zero] at non h
      omega
  have ua : IsCoprime U A := by
    have h : IsCoprime (C k*U^2) A := by
      rw [eq,show A^4-C k*A^2*B^2+C (k*l)*B^4 =
        C (k*l)*B^4+(A^3-C k*A*B^2)*A by ring]
      exact ((scalar (mul_pos kp lp).ne' A).mul_left co.symm.pow_left).add_mul_right_left _
    rw [pow_two] at h
    exact h.of_mul_left_right.of_mul_left_left
  have mb : IsCoprime M B := by
    unfold M
    rw [show (2:Poly) = C 2 by rw [map_ofNat],show C (2:ℚ)*A^2-C k*B^2 =
        C 2*A^2+(-C k*B)*B by ring]
    exact ((scalar (by norm_num : (2:ℚ) ≠ 0) B).mul_left co.pow_left).add_mul_right_left _
  have um : IsCoprime U M := by
    have h : IsCoprime (C (4*k)*U^2) M := by
      rw [complete,add_comm,pow_two M]
      exact ((scalar cp.ne' M).mul_left mb.symm.pow_left.pow_left).add_mul_right_left _
    rw [pow_two] at h
    exact h.of_mul_left_right.of_mul_left_left
  have dv : U ∣ wronskian B A := by
    apply (um.mul_right ua).dvd_of_dvd_mul_left
    apply (scalar (by norm_num : (8:ℚ) ≠ 0) U).symm.dvd_of_dvd_mul_left
    refine ⟨C k*(8*B*derivative U-16*derivative B*U),?_⟩
    have h := congrArg derivative eq
    simp only [derivative_mul,derivative_pow,derivative_C,derivative_add,derivative_sub,
      Nat.reduceSub,Nat.cast_ofNat,map_ofNat,pow_one,zero_mul,zero_add] at h
    unfold wronskian M
    rw [map_ofNat]
    linear_combination -4*B*h + 16*derivative B*eq
  have wn : wronskian B A ≠ 0 := by
    intro z
    obtain ⟨hb,ha⟩ := co.symm.wronskian_eq_zero_iff.mp z
    have da := natDegree_eq_zero.mpr (show ∃ c, C c = A from ⟨_,(eq_C_of_derivative_eq_zero ha).symm⟩)
    have db := natDegree_eq_zero.mpr (show ∃ c, C c = B from ⟨_,(eq_C_of_derivative_eq_zero hb).symm⟩)
    simp [da,db] at non
  have lt := (natDegree_le_of_dvd dv wn).trans_lt (natDegree_wronskian_lt_add wn)
  omega

/-- The second output need not be given in lowest terms. -/
theorem noQuotients (co : IsCoprime A B) (non : 0 < max A.natDegree B.natDegree)
    (kp : 0 < k) (sep : k < 4*l) (nz : L ≠ 0)
    (eq : C k*J^2 * B^4 = (A^4-C k*A^2*B^2+C (k*l)*B^4)*L^2) : False := by
  have d2 : L^2 ∣ (J*B^2)^2 := by
    apply (scalar kp.ne' (L^2)).symm.dvd_of_dvd_mul_left
    rw [mul_pow,← pow_mul,show (2:ℕ)*2 = 4 by decide,← mul_assoc,eq]
    exact dvd_mul_left _ _
  obtain ⟨U,hu⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp d2
  apply noCurve (U := U) co non kp sep
  apply mul_right_cancel₀ (pow_ne_zero 2 nz)
  rw [← eq, mul_assoc,← mul_pow,mul_comm U,← hu]
  ring

/-- Two consecutive gaps on infinitely many parameters force a
drop by at least a factor four. -/
theorem dropGap {x : ℕ → ℚ} {n m : ℕ → ℕ} {r s : ℕ → ℚ}
    (inj : Function.Injective x)
    (out : Represents A B x (fun i => (n i:ℚ)))
    (non : 0 < max A.natDegree B.natDegree)
    (next : ∀ i, J.eval (x i) = (m i:ℚ)*L.eval (x i)) (nz : L ≠ 0)
    (rp : ∀ i, 0 < r i) (sp : ∀ i, 0 < s i) (np : ∀ i, 0 < n i)
    (step : ∀ i, r i - 1/(n i:ℚ)^2 = s i) (kp : 0 < k)
    (inf : Set.Infinite {i | gap (n i) (r i) = k ∧ gap (m i) (s i) = l}) :
    4*l ≤ k := by
  by_contra! sep
  apply noQuotients (J := J) out.1 non kp sep nz
  apply eq_of_infinite_eval_eq
  apply (inf.image inj.injOn).mono
  rintro _ ⟨i,⟨hk,hl⟩,rfl⟩
  have h : k*(m i:ℚ)^2 = (n i:ℚ)^4-k*(n i:ℚ)^2+k*l := by
    have a := rp i
    have b := sp i
    have c : (0:ℚ) < n i := by exact_mod_cast np i
    rw [← hk,← hl]
    unfold gap
    have t := step i
    field_simp at t ⊢
    linear_combination t
  simp only [Set.mem_ofPred_eq,eval_mul,eval_pow,eval_add,eval_sub,eval_C,out.2,next]
  linear_combination (B.eval (x i))^4*(L.eval (x i))^2*h

end
end SqQuartic
#print axioms SqQuartic.scalar
#print axioms SqQuartic.noCurve
#print axioms SqQuartic.noQuotients
#print axioms SqQuartic.dropGap
