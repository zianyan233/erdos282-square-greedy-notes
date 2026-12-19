import Checkpoint

/-!
# Uniform small-product recovery without coprimality with the grid

Write c = gcd(b,n²), v = n²/c, P = b/c, z = gD/c. The pre-step
numerator A satisfies A v = P H + z. The other candidate has data
d, w, Q, t, C. The proof uses only the reduced data and their sizes.
-/
namespace OMA.Checkpoint

theorem composite_unique {b H v w c d P Q A C z t : ℕ}
    (hH : 0 < H) (hv : 0 < v) (hw : 0 < w)
    (hP : P.Coprime v) (hQ : Q.Coprime w)
    (hbc : b = P*c) (hbd : b = Q*d)
    (hvl : v ≤ b) (hwl : w ≤ b)
    (hvc : c < v) (hwd : d < w)
    (hz : 0 < z) (ht : 0 < t) (hzle : z*b ≤ H) (htle : t*b ≤ H)
    (hA : A*v = P*H+z) (hC : C*w = Q*H+t)
    (hac : A ≡ C [MOD H]) : v = w ∧ c = d ∧ A = C := by
  have hcross : z*w = t*v := by
    have h := (hac.mul_right v).mul_right w
    rw [mul_right_comm C, hA, hC, add_mul, add_mul] at h
    have hmod : P*H*w ≡ Q*H*v [MOD H] :=
      (show H ∣ P*H*w from ⟨P*w,by ring⟩).modEq_zero_nat.trans
       (show H ∣ Q*H*v from ⟨Q*v,by ring⟩).zero_modEq_nat
    apply (Nat.ModEq.add_left_cancel hmod h).eq_of_abs_lt
    have hz' := (Nat.mul_le_mul_left z hwl).trans hzle
    have ht' := (Nat.mul_le_mul_left t hvl).trans htle
    have hz0 : 0 < z*w := by positivity
    have ht0 : 0 < t*v := by positivity
    rw [abs_lt]
    constructor <;> omega
  have h := (hac.mul_right' v).mul_right' w
  rw [mul_right_comm C, hA, hC, add_mul, add_mul,hcross] at h
  have h' := Nat.ModEq.add_right_cancel' (t*v) h
  rw [show P*H*w = H*(P*w) by ring, show Q*H*v = H*(Q*v) by ring, mul_assoc H] at h'
  have he := Nat.ModEq.mul_left_cancel' hH.ne' h'
  have hvw : v ∣ w := hP.symm.dvd_of_dvd_mul_left
    ((he.dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_left _ _))
  have hwv : w ∣ v := hQ.symm.dvd_of_dvd_mul_left
    ((he.dvd_iff (dvd_mul_left _ _)).mp (dvd_mul_left _ _))
  have heq := Nat.dvd_antisymm hvw hwv
  subst w
  have hpq := Nat.ModEq.mul_right_cancel' hv.ne' he
  have hcd : c ≡ d [MOD v] := by
    have hpd := hpq.mul_right d
    rw [← hbd,hbc] at hpd
    exact Nat.ModEq.cancel_left_of_coprime hP.symm.gcd_eq_one hpd.symm
  have hcd' : c = d := by
    unfold Nat.ModEq at hcd
    rwa [Nat.mod_eq_of_lt hvc, Nat.mod_eq_of_lt hwd] at hcd
  subst d
  have hc : 0 < c := Nat.pos_of_dvd_of_pos (dvd_mul_left c P) (by rw [← hbc]; omega)
  have hp : P = Q := Nat.eq_of_mul_eq_mul_right hc (hbc.symm.trans hbd)
  have hzt := Nat.eq_of_mul_eq_mul_right hv hcross
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_right hv (by rw [hA,hC,hzt,hp])⟩

/-- The final integer equation in the surviving profile. -/
theorem quadratic_norm {J K D E U W : ℤ}
    (hJ : J*D = E^2) (hK : K*D = U^2+W^2) :
    (J*W)^2-J*K*E^2 = -J^2*U^2 := by
  rw [← hJ]
  linear_combination -J^2 * hK

end OMA.Checkpoint

#print axioms OMA.Checkpoint.composite_unique
#print axioms OMA.Checkpoint.quadratic_norm
