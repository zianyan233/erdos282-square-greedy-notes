import Projective

/-! Pull back the bounded pole form, keeping its weight and its derivative. -/
namespace SqPull
open Polynomial SqHeight SqOrbit SqProjective
noncomputable section

variable {x : ℕ → ℚ} {P Q A B G H F T : Poly} {d D : ℕ}

structure PullbackData (P : Poly) (d : ℕ) (G H F T : Poly) : Prop where
  degree : F.natDegree ≤ d * deg G H
  finite : ∀ (K : Type) [Field K] [Algebra ℚ K] (t y : K),
    aeval t G = y * aeval t H →
    aeval t F = aeval t H ^ d * aeval y P ∧
    aeval t T = aeval t H ^ d * aeval y (derivative P)
  infinity : ∀ (K : Type) [Field K] [Algebra ℚ K] (t : K), aeval t H = 0 →
    aeval t F = aeval t G ^ d * algebraMap ℚ K (P.coeff d)
  diff : H^2 * derivative F - d * H * derivative H * F = wronskian H G * T

/-- Horner recursion produces the homogenized polynomial and its
homogenized derivative without introducing a rational function field. -/
theorem liftExists (G H : Poly) (p : P.natDegree ≤ d) :
    ∃ F T, PullbackData P d G H F T := by
  induction d generalizing P with
  | zero =>
    have pc := eq_C_of_natDegree_eq_zero (show P.natDegree = 0 by omega)
    refine ⟨P,0,by simpa using p,?_,?_,?_⟩
    · intro K _ _ t y _
      rw [pc]
      simp
    · intro K _ _ t _
      conv_lhs => rw [pc,aeval_C]
      simp
    · rw [pc]; simp
  | succ d ih =>
    obtain ⟨F,T,l⟩ := ih (P := P.divX) (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
    refine ⟨G*F+C (P.coeff 0)*H^(d+1), H*F+G*T, ?_,?_,?_,?_⟩
    · apply (natDegree_add_le _ _).trans
      refine max_le (natDegree_mul_le.trans ?_) ((natDegree_C_mul_le _ _).trans ?_)
      · rw [Nat.succ_mul,add_comm (d*_)]
        exact Nat.add_le_add (le_max_left _ _) l.degree
      · rw [natDegree_pow]
        exact Nat.mul_le_mul_left _ (le_max_right _ _)
    · intro K _ _ t y hy
      obtain ⟨e,h⟩ := l.finite K t y hy
      have jp : aeval y P = y * aeval y P.divX + algebraMap ℚ K (P.coeff 0) := by
        conv_lhs => rw [← X_mul_divX_add P]
        rw [map_add,map_mul,aeval_X,aeval_C]
      have jd : aeval y (derivative P) =
          aeval y P.divX + y*aeval y (derivative P.divX) := by
        conv_lhs => rw [← X_mul_divX_add P]
        rw [derivative_add,derivative_mul,derivative_C,derivative_X,add_zero,one_mul,map_add,map_mul,aeval_X]
      simp only [map_add,map_mul,map_pow,aeval_C,e,h,hy,jp,jd,pow_succ]
      constructor <;> ring
    · intro K _ _ t ht
      have b := l.infinity K t ht
      rw [coeff_divX] at b
      rw [map_add,map_mul,map_mul,map_pow,b,ht,zero_pow (by omega : d+1 ≠ 0),pow_succ]
      ring
    · rw [derivative_add,derivative_mul,derivative_mul,derivative_C,derivative_pow_succ]
      simp only [map_add,map_one,C_eq_natCast,Nat.cast_add,Nat.cast_one,pow_succ]
      have h := l.diff
      unfold wronskian at h ⊢
      linear_combination G*h

/-- Pullback preserves boundedness on an orbit, with the new weight
equal to the old one times the projective degree. -/
theorem pullSmall (trans : Represents G H x (fun i => x (i+1)))
    (sm : BoundedForm x P d) (l : PullbackData P d G H F T) :
    BoundedForm x F (d * deg G H) := by
  have link (i : ℕ) : F.eval (x i) = H.eval (x i)^d * P.eval (x (i+1)) := by
    simpa only [coe_aeval_eq_eval] using (l.finite ℚ (x i) (x (i+1)) (by
      simpa only [coe_aeval_eq_eval] using trans.2 i)).1
  obtain ⟨b,bp,bd⟩ := sm.bound
  obtain ⟨c,cp,sc⟩ := scale trans
  refine ⟨l.degree,?_,c^d*b,by positivity,fun i => ?_⟩
  · intro i
    rw [link]
    exact mul_ne_zero (pow_ne_zero d (regular trans i)) (sm.regular _)
  have j : value F (d*deg G H) (x i) =
      value H (deg G H) (x i)^d * P.eval (x (i+1)) := by
    unfold value
    rw [link,Nat.mul_comm d,pow_mul,mul_pow,mul_assoc]
  rw [j,abs_mul,abs_pow]
  calc
    _ ≤ (c*((x (i+1)).den:ℚ))^d * |P.eval (x (i+1))| :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (sc i) d) (abs_nonneg _)
    _ = c^d * |value P d (x (i+1))| := by
      unfold value; rw [abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℚ) ≤ (x (i+1)).den),
        mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (bd _) (by positivity)

theorem invariant (inj : Function.Injective x)
    (trans : Represents G H x (fun i => x (i+1)))
    (sm : BoundedForm x P d) (l : PullbackData P d G H F T) :
    ∃ c : ℚ, c ≠ 0 ∧ F = C c*P^(deg G H) := by
  have h := pullSmall trans sm l
  rw [Nat.mul_comm] at h
  exact proportional inj h (sm.power _)

/-- Separability of P prevents the pulled-back derivative from vanishing
at any root of the invariant form. -/
theorem primeDerivative (ir : Irreducible P) (co : IsCoprime G H)
    (l : PullbackData P P.natDegree G H F T) (dv : P ∣ F) : IsCoprime P T := by
  apply (ir.isCoprime_or_dvd T).resolve_right
  intro bad
  let _ : Fact (Irreducible P) := ⟨ir⟩
  let K := AdjoinRoot P
  let z : K := AdjoinRoot.root P
  have f : aeval z F = 0 := (AdjoinRoot.aeval_eq (f := P) F).trans (AdjoinRoot.mk_eq_zero.mpr dv)
  have t : aeval z T = 0 := (AdjoinRoot.aeval_eq (f := P) T).trans (AdjoinRoot.mk_eq_zero.mpr bad)
  have hn : aeval z H ≠ 0 := by
    intro hz
    have gn : aeval z G ≠ 0 := by
      obtain ⟨M,N,u⟩ := co
      intro gz
      have h := congrArg (aeval z) u
      simp [gz,hz] at h
    have h := l.infinity K z hz
    rw [f,coeff_natDegree] at h
    have lc : algebraMap ℚ K P.leadingCoeff ≠ 0 := by
      rw [← map_zero (algebraMap ℚ K)]
      exact (algebraMap ℚ K).injective.ne (leadingCoeff_ne_zero.mpr ir.ne_zero)
    exact mul_ne_zero (pow_ne_zero _ gn) lc h.symm
  let y := aeval z G / aeval z H
  obtain ⟨e,j⟩ := l.finite K z y (div_mul_cancel₀ _ hn).symm
  have py := (mul_eq_zero.mp (e.symm.trans f)).resolve_left (pow_ne_zero _ hn)
  have dy := (mul_eq_zero.mp (j.symm.trans t)).resolve_left (pow_ne_zero _ hn)
  obtain ⟨M,N,u⟩ := (separable_def P).mp (PerfectField.separable_iff_squarefree.mpr ir.squarefree)
  have h := congrArg (aeval y) u
  simp [py,dy] at h

theorem wronskianBound (co : IsCoprime G H) (h : 2 ≤ deg G H) :
    wronskian H G ≠ 0 ∧ (wronskian H G).natDegree ≤ 2 * (deg G H - 1) := by
  have wn : wronskian H G ≠ 0 := by
    intro z
    obtain ⟨a,b⟩ := co.symm.wronskian_eq_zero_iff.mp z
    have g := natDegree_eq_zero.mpr (show ∃ c, C c = G from ⟨_,(eq_C_of_derivative_eq_zero b).symm⟩)
    have k := natDegree_eq_zero.mpr (show ∃ c, C c = H from ⟨_,(eq_C_of_derivative_eq_zero a).symm⟩)
    simp [deg,g,k] at h
  refine ⟨wn,?_⟩
  have low := natDegree_wronskian_lt_add wn
  unfold deg at h ⊢
  by_cases e : G.natDegree = H.natDegree
  · have gn := ne_zero_of_natDegree_gt (by omega : 0 < G.natDegree)
    have hn := ne_zero_of_natDegree_gt (by omega : 0 < H.natDegree)
    let a := G.leadingCoeff/H.leadingCoeff
    have an := div_ne_zero (leadingCoeff_ne_zero.mpr gn) (leadingCoeff_ne_zero.mpr hn)
    have eq : wronskian H (G-C a*H) = wronskian H G := by
      rw [wronskian,wronskian,derivative_sub,derivative_mul,derivative_C]
      ring
    have gn' : G-C a*H ≠ 0 := fun z => wn (by rw [← eq,z,wronskian_zero_right])
    have d : G.degree = (C a*H).degree := by
      rw [degree_eq_natDegree gn,degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr an) hn),
        natDegree_C_mul an,e]
    have c : G.leadingCoeff = (C a*H).leadingCoeff := by
      rw [leadingCoeff_mul,leadingCoeff_C]
      exact (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hn)).symm
    have lt := natDegree_lt_natDegree gn' (degree_sub_lt_left d gn c)
    have k := natDegree_wronskian_lt_add (show wronskian H (G-C a*H) ≠ 0 by rw [eq]; exact wn)
    rw [eq] at k
    omega
  omega

/-- Each geometric pole consumes its full ramification allowance. -/
theorem ramification (inj : Function.Injective x)
    (trans : Represents G H x (fun i => x (i+1))) (dg : 2 ≤ deg G H)
    (ir : Irreducible P) (sm : BoundedForm x P P.natDegree) :
    P^(deg G H-1) ∣ wronskian H G ∧ P.natDegree ≤ 2 := by
  obtain ⟨F,T,l⟩ := liftExists G H sm.degree
  obtain ⟨c,_,eq⟩ := invariant inj trans sm l
  have fd : P ∣ F := by rw [eq]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have co := primeDerivative ir trans.1 l fd
  have w : P^(deg G H-1) ∣ wronskian H G := by
    apply co.pow_left.dvd_of_dvd_mul_right
    rw [← l.diff,eq,derivative_mul,derivative_C,zero_mul,zero_add]
    have z : P^(deg G H-1) ∣ P^(deg G H) := pow_dvd_pow _ (by omega)
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (pow_sub_one_dvd_derivative_of_pow_dvd (dvd_refl _)) _) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right z _) _)
  obtain ⟨nz,hi⟩ := wronskianBound trans.1 dg
  have le := (natDegree_le_of_dvd w nz).trans hi
  rw [natDegree_pow,mul_comm 2] at le
  exact ⟨w,Nat.le_of_mul_le_mul_left le (by omega)⟩

end
end SqPull
#print axioms SqPull.liftExists
#print axioms SqPull.pullSmall
#print axioms SqPull.invariant
#print axioms SqPull.primeDerivative
#print axioms SqPull.wronskianBound
#print axioms SqPull.ramification
