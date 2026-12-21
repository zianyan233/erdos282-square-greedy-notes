import Reduction

/-! A common projective accumulation point for all phases of the block. -/
namespace SqAccumulation
open Polynomial Filter Topology SqHeight SqProjective SqPull SqCharts SqOrbit SqHeights
noncomputable section

/-- A missing finite coordinate denotes the point at infinity. -/
def Cluster (x : ℕ → ℚ) : Option ℝ → Prop
  | some a => ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun i => (x (s i):ℝ)) atTop (𝓝 a)
  | none => ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun i => |(x (s i):ℝ)|) atTop atTop

def Pole (A B : Poly) : Option ℝ → Prop
  | some a => aeval a B = 0
  | none => B.natDegree < deg A B

variable {x r f : ℕ → ℚ} {n : ℕ → ℕ} {h : ℕ} {A B R P G H : Poly}

theorem existsCluster (x : ℕ → ℚ) : ∃ p, Cluster x p := by
  by_cases b : ∃ c : ℝ, ∃ᶠ i in atTop, (x i:ℝ) ∈ Set.Icc (-c) c
  · obtain ⟨c,hc⟩ := b
    obtain ⟨a,_,s,sm,lim⟩ := isCompact_Icc.tendsto_subseq' hc
    exact ⟨some a,s,sm,lim⟩
  refine ⟨none,id,strictMono_id,tendsto_atTop.2 (fun c => ?_)⟩
  have t : ∀ᶠ i in atTop, (x i:ℝ) ∉ Set.Icc (-c) c := not_frequently.mp (fun j => b ⟨c,j⟩)
  filter_upwards [t] with i hn
  exact (lt_of_not_ge (fun z => hn (abs_le.mp z))).le

theorem vanish {t y : ℕ → ℝ} {a : ℝ} (lim : Tendsto t atTop (𝓝 a))
    (big : Tendsto y atTop atTop)
    (eq : ∀ᶠ i in atTop, aeval (t i) A = y i * aeval (t i) B) :
    aeval a B = 0 := by
  have ev (M : Poly) : Tendsto (fun i => aeval (t i) M) atTop (𝓝 (aeval a M)) := by
    simpa only [Function.comp_def,eval_map_algebraMap] using
      (((M.map (algebraMap ℚ ℝ)).continuous.tendsto a).comp lim)
  have h := (tendsto_inv_atTop_zero.comp big).mul (ev A)
  rw [zero_mul] at h
  apply tendsto_nhds_unique (ev B)
  apply h.congr'
  filter_upwards [eq,big.eventually (eventually_gt_atTop 0)] with i e p
  change (y i)⁻¹ * aeval (t i) A = aeval (t i) B
  rw [e,inv_mul_cancel_left₀ p.ne']

theorem pole {m : ℕ → ℕ} (inc : StrictMono m) (rep : Represents A B x (fun i => (m i:ℚ)))
    {p} (cl : Cluster x p) : Pole A B p := by
  have link (i : ℕ) : aeval (x i:ℝ) A = (m i:ℝ)*aeval (x i:ℝ) B := by
    let j := algebraMap ℚ ℝ
    have ev (M : Poly) : aeval (x i:ℝ) M = j (M.eval (x i)) := eval₂_at_apply j _
    rw [ev,ev,rep.2,map_mul,map_natCast]
  have large (s : ℕ → ℕ) (sm : StrictMono s) :
      Tendsto (fun i => (m (s i):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (inc.comp sm).tendsto_atTop
  cases p with
  | some a =>
    obtain ⟨s,sm,lim⟩ := cl
    exact vanish lim (large s sm) (Eventually.of_forall fun i => link (s i))
  | none =>
    obtain ⟨s,sm,lim⟩ := cl
    obtain ⟨C',_,u⟩ := liftExists 1 X (P := A) (le_max_left A.natDegree B.natDegree)
    obtain ⟨D,_,v⟩ := liftExists 1 X (P := B) (le_max_right A.natDegree B.natDegree)
    let t (i : ℕ) := (x (s i):ℝ)⁻¹
    have small : Tendsto t atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [t,Real.norm_eq_abs,abs_inv]
      exact tendsto_inv_atTop_zero.comp lim
    have z : aeval (0:ℝ) D = 0 := by
      apply vanish (A := C') small (large s sm)
      filter_upwards [lim.eventually (eventually_gt_atTop 0)] with i hi
      have h : aeval (t i) (1:Poly) = (x (s i):ℝ) * aeval (t i) (X : Poly) := by
        unfold t
        rw [map_one,aeval_X,mul_inv_cancel₀ (abs_pos.mp hi)]
      rw [(u.finite ℝ _ _ h).1,(v.finite ℝ _ _ h).1,link,mul_left_comm]
    have a := v.infinity ℝ 0 (by rw [aeval_X])
    rw [z,map_one,one_pow,one_mul] at a
    have nz : B ≠ 0 := fun h => regular rep 0 (by simp [h])
    apply lt_of_le_of_ne (le_max_right A.natDegree B.natDegree)
    intro e
    rw [← e,coeff_natDegree,← map_zero (algebraMap ℚ ℝ)] at a
    exact leadingCoeff_ne_zero.mpr nz ((algebraMap ℚ ℝ).injective a.symm)

/-- Every cluster point is a pole of every phase, in every reduced presentation. -/
theorem common (g : Greedy n r) (hp : 0 < h) {p} (cl : Cluster x p)
    (j : ℕ) (out : Represents A B x (fun i => (n (h*i+j):ℚ))) : Pole A B p := by
  apply pole (m := fun i => n (h*i+j)) _ out cl
  exact g.inc.comp (fun _ _ hlt => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hlt hp) _)

/-- A rational cluster point, including infinity, forces a polynomial block. -/
theorem rational (g : Greedy n r) (hp : 0 < h)
    (trans : Represents G H x (fun i => x (i+1))) (out : SqMulti.Emits x n h)
    (tail : Represents R P x f)
    (tel : ∀ i, f i - f (i+1) = ∑ j ∈ Finset.range h, 1/(n (h*i+j):ℚ)^2)
    (cl : Cluster x none ∨ ∃ a : ℚ, Cluster x (some (a:ℝ))) :
    SqReduction.PolynomialBlock x f n h (deg G H) (deg R P) := by
  obtain ⟨A,B,o⟩ := out 0 hp
  have inj := injective o (SqMulti.phase g hp 0)
  have sm := smallOutput (A := A) (B := B) (x := x) (fun i => (n (h*i+0):ℤ))
    ⟨o.1,fun i => by push_cast; exact o.2 i⟩
  apply SqReduction.polynomial g hp trans out tail tel
  rcases cl with inf|⟨a,fin⟩
  · exact (polynomialAtInfinity inj trans sm (common g hp inf 0 o)).2
  have e : aeval (a:ℝ) B = 0 := common g hp fin 0 o
  have z : B.eval a = 0 := by
    apply (algebraMap ℚ ℝ).injective
    rw [map_zero,← eval₂_at_apply (algebraMap ℚ ℝ) a]
    exact e
  exact (polynomialAtFinite inj trans sm z).2

end
end SqAccumulation
#print axioms SqAccumulation.existsCluster
#print axioms SqAccumulation.vanish
#print axioms SqAccumulation.pole
#print axioms SqAccumulation.common
#print axioms SqAccumulation.rational
