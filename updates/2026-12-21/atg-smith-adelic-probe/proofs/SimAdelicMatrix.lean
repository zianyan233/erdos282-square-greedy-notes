import Mathlib

/-!
# Simultaneous losses for integral matrices

The matrix case of *Simultaneous adelic comparison*, introduction and §2.2.
The proofs below use ordinary determinants, Gram spectra and real inequalities.
The prime budget is the actual determinantal divisor, before any height estimate.
-/

open Finset Matrix Real
open scoped Matrix
noncomputable section

namespace Adelic

variable {r : ℕ} {m n : Type*} [Fintype m] [Fintype n]

/-- Cost of the `p` part. This vanishes also at nonprimes. -/
def cost (a p : ℕ) : ℝ := a.factorization p * log p

theorem log_nat_nonneg (p : ℕ) : 0 ≤ log (p : ℝ) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · exact Real.log_nonneg (by exact_mod_cast hp)

theorem cost_nonneg (a p : ℕ) : 0 ≤ cost a p :=
  mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg p)

theorem partial_cost_le (a : ℕ) (P : Finset ℕ) :
    ∑ p ∈ P, cost a p ≤ log a := by
  let S := a.factorization.support
  calc
    _ ≤ ∑ p ∈ S ∪ P, cost a p :=
        sum_le_sum_of_subset_of_nonneg subset_union_right (fun p _ _ => cost_nonneg a p)
    _ = ∑ p ∈ S, cost a p := by
        symm
        apply sum_subset subset_union_left
        intro p _ hp
        simp [cost, Finsupp.notMem_support_iff.mp hp]
    _ = _ := (Real.log_nat_eq_sum_factorization a).symm

/-- Unweighted AM-GM raised to the size of the index set. -/
theorem prod_le_mean_pow (hr : 0 < r) (x : Fin r → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∏ i, x i ≤ ((∑ i, x i) / r) ^ r := by
  have h := Real.geom_mean_le_arith_mean univ (fun _ => 1) x
    (by simp) (by simp [hr]) (fun i _ => hx i)
  simp only [rpow_one, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg fun i _ => hx i) _) h r
  rwa [Real.rpow_inv_natCast_pow (prod_nonneg fun i _ => hx i) hr.ne'] at hp

/-- Scaled log-sum-exp dominates the mean. The entries can have either sign. -/
theorem mean_le_log_mean_exp (hr : 0 < r) (x : Fin r → ℝ) :
    ∑ i, x i ≤ r * log ((∑ i, exp (x i)) / r) := by
  have h := prod_le_mean_pow hr (fun i => exp (x i)) (fun i => (exp_pos _).le)
  rw [← Real.exp_sum] at h
  have hh := Real.log_le_log (Real.exp_pos _) h
  rwa [Real.log_exp, Real.log_pow] at hh

/-- The local loss at positive scale, written with exponentials to cover every natural index. -/
def loss (d : Fin r → ℕ) (t : ℝ) (p : ℕ) : ℝ :=
  log ((r : ℝ) / ∑ j, exp (-(t * cost (d j) p)))

theorem loss_eq (d : Fin r → ℕ) (t : ℝ) {p : ℕ} (hp : p.Prime) :
    loss d t p = log ((r : ℝ) / ∑ j, (p : ℝ) ^ (-t * ((d j).factorization p : ℝ))) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold loss
  congr 2
  apply sum_congr rfl
  intro j _
  rw [Real.rpow_def_of_pos hp']
  unfold cost
  congr 1
  ring

theorem local_loss_le (hr : 0 < r) (d : Fin r → ℕ) (t : ℝ) (p : ℕ) :
    r * loss d t p ≤ t * ∑ j, cost (d j) p := by
  have h := mean_le_log_mean_exp hr (fun i => -(t * cost (d i) p))
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← inv_div, Real.log_inv] at h
  unfold loss
  linarith

theorem local_loss_nonneg (hr : 0 < r) (d : Fin r → ℕ) {t : ℝ} (ht : 0 ≤ t) (p : ℕ) :
    0 ≤ loss d t p := by
  let : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  apply Real.log_nonneg
  refine (one_le_div (sum_pos (fun _ _ => exp_pos _) univ_nonempty)).mpr ?_
  calc
    _ ≤ ∑ _j : Fin r, (1 : ℝ) := sum_le_sum fun j _ =>
      exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (cost_nonneg _ _)))
    _ = _ := by simp

/-- Each factor is paid exactly once in the linear budget. -/
theorem total_cost_le (d : Fin r → ℕ) (hd : ∀ i, d i ≠ 0) (P : Finset ℕ) :
    ∑ p ∈ P, ∑ j, cost (d j) p ≤ log (∏ j, d j : ℕ) := by
  rw [sum_comm, Nat.cast_prod, Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (hd i))]
  exact sum_le_sum fun i _ => partial_cost_le _ _

theorem total_loss_le (hr : 0 < r) (d : Fin r → ℕ) (hd : ∀ i, d i ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) (P : Finset ℕ) :
    r * ∑ p ∈ P, loss d t p ≤ t * log (∏ j, d j : ℕ) := by
  rw [Finset.mul_sum]
  refine (sum_le_sum (fun p _ => local_loss_le hr d t p)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (total_cost_le d hd P) ht

/-- Sum of the squares of the entries. -/
def energy (T : Matrix m n ℤ) : ℝ := ∑ i, ∑ j, (T i j : ℝ) ^ 2

def frobenius (T : Matrix m n ℤ) : ℝ := Real.sqrt (energy T)

/-- The Gram matrix gives the rank discount in the height. -/
theorem gram_bound (hr : 0 < r) (B : Matrix (Fin r) (Fin r) ℤ) :
    (B.det.natAbs : ℝ) ^ 2 ≤ (energy B / r) ^ r := by
  let A : Matrix (Fin r) (Fin r) ℝ := B.map Int.cast
  have h := Matrix.posSemidef_self_mul_conjTranspose A
  have hdet : (A * Aᴴ).det = (B.det.natAbs : ℝ) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, star_trivial]
    change (B.map Int.cast).det * (B.map Int.cast).det = _
    rw [← Int.cast_det, ← sq]
    have he : (B.det.natAbs : ℝ) = |(B.det : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [he, sq_abs]
  have htr : (A * Aᴴ).trace = energy B := by
    simp [energy, Matrix.trace, Matrix.mul_apply, A, sq]
  rw [← hdet, ← htr, h.isHermitian.det_eq_prod_eigenvalues,
    h.isHermitian.trace_eq_sum_eigenvalues]
  simpa using prod_le_mean_pow hr _ h.eigenvalues_nonneg

theorem sum_injection_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ↪ κ) (f : κ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, f (e i) ≤ ∑ j, f j := by
  classical
  rw [← Finset.sum_image e.injective.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hf i

theorem energy_submatrix_le (T : Matrix m n ℤ) (u : Fin r ↪ m) (v : Fin r ↪ n) :
    energy (T.submatrix u v) ≤ energy T := by
  unfold energy
  refine le_trans ?_ (sum_injection_le u (fun i => ∑ j, (T i j : ℝ) ^ 2)
    fun i => sum_nonneg fun _ _ => sq_nonneg _)
  exact sum_le_sum fun i _ => sum_injection_le v (fun j => (T (u i) j : ℝ) ^ 2)
    (fun _ => sq_nonneg _)

/-- Any common divisor of order-r minors works, and even one nonzero minor suffices. -/
theorem minor_height (hr : 0 < r) (T : Matrix m n ℤ) (u : Fin r ↪ m) (v : Fin r ↪ n)
    (hne : (T.submatrix u v).det ≠ 0) {D : ℕ} (hD : D ∣ (T.submatrix u v).det.natAbs) :
    log (D : ℝ) ≤ r * (log (frobenius T) - log (r : ℝ) / 2) := by
  have hpos := Int.natAbs_pos.mpr hne
  have hd : 0 < D := Nat.pos_of_dvd_of_pos hD hpos
  have hd' : (0 : ℝ) < D := by exact_mod_cast hd
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have he : 0 ≤ energy (T.submatrix u v) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h : (D : ℝ) ^ 2 ≤ (energy T / r) ^ r := by
    apply le_trans _ ((gram_bound hr (T.submatrix u v)).trans
      (pow_le_pow_left₀ (div_nonneg he hr'.le)
        (div_le_div_of_nonneg_right (energy_submatrix_le T u v) hr'.le) r))
    exact pow_le_pow_left₀ hd'.le (by exact_mod_cast Nat.le_of_dvd hpos hD) _
  have he' : energy T ≠ 0 := by
    intro hz
    rw [hz, zero_div, zero_pow hr.ne'] at h
    exact (pow_pos hd' 2).not_ge h
  have hl := Real.log_le_log (pow_pos hd' 2) h
  rw [Real.log_pow, Real.log_pow, Real.log_div he' hr'.ne'] at hl
  rw [frobenius, Real.log_sqrt (he.trans (energy_submatrix_le T u v))]
  push_cast at hl
  linarith

/-- A rectangular product of nonzero determinant witnesses an actual column minor.
This is the expansion before collecting permutations in Cauchy-Binet. -/
theorem columns_of_det_mul (B : Matrix (Fin r) n ℤ) (C : Matrix n (Fin r) ℤ)
    (h : (B * C).det ≠ 0) :
    ∃ v : Fin r ↪ n, (B.submatrix id v).det ≠ 0 := by
  classical
  have hsum : (B * C).det = ∑ f : Fin r → n,
      (B.submatrix id f).det * ∏ i, C (f i) i := by
    simp only [det_apply', mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ,
      sum_mul, submatrix_apply, id_eq, prod_mul_distrib, mul_assoc]
    rw [Finset.sum_comm]
  rw [hsum] at h
  obtain ⟨f, _, hf⟩ := exists_ne_zero_of_sum_ne_zero h
  have hb := left_ne_zero_of_mul hf
  have hi : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact hb (det_zero_of_column_eq hne (by simp [hij]))
  exact ⟨⟨f, hi⟩, hb⟩

/-- An integral restriction onto a nonsingular square forces a nonzero minor. -/
theorem minor_of_restriction (T : Matrix m n ℤ)
    (U : Matrix (Fin r) m ℤ) (V : Matrix n (Fin r) ℤ) (h : (U * T * V).det ≠ 0) :
    ∃ (u : Fin r ↪ m) (v : Fin r ↪ n), (T.submatrix u v).det ≠ 0 := by
  obtain ⟨v, hv⟩ := columns_of_det_mul _ _ h
  rw [Matrix.submatrix_mul _ _ id id _ Function.bijective_id, submatrix_id_id,
    ← Matrix.det_transpose, Matrix.transpose_mul] at hv
  obtain ⟨u, hu⟩ := columns_of_det_mul _ _ hv
  refine ⟨u, v, ?_⟩
  rw [← Matrix.det_transpose]
  exact hu

/-- A diagonal presentation of the nonzero Smith part. Integral restrictions
in *both* directions are what is needed. No ordering of the factors is needed. -/
structure Presentation (T : Matrix m n ℤ) (d : Fin r → ℕ) : Prop where
  nz : ∀ i, d i ≠ 0
  expand : ∃ (L : Matrix m (Fin r) ℤ) (R : Matrix (Fin r) n ℤ),
    T = L * diagonal (fun i => (d i : ℤ)) * R
  extract : ∃ (U : Matrix (Fin r) m ℤ) (V : Matrix n (Fin r) ℤ),
    U * T * V = diagonal (fun i => (d i : ℤ))

variable {T : Matrix m n ℤ} {d : Fin r → ℕ}

/-- All maximal minors are divisible by the product, including the rectangular case. -/
theorem Presentation.dvd_minor (s : Presentation T d) (u : Fin r ↪ m) (v : Fin r ↪ n) :
    (∏ i, d i) ∣ (T.submatrix u v).det.natAbs := by
  obtain ⟨L, R, he⟩ := s.expand
  rw [he, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id,
    det_mul, det_mul, det_diagonal, ← Nat.cast_prod, Int.natAbs_mul, Int.natAbs_mul,
    Int.natAbs_natCast]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem Presentation.minor (s : Presentation T d) :
    ∃ (u : Fin r ↪ m) (v : Fin r ↪ n), (T.submatrix u v).det ≠ 0 := by
  obtain ⟨U, V, he⟩ := s.extract
  apply minor_of_restriction T U V
  rw [he, det_diagonal]
  exact prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (s.nz i)

theorem Presentation.height (s : Presentation T d) (hr : 0 < r) :
    log (∏ j, d j : ℕ) ≤ r * (log (frobenius T) - log (r : ℝ) / 2) := by
  obtain ⟨u, v, h⟩ := s.minor
  exact minor_height hr T u v h (s.dvd_minor u v)

/-- Finite scales, any finite set of primes, and the sharp Gram discount. -/
theorem Presentation.compare (s : Presentation T d) (hr : 0 < r)
    {t : ℝ} (ht : 0 ≤ t) (P : Finset ℕ) :
    ∑ p ∈ P, loss d t p ≤ t * (log (frobenius T) - log (r : ℝ) / 2) := by
  have h := (total_loss_le hr d s.nz ht P).trans (mul_le_mul_of_nonneg_left (s.height hr) ht)
  rw [mul_left_comm t] at h
  exact le_of_mul_le_mul_left h (by exact_mod_cast hr : (0 : ℝ) < r)

theorem loss_off_support (hr : 0 < r) (d : Fin r → ℕ) (t : ℝ) (p : ℕ)
    (hp : p ∉ univ.biUnion (fun j => (d j).factorization.support)) : loss d t p = 0 := by
  have h (j : Fin r) : (d j).factorization p = 0 :=
    Finsupp.notMem_support_iff.mp fun hj => hp (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩)
  simp [loss, cost, h, hr.ne']

/-- The opening inequality of the preprint. Indexing by naturals adds zero terms. -/
theorem Presentation.all_primes (s : Presentation T d) (hr : 0 < r)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑' p : ℕ, loss d t p ≤ t * log (frobenius T) := by
  rw [tsum_eq_sum (loss_off_support hr d t)]
  exact (s.compare hr ht _).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (div_nonneg (log_nat_nonneg r) (by norm_num))) ht)

/-- Produce the two restrictions from a PID basis of the column lattice.
Ordering by divisibility is unnecessary for the comparison. -/
theorem presentation_exists (T : Matrix m n ℤ) : ∃ r, ∃ d : Fin r → ℕ, Presentation T d := by
  classical
  let N := T.mulVecLin.range
  obtain ⟨r, b⟩ := N.smithNormalForm (Pi.basisFun ℤ m)
  let d : Fin r → ℕ := fun i => (b.a i).natAbs
  have hcol (j : n) : T.col j ∈ N := by
    exact ⟨Pi.single j 1, T.mulVec_single_one j⟩
  let colN (j : n) : N := ⟨T.col j, hcol j⟩
  refine ⟨r, d, ?_, ?_, ?_⟩
  · intro i
    apply Int.natAbs_ne_zero.mpr
    intro h
    apply b.bN.ne_zero i
    apply Subtype.ext
    rw [b.snf, h, zero_smul]
    rfl
  · let L : Matrix m (Fin r) ℤ := .of fun k i => (b.a i).sign * b.bM (b.f i) k
    let R : Matrix (Fin r) n ℤ := .of fun i j => b.bN.repr (colN j) i
    refine ⟨L, R, ?_⟩
    ext k j
    have h := congrArg (fun x : m → ℤ => x k)
      (congrArg N.subtype (b.bN.sum_repr (colN j)))
    simp only [map_sum, map_smul, Submodule.subtype_apply, b.snf,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    change T.col j k = _
    refine h.symm.trans ?_
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal]
    simp only [L, R, Matrix.of_apply, d]
    conv_lhs => rw [← Int.sign_mul_natAbs (b.a i)]
    ring
  · have hmem (j : Fin r) : (b.bN j : m → ℤ) ∈ T.mulVecLin.range := (b.bN j).property
    choose v hv using hmem
    let V : Matrix n (Fin r) ℤ := .of fun k j => v j k
    let c (i : Fin r) := b.bM.coord (b.f i)
    let U : Matrix (Fin r) m ℤ := .of fun i k => (b.a i).sign * c i (Pi.basisFun ℤ m k)
    refine ⟨U, V, ?_⟩
    rw [Matrix.mul_assoc]
    ext i j
    have e (k : m) : (T * V) k j = b.a j * b.bM (b.f j) k := by
      change T.mulVecLin (v j) k = _
      rw [hv, b.snf]
      rfl
    have f (x : m → ℤ) : ∑ k, c i (Pi.basisFun ℤ m k) * x k = c i x := by
      have h := congrArg (c i) ((Pi.basisFun ℤ m).sum_repr x)
      simp only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul] at h
      simpa only [mul_comm] using h
    rw [Matrix.mul_apply]
    simp only [U, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
    rw [f, show (fun k => (T * V) k j) = b.a j • b.bM (b.f j) from funext e, map_smul]
    by_cases hij : i = j
    · subst j
      simp [c, d, Module.Basis.coord_apply]
    · simp [c, Module.Basis.coord_apply, hij]

/-- A restriction over any field gives a lower bound on the reduced rank. -/
theorem Presentation.map_rank (s : Presentation T d) (K : Type*) [Field K] [DecidableEq K] :
    (T.map (Int.castRingHom K)).rank =
      (univ.filter fun i => (d i : K) ≠ 0).card := by
  let φ := Int.castRingHom K
  let D := diagonal (fun i => (d i : ℤ))
  have he : (D.map φ) = diagonal (fun i => (d i : K)) := by
    ext i j
    by_cases h : i = j <;> simp [D, φ, h]
  have h : (T.map φ).rank = (D.map φ).rank := by
    apply le_antisymm
    · obtain ⟨L, R, h⟩ := s.expand
      rw [h, Matrix.map_mul, Matrix.map_mul]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    · obtain ⟨U, V, h⟩ := s.extract
      change U * T * V = D at h
      rw [← h, Matrix.map_mul, Matrix.map_mul]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  rw [h, he, Matrix.rank_diagonal, Fintype.card_subtype]

theorem Presentation.rational_rank (s : Presentation T d) :
    (T.map (Int.castRingHom ℚ)).rank = r := by
  rw [s.map_rank]
  simp [s.nz]

/-- Rank defect at a prime is bounded by the full Smith depth. -/
theorem Presentation.defect (s : Presentation T d) {p : ℕ} (hp : p.Prime) :
    r - (T.map (Int.castRingHom (ZMod p))).rank ≤ ∑ j, (d j).factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [s.map_rank, Nat.sub_le_iff_le_add]
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  calc
    r = ∑ _ : Fin r, 1 := by simp
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      by_cases h : p ∣ d i
      · have hv := (hp.dvd_iff_one_le_factorization (s.nz i)).mp h
        omega
      · simp [ZMod.natCast_eq_zero_iff, h]

/-- The first-order comparison, directly for the rank of the matrix modulo p. -/
theorem rank_loss (T : Matrix m n ℤ)
    (hr : 0 < (T.map (Int.castRingHom ℚ)).rank) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) :
    let k := (T.map (Int.castRingHom ℚ)).rank
    ∑ p ∈ P, ((k - (T.map (Int.castRingHom (ZMod p))).rank : ℕ) : ℝ) * log p ≤
      k * (log (frobenius T) - log (k : ℝ) / 2) := by
  obtain ⟨r, d, s⟩ := presentation_exists T
  dsimp only
  rw [s.rational_rank] at hr ⊢
  refine le_trans ?_ ((total_cost_le d s.nz P).trans (s.height hr))
  refine sum_le_sum fun p h => ?_
  simp only [cost, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (log_nat_nonneg p)
  exact_mod_cast s.defect (hp p h)

/-- One integral presentation works at every prime and every scale. -/
theorem simultaneous (T : Matrix m n ℤ) (hr : 0 < (T.map (Int.castRingHom ℚ)).rank) :
    ∃ d : Fin (T.map (Int.castRingHom ℚ)).rank → ℕ, Presentation T d ∧
      ∀ t : ℝ, 0 < t → ∑' p : ℕ, loss d t p ≤ t * log (frobenius T) := by
  obtain ⟨r, d, h⟩ := presentation_exists T
  rw [h.rational_rank] at hr ⊢
  exact ⟨d, h, fun _ ht => h.all_primes hr ht.le⟩

end Adelic
