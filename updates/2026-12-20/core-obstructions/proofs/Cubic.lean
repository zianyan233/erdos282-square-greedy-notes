import Mathlib
import Block

/-!
# Odd pole orders in two-output cubic telescopes

If V is the cancellation factor, every *new* odd factor in the pullback
costs at least three degrees in V per degree of that factor.
-/

namespace SqCubic
open Polynomial SqBlock
noncomputable section

variable {A B J K L M N P Q R S U V G : Poly}

theorem cancelDvd (z : A ≠ 0) (d : A*B ∣ A*J) : B ∣ J := by
  obtain ⟨W,h⟩ := d
  exact ⟨W,mul_left_cancel₀ z (h.trans (mul_assoc ..))⟩

theorem compNZ (g : G.natDegree = 3) (p : P ≠ 0) : P.comp G ≠ 0 := by
  rw [Ne,comp_eq_zero_iff]
  rintro (h | ⟨_,h⟩)
  · exact p h
  · have : G.natDegree = 0 := natDegree_eq_zero.mpr ⟨_, h.symm⟩
    omega

/-- Keep the entire cancellation polynomial, with no maximality condition. -/
theorem cancel (e : Telescope [N,U] R P G 1) (p : P ≠ 0) (co : IsCoprime R P)
    (n : N ≠ 0) (u : U ≠ 0) (g : G.natDegree = 3) :
    ∃ V : Poly, V ≠ 0 ∧ V.natDegree + 2*P.natDegree =
      2*(N.natDegree+U.natDegree) ∧
      V * P.comp G = P * (N*U)^2 ∧
      V * R.comp G = R * (N*U)^2 - P * (N^2+U^2) := by
  have b := compNZ g p
  have c : IsCoprime (P.comp G) (R.comp G) := co.symm.map (compRingHom G)
  let T := R*(N*U)^2-P*(N^2+U^2)
  have eq : T * P.comp G = R.comp G * (P * (N*U)^2) := by
    simp only [Telescope,Clears,one_pow,C_1,one_mul] at e
    unfold T; linear_combination e
  obtain ⟨V,hv⟩ := c.dvd_of_dvd_mul_left (show P.comp G ∣ R.comp G * (P*(N*U)^2)
    from eq ▸ dvd_mul_left _ _)
  have w := pow_ne_zero 2 (mul_ne_zero n u)
  have vn := (mul_ne_zero_iff.mp (hv ▸ mul_ne_zero p w : P.comp G * V ≠ 0)).2
  have d := congrArg natDegree hv
  rw [natDegree_mul p w, natDegree_pow, natDegree_mul n u, natDegree_mul b vn,
    natDegree_comp,g] at d
  refine ⟨V,vn,by omega,(mul_comm ..).trans hv.symm,?_⟩
  change V * R.comp G = T
  apply mul_right_cancel₀ b
  rw [eq,hv]; ring

/-- With a squarefree factor Q, a square dividing QY² can be
cancelled already against Y². -/
theorem divideSquare (sq : Squarefree Q) (nz : A ≠ 0)
    (d : A^2 ∣ Q * B^2) : A ∣ B := by
  obtain ⟨X,Y,Z,h,hx,hy⟩ := UniqueFactorizationMonoid.exists_reduced_factors _ nz B
  have z := (mul_ne_zero_iff.mp (hx.symm ▸ nz : Z*X ≠ 0)).1
  rw [← hx,← hy,mul_pow,mul_pow,mul_left_comm Q] at d
  have t := cancelDvd (pow_ne_zero 2 z) d
  have unit := sq X (by
    rw [← pow_two]
    exact (h.isCoprime.pow).dvd_of_dvd_mul_right t)
  rw [← hx,← hy]
  exact mul_dvd_mul (dvd_refl _) unit.dvd

/-- A squarefree divisor of V prime to the odd part Q of P
must divide V at least twice. -/
theorem doubleCost (sf : Squarefree A) (aq : IsCoprime A Q)
    (co : IsCoprime R (Q*S^2))
    (ep : V * (Q*S^2).comp G = Q*S^2*(N*U)^2)
    (er : V * R.comp G = R*(N*U)^2-Q*S^2*(N^2+U^2))
    (av : A ∣ V) : A^2 ∣ V := by
  have d : A ∣ Q*S^2*(N*U)^2 := ep ▸ dvd_mul_of_dvd_left av _
  rw [mul_assoc,← mul_pow] at d
  have y : A ∣ S*(N*U) :=
    (sf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp (aq.dvd_of_dvd_mul_left d)
  have t : A ∣ R*(N*U)^2-Q*S^2*(N^2+U^2) := er ▸ dvd_mul_of_dvd_left av _
  have u : A ∣ N*U := by
    apply (sf.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp
    obtain ⟨D,E,h⟩ := co
    have t' := dvd_mul_of_dvd_left t (D*(N*U))
    have y' := dvd_mul_of_dvd_left y (Q*S*(E*(N*U)^2+D*(N^2+U^2)))
    convert dvd_add t' y' using 1
    linear_combination -(N*U)^3*h
  have sn : A ∣ S*N ∧ A ∣ S*U := by
    have v : A ∣ Q*S^2*(N^2+U^2) :=
      (dvd_sub_right (dvd_mul_of_dvd_right (dvd_pow u (by decide : 2 ≠ 0)) R)).mp t
    rw [mul_assoc] at v
    have h := aq.dvd_of_dvd_mul_left v
    constructor
    · apply (sf.dvd_pow_iff_dvd (by decide : 4 ≠ 0)).mp
      convert dvd_sub (dvd_mul_of_dvd_left h (S^2*N^2))
        (dvd_mul_of_dvd_left u (S^4*N*U)) using 1
      ring
    · apply (sf.dvd_pow_iff_dvd (by decide : 4 ≠ 0)).mp
      convert dvd_sub (dvd_mul_of_dvd_left h (S^2*U^2))
        (dvd_mul_of_dvd_left u (S^4*N*U)) using 1
      ring
  have du : A^2 ∣ (N*U)^2 := pow_dvd_pow_of_dvd u 2
  have dr : A^2 ∣ V * R.comp G := by
    rw [er]
    refine dvd_sub (dvd_mul_of_dvd_right du _) ?_
    rw [show Q*S^2*(N^2+U^2) = Q*((S*N)^2+(S*U)^2) by ring]
    exact dvd_mul_of_dvd_right (dvd_add (pow_dvd_pow_of_dvd sn.1 2)
      (pow_dvd_pow_of_dvd sn.2 2)) _
  have dp : A^2 ∣ V * (Q*S^2).comp G := by rw [ep]; exact dvd_mul_of_dvd_right du _
  obtain ⟨D,E,h⟩ := (show IsCoprime (R.comp G) ((Q*S^2).comp G) from
    co.map (compRingHom G))
  convert dvd_add (dvd_mul_of_dvd_left dr D) (dvd_mul_of_dvd_left dp E) using 1
  linear_combination -V*h

/-- Cancel common odd factors, then use parity a second time. -/
theorem tripleCost (sf : Squarefree J) (q : Squarefree Q)
    (co : IsCoprime R (Q*S^2))
    (ep : V * (Q*S^2).comp G = Q*S^2*(N*U)^2)
    (er : V * R.comp G = R*(N*U)^2-Q*S^2*(N^2+U^2))
    (vn : V ≠ 0) (par : J * V = Q * M^2) :
    3 * J.natDegree ≤ 3 * Q.natDegree + V.natDegree ∧
    (V.natDegree ≤ 2 → Q.natDegree ≤ J.natDegree → ∃ a : ℚ, J = C a * Q) := by
  obtain ⟨A,B,Z,h,hj,hq⟩ := UniqueFactorizationMonoid.exists_reduced_factors _ sf.ne_zero Q
  have jn := mul_ne_zero_iff.mp (hj.symm ▸ sf.ne_zero : Z*A ≠ 0)
  have bn := (mul_ne_zero_iff.mp (hq.symm ▸ q.ne_zero : Z*B ≠ 0)).2
  have az : IsCoprime A Z := by
    apply IsRelPrime.isCoprime
    intro W wa wz
    apply sf
    rw [← hj]
    exact mul_dvd_mul wz wa
  have sa : Squarefree A := sf.squarefree_of_dvd (by rw [← hj]; exact dvd_mul_left _ _)
  have aq : IsCoprime A Q := by rw [← hq]; exact az.mul_right h.isCoprime
  rw [← hj,← hq,mul_assoc,mul_assoc] at par
  have eq := mul_left_cancel₀ jn.1 par
  have am : A ∣ M :=
    (sa.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp (h.isCoprime.dvd_of_dvd_mul_left
      (show A ∣ B*M^2 from eq ▸ dvd_mul_right _ _))
  obtain ⟨L,al⟩ := am
  have v : V = A*(B*L^2) := by
    apply mul_left_cancel₀ jn.2
    rw [eq,al]; ring
  have aa := doubleCost sa aq co ep er (show A ∣ V by rw [v]; exact dvd_mul_right _ _)
  rw [v,pow_two A] at aa
  have al' := (sa.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (h.isCoprime.dvd_of_dvd_mul_left (cancelDvd jn.2 aa))
  have cost : A^3 ∣ V := by
    obtain ⟨Y,hy⟩ := al'
    exact ⟨B*Y^2,by rw [v,hy]; ring⟩
  have d := natDegree_le_of_dvd cost vn
  rw [natDegree_pow] at d
  have dj := congrArg natDegree hj
  have dq := congrArg natDegree hq
  rw [natDegree_mul jn.1 jn.2] at dj
  rw [natDegree_mul jn.1 bn] at dq
  refine ⟨by omega,fun small le => ?_⟩
  have da := eq_C_of_natDegree_eq_zero (show A.natDegree = 0 by omega)
  have db := eq_C_of_natDegree_eq_zero (show B.natDegree = 0 by omega)
  have nz : B.coeff 0 ≠ 0 := fun h => bn (by rw [db,h,C_0])
  refine ⟨A.coeff 0 / B.coeff 0,?_⟩
  have rel : C (A.coeff 0 / B.coeff 0) * B = A := by
    calc
      _ = C (A.coeff 0 / B.coeff 0) * C (B.coeff 0) :=
        congrArg (fun W : Poly => C (A.coeff 0 / B.coeff 0) * W) db
      _ = A := by rw [← map_mul,div_mul_cancel₀ _ nz,← da]
  rw [← hj,← hq,mul_left_comm (C _),rel]

/-- Pullback degree bound and the exceptional case with two degrees of
cancellation and a quadratic odd part. -/
theorem pullback (sq : Squarefree Q) (p : Q*S^2 ≠ 0) (co : IsCoprime R (Q*S^2))
    (v : V ≠ 0) (g : G.natDegree = 3)
    (ep : V * (Q*S^2).comp G = Q*S^2*(N*U)^2)
    (er : V * R.comp G = R*(N*U)^2-Q*S^2*(N^2+U^2)) :
    6*Q.natDegree ≤ V.natDegree + 12 ∧
    (V.natDegree = 2 → Q.natDegree = 2 → ∃ a : ℚ, ∃ L : Poly,
      Q.comp G = C a*Q*L^2 ∧ L.natDegree = Q.natDegree ∧ L ∣ derivative G) := by
  have sn : S ≠ 0 := by intro h; simp [h] at p
  obtain ⟨J,L,sj,eJ⟩ := splitOdd (compNZ g sq.ne_zero)
  have ln : L ≠ 0 := by
    intro h
    exact compNZ g sq.ne_zero (by rw [eJ,h]; ring)
  have sep := (separable_def Q).mp (PerfectField.separable_iff_squarefree.mpr sq)
  have c : IsCoprime (Q.comp G) ((derivative Q).comp G) := sep.map (compRingHom G)
  have dv : L ∣ Q.comp G := by rw [eJ,pow_two,← mul_assoc]; exact dvd_mul_left _ _
  have ld : L ∣ derivative G := by
    apply (c.of_isCoprime_of_dvd_left dv).dvd_of_dvd_mul_right
    rw [← derivative_comp,eJ,pow_two,← mul_assoc,derivative_mul,derivative_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have dl : L.natDegree ≤ 2 := by
    exact (natDegree_le_of_dvd ld (derivative_ne_zero.mpr (by omega))).trans
      ((natDegree_derivative_le G).trans (by omega))
  have h : J*V*(L*S.comp G)^2 = Q*(S*(N*U))^2 := by
    rw [mul_comp,pow_comp,eJ] at ep
    linear_combination ep
  have nz := mul_ne_zero ln (compNZ g sn)
  obtain ⟨W,hw⟩ := divideSquare sq nz (show (L*S.comp G)^2 ∣ Q*(S*(N*U))^2 by
    rw [← h]; exact dvd_mul_left _ _)
  have par : J*V = Q*W^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 nz)
    rw [h,hw]; ring
  obtain ⟨bd,exactness⟩ := tripleCost sj sq co ep er v par
  have dj := congrArg natDegree eJ
  rw [natDegree_comp,g,natDegree_mul sj.ne_zero (pow_ne_zero _ ln),natDegree_pow] at dj
  refine ⟨by omega,fun small dq => ?_⟩
  obtain ⟨a,ha⟩ := exactness small.le (by omega)
  exact ⟨a,L,by rw [eJ,ha],by omega,ld⟩

/-- The new odd-pole bound, including every submaximal degree. -/
theorem oddBudget (e : Telescope [N,U] R P G 1) (p : P ≠ 0) (co : IsCoprime R P)
    (n : N ≠ 0) (u : U ≠ 0) (g : G.natDegree = 3)
    (sq : Squarefree Q) (fac : P = Q*S^2) :
    3*Q.natDegree + P.natDegree ≤ N.natDegree + U.natDegree + 6 := by
  subst P
  obtain ⟨V,v,d,ep,er⟩ := cancel e p co n u g
  have h := (pullback sq p co v g ep er).1
  omega

/-- Degree data at the lower face f = 2a, without a leading-coefficient
normalization of either root. H is the reciprocal of the normalized tail. -/
theorem lowerFace (e : Telescope [N,U] R P G 1) (p : P ≠ 0) (co : IsCoprime R P)
    (n : 0 < N.natDegree) (first : 3*N.natDegree ≤ 2*U.natDegree)
    (last : 3*U.natDegree ≤ 2*G.natDegree*N.natDegree)
    (f : P.natDegree = 2*N.natDegree) :
    G.natDegree = 3 ∧ U.natDegree < 2*N.natDegree ∧
    ∃ H K V : Poly, H ≠ 0 ∧ K ≠ 0 ∧ V ≠ 0 ∧ H.natDegree = 2*N.natDegree ∧
      K.natDegree + 2*U.natDegree = 4*N.natDegree ∧
      V.natDegree + 2*N.natDegree = 2*U.natDegree ∧
      K = N^2-H ∧ V = K*U^2-H*N^2 ∧ V*H.comp G = H*(N*U)^2 ∧
      Telescope [N,U] 1 H G 1 ∧ ∃ r : ℚ, r ≠ 0 ∧ H = C r * P := by
  obtain ⟨g,ub,_,_,_,strict⟩ := two e p co n first last
  have b : U.natDegree < 2*N.natDegree := by omega
  refine ⟨g,b,?_⟩
  have o : Ordered [N,U] (G.natDegree * N.natDegree) := by simp [Ordered,g]; omega
  obtain ⟨S,es,_,sn,ds⟩ := normalize e o p co one_ne_zero (by omega)
  obtain ⟨r,sr⟩ := natDegree_eq_zero.mp (show S.natDegree = 0 by omega)
  have rn : r ≠ 0 := fun hz => sn (by rw [← sr,hz,C_0])
  let H := C r⁻¹ * P
  have hr : P = C r*H := by
    unfold H; rw [← mul_assoc,← map_mul,mul_inv_cancel₀ rn,C_1,one_mul]
  have hd : H.natDegree = 2*N.natDegree := by
    unfold H; rw [natDegree_C_mul (inv_ne_zero rn),f]
  have hn := ne_zero_of_natDegree_gt (by omega : 0 < H.natDegree)
  have eh : Telescope [N,U] 1 H G 1 := by
    simp only [Telescope,Clears,one_pow,C_1,one_mul,← sr,hr,mul_comp,C_comp,one_comp] at es ⊢
    apply mul_left_cancel₀ (pow_ne_zero 2 (C_ne_zero.mpr rn))
    linear_combination es
  have nn := ne_zero_of_natDegree_gt n
  have un := ne_zero_of_natDegree_gt (by omega : 0 < U.natDegree)
  obtain ⟨V,v,d,ep,er⟩ := cancel eh hn ⟨1,0,by ring⟩ nn un g
  rw [one_comp,mul_one,one_mul] at er
  let K := N^2-H
  have eq : V = K*U^2-H*N^2 := by unfold K; rw [er]; ring
  have low : V.natDegree < (H*N^2).natDegree := by
    rw [natDegree_mul hn (pow_ne_zero _ nn),natDegree_pow]; omega
  have deg := natDegree_add_eq_right_of_natDegree_lt low
  rw [eq_sub_iff_add_eq.mp eq,natDegree_mul hn (pow_ne_zero _ nn),natDegree_pow] at deg
  have kn : K ≠ 0 := by intro he; rw [he,zero_mul,natDegree_zero] at deg; omega
  rw [natDegree_mul kn (pow_ne_zero _ un),natDegree_pow] at deg
  exact ⟨H,K,V,hn,kn,v,hd,by omega,by omega,rfl,eq,ep,eh,r⁻¹,inv_ne_zero rn,rfl⟩

variable {H : Poly}

/-- A small gap between a square and a scalar times a square is zero. -/
theorem noScalarSquare (n : 0 < N.natDegree) (kn : K ≠ 0)
    (k : K.natDegree < N.natDegree) (gap : K = N^2-H)
    (fac : H = Q*S^2) (q : Q.natDegree = 0) : False := by
  have l : K.natDegree < (N^2).natDegree := by rw [natDegree_pow]; omega
  have h : H = N^2-K := by linear_combination gap
  have hd := congrArg natDegree h
  rw [natDegree_sub_eq_left_of_natDegree_lt l,natDegree_pow] at hd
  have hn := ne_zero_of_natDegree_gt (by omega : 0 < H.natDegree)
  have sn : S ≠ 0 := by intro he; simp [he, hn] at fac
  have id := congrArg leadingCoeff (fac.symm.trans h)
  rw [leadingCoeff_mul,leadingCoeff_pow, leadingCoeff_sub_of_degree_lt (degree_lt_degree l),
    leadingCoeff_pow] at id
  let a := N.leadingCoeff/S.leadingCoeff
  have c : C (a^2) = Q := by
    have eq : a^2 = Q.leadingCoeff := by
      unfold a
      rw [div_pow,div_eq_iff (pow_ne_zero _ (leadingCoeff_ne_zero.mpr sn)),← id]
    rw [eq,leadingCoeff,q]
    exact (eq_C_of_natDegree_eq_zero q).symm
  have same : (C a * S)^2 - N^2 = -K := by
    rw [mul_pow,← map_pow,c,← fac,h]; ring
  have z := squareGap (A := C a*S) (B := N) (by rw [same,natDegree_neg]; exact k)
  rw [same, neg_eq_zero] at z
  exact kn z

theorem leading
    (k : K.natDegree < N.natDegree)
    (low : V.natDegree < (H*N^2).natDegree)
    (gap : K = N^2-H) (eq : V = K*U^2-H*N^2) :
    H.leadingCoeff = N.leadingCoeff^2 ∧ K.leadingCoeff*U.leadingCoeff^2 = N.leadingCoeff^4 := by
  have l : K.natDegree < (N^2).natDegree := by rw [natDegree_pow]; omega
  have h : H = N^2-K := by linear_combination gap
  have hl := congrArg leadingCoeff h
  rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree l),leadingCoeff_pow] at hl
  have id := congrArg leadingCoeff (eq_sub_iff_add_eq.mp eq)
  rw [leadingCoeff_add_of_degree_lt (degree_lt_degree low),
    leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_pow,hl] at id
  exact ⟨hl,by linear_combination -id⟩

/-- A cube cannot be four times a sixth power over the rationals. -/
theorem cube {x y : ℚ} (yn : y ≠ 0) (eq : x^3 = 4*y^6) : False := by
  have h := congrArg (padicValRat 2) eq
  have t : padicValRat 2 2 = 1 := by simpa using padicValRat.self (by decide : 1 < 2)
  rw [padicValRat.pow, padicValRat.mul (by norm_num : (4:ℚ) ≠ 0) (pow_ne_zero _ yn),
    show (4:ℚ) = 2^2 by norm_num,padicValRat.pow,padicValRat.pow,t] at h
  norm_num at h
  omega

/-- Every lower-face gap strictly below degree a is nonsquare.
There is no parameter normalization in this exclusion. -/
theorem noSquareGap (g : G.natDegree = 3) (n : 0 < N.natDegree)
    (_u : U ≠ 0) (hn : H ≠ 0) (_kn : K ≠ 0) (_vn : V ≠ 0)
    (h : H.natDegree = 2*N.natDegree)
    (k : K.natDegree + 2*U.natDegree = 4*N.natDegree)
    (v : V.natDegree + 2*N.natDegree = 2*U.natDegree)
    (sm : K.natDegree < N.natDegree) (ub : U.natDegree < 2*N.natDegree)
    (gap : K = N^2-H) (eq : V = K*U^2-H*N^2) (pull : V*H.comp G = H*(N*U)^2)
    (sq : K = A^2) : False := by
  have nn := ne_zero_of_natDegree_gt n
  have low : V.natDegree < (H*N^2).natDegree := by
    rw [natDegree_mul hn (pow_ne_zero _ nn),natDegree_pow]; omega
  have dl (B : Poly) : (2*B).natDegree = B.natDegree := by
    simpa only [map_ofNat] using natDegree_C_mul (p := B) (by norm_num : (2:ℚ) ≠ 0)
  have hd : (2*N^2-K).natDegree = 2*N.natDegree := by
    rw [natDegree_sub_eq_left_of_natDegree_lt,dl,natDegree_pow]
    rw [dl,natDegree_pow]; omega
  have close : (2*A*U)^2-(2*N^2-K)^2 = 4*V-K^2 := by
    rw [eq,show H = N^2-K by linear_combination gap]
    rw [sq]; ring
  have d4 (B : Poly) : (4*B).natDegree = B.natDegree := by
    simpa only [map_ofNat] using natDegree_C_mul (p := B) (by norm_num : (4:ℚ) ≠ 0)
  have e := squareGap (A := 2*A*U) (B := 2*N^2-K) (by
    rw [close,hd]
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [d4,natDegree_pow]; omega)
  rw [close, sub_eq_zero] at e
  have d := congrArg natDegree e
  rw [d4,natDegree_pow] at d
  have l := congrArg leadingCoeff e
  rw [leadingCoeff_mul,leadingCoeff_pow,show (4:Poly).leadingCoeff = 4 by
    simpa only [map_ofNat] using leadingCoeff_C (4:ℚ)] at l
  obtain ⟨_,ll⟩ := leading sm low gap eq
  have z := congrArg leadingCoeff pull
  rw [leadingCoeff_mul,leadingCoeff_comp (by omega),leadingCoeff_mul,leadingCoeff_pow,
    leadingCoeff_mul,h,show 2*N.natDegree = K.natDegree*3 by omega, pow_mul] at z
  have zz : V.leadingCoeff*(G.leadingCoeff^K.natDegree)^3 =
      (N.leadingCoeff * U.leadingCoeff)^2 := by
    apply mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hn)
    linear_combination z
  apply cube (x := K.leadingCoeff * G.leadingCoeff ^ K.natDegree)
    (leadingCoeff_ne_zero.mpr nn)
  rw [mul_pow]
  linear_combination -K.leadingCoeff*(G.leadingCoeff^K.natDegree)^3*l +
    4*K.leadingCoeff*zz + 4*N.leadingCoeff^2*ll

end
end SqCubic
#print axioms SqCubic.cancelDvd
#print axioms SqCubic.compNZ
#print axioms SqCubic.cancel
#print axioms SqCubic.divideSquare
#print axioms SqCubic.doubleCost
#print axioms SqCubic.tripleCost
#print axioms SqCubic.pullback
#print axioms SqCubic.oddBudget
#print axioms SqCubic.lowerFace
#print axioms SqCubic.noScalarSquare
#print axioms SqCubic.leading
#print axioms SqCubic.cube
#print axioms SqCubic.noSquareGap
