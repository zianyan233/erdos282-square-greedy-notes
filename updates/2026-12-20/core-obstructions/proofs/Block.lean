import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Degree constraints for reciprocal-square blocks

All identities are in the polynomial ring. The intermediate numerators and
denominators need no reduction. The terminal fraction is reduced.
-/

open Polynomial
namespace SqBlock
noncomputable section

abbrev Poly := ℚ[X]

/-- Subtract the indicated list of reciprocal squares from R/P to get A/B. -/
def Clears : List Poly → Poly → Poly → Poly → Poly → Prop
  | [], R, P, A, B => R * B = A * P
  | N :: L, R, P, A, B => Clears L (R * N ^ 2 - P) (P * N ^ 2) A B

/-- Sum of degrees, counting every output. -/
def mass (L : List Poly) : ℕ := (L.map natDegree).sum

/-- Degrees increase strictly, including across the transition to the next block. -/
def Ordered (L : List Poly) (k : ℕ) : Prop :=
  L.Pairwise (fun N U => N.natDegree < U.natDegree) ∧
  ∀ N ∈ L, 0 < N.natDegree ∧ N.natDegree < k

variable {R P A B N U G : Poly} {L : List Poly} {k : ℕ}

theorem gap (e : Clears (N :: L) R P A B) (o : Ordered (N :: L) k)
    (p : P ≠ 0) (b : B ≠ 0) :
    R * B - A * P ≠ 0 ∧
    (R * B - A * P).natDegree + 2 * N.natDegree = P.natDegree + B.natDegree := by
  induction L generalizing N R P with
  | nil =>
    have n := ne_zero_of_natDegree_gt (o.2 N (by simp)).1
    have h : (R * B - A * P) * N ^ 2 = P * B := by
      change (R * N ^ 2 - P) * B = A * (P * N ^ 2) at e
      linear_combination e
    have w : R * B - A * P ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at h
      exact mul_ne_zero p b h.symm
    refine ⟨w, ?_⟩
    have h' := congrArg natDegree h
    rwa [natDegree_mul w (pow_ne_zero _ n), natDegree_mul p b, natDegree_pow] at h'
  | cons U L ih =>
    have n := ne_zero_of_natDegree_gt (o.2 N (by simp)).1
    have g := (List.pairwise_cons.mp o.1).1 U (by simp)
    have ot : Ordered (U :: L) k :=
      ⟨(List.pairwise_cons.mp o.1).2, fun x hx => o.2 x (List.mem_cons_of_mem _ hx)⟩
    obtain ⟨_, h⟩ := ih (R := R * N ^ 2 - P) e ot (mul_ne_zero p (pow_ne_zero 2 n))
    rw [natDegree_mul p (pow_ne_zero _ n), natDegree_pow] at h
    let T := (R * N ^ 2 - P) * B - A * (P * N ^ 2)
    have ht : T.natDegree < (P * B).natDegree := by
      rw [natDegree_mul p b]
      unfold T
      omega
    have hw : (R * B - A * P) * N ^ 2 = P * B + T := by unfold T; ring
    have d := congrArg natDegree hw
    rw [natDegree_add_eq_left_of_natDegree_lt ht] at d
    have w : R * B - A * P ≠ 0 := by
      intro hz
      rw [hz, zero_mul, natDegree_zero] at d
      omega
    rw [natDegree_mul w (pow_ne_zero _ n), natDegree_pow, natDegree_mul p b] at d
    exact ⟨w, d⟩

/-- A terminal fraction vanishing faster than all outputs gives an exact
order at each nonempty suffix, and both ends of the degree budget. -/
theorem budget (e : Clears L R P A B) (o : Ordered L k)
    (p : P ≠ 0) (a : A ≠ 0) (b : B ≠ 0) (cop : IsCoprime A B)
    (v : A.natDegree + 2 * k ≤ B.natDegree) :
    B.natDegree ≤ P.natDegree + 2 * mass L ∧
    2 * k ≤ P.natDegree + 2 * mass L ∧
    P.natDegree + 2 * mass L ≤ 2 ^ L.length * P.natDegree := by
  induction L generalizing R P with
  | nil =>
    change R * B = A * P at e
    have bd := cop.symm.dvd_of_dvd_mul_left (show B ∣ A * P by
      rw [← e]; exact dvd_mul_left _ _)
    have hd := natDegree_le_of_dvd bd p
    simp [mass, hd]
    omega
  | cons N L ih =>
    obtain ⟨hpos, hk⟩ := o.2 N (by simp)
    have n := ne_zero_of_natDegree_gt hpos
    have ot : Ordered L k :=
      ⟨(List.pairwise_cons.mp o.1).2, fun x hx => o.2 x (List.mem_cons_of_mem _ hx)⟩
    have q := ih (R := R * N ^ 2 - P) e ot (mul_ne_zero p (pow_ne_zero _ n))
    rw [natDegree_mul p (pow_ne_zero _ n), natDegree_pow] at q
    have d := (gap e o p b).2
    have l : (A * P).natDegree < (R * B - A * P).natDegree := by
      rw [natDegree_mul a p]; omega
    have z := natDegree_add_eq_left_of_natDegree_lt l
    rw [sub_add_cancel] at z
    have rb : 0 < (R * B).natDegree := by omega
    have hR : R ≠ 0 := by
      intro he
      rw [he, zero_mul, natDegree_zero] at rb
      omega
    rw [natDegree_mul hR b] at z
    have le : P.natDegree + 2 * N.natDegree ≤ 2 * P.natDegree := by omega
    have m : mass (N :: L) = N.natDegree + mass L := rfl
    rw [m, List.length_cons, pow_succ, mul_assoc]
    have := Nat.mul_le_mul_left (2 ^ L.length) le
    omega

/-- Subtracting the same constant from both tails preserves the cleared equation. -/
theorem shift (e : Clears L R P A B) (K : Poly) :
    Clears L (R - K * P) P (A - K * B) B := by
  induction L generalizing R P with
  | nil =>
    change R * B = A * P at e
    change (R - K * P) * B = (A - K * B) * P
    linear_combination e
  | cons N L ih =>
    rw [Clears, show (R - K * P) * N ^ 2 - P = R * N ^ 2 - P - K * (P * N ^ 2) by ring]
    exact ih e

/-- A telescope in reduced form. There is no normalization at infinity here. -/
def Telescope (L : List Poly) (R P G : Poly) (c : ℚ) : Prop :=
  Clears L R P (C (c ^ 2) * R.comp G) (P.comp G)

variable {c : ℚ}

theorem normalize (e : Telescope (N :: L) R P G c)
    (o : Ordered (N :: L) (G.natDegree * N.natDegree))
    (p : P ≠ 0) (cop : IsCoprime R P) (hc : c ≠ 0) (dg : 2 ≤ G.natDegree) :
    ∃ S : Poly, Telescope (N :: L) S P G c ∧ IsCoprime S P ∧ S ≠ 0 ∧
      S.natDegree + 2 * N.natDegree = P.natDegree := by
  have n := (o.2 N (by simp)).1
  have cg : G.natDegree ≠ 0 := by omega
  have compNZ {Q : Poly} (h : Q ≠ 0) : Q.comp G ≠ 0 := by
    rw [Ne, comp_eq_zero_iff]
    rintro (hz | ⟨_, hz⟩)
    · exact h hz
    · exact cg (natDegree_eq_zero.mpr ⟨_, hz.symm⟩)
  have b := compNZ p
  have cc := pow_ne_zero 2 hc
  have ca := C_ne_zero.mpr cc
  have diff {T : Poly} (et : Telescope (N :: L) T P G c) :
      T ≠ 0 ∧
      (T * P.comp G - C (c ^ 2) * T.comp G * P).natDegree + 2 * N.natDegree =
        P.natDegree + P.natDegree * G.natDegree := by
    obtain ⟨nz, z⟩ := gap et o p b
    rw [natDegree_comp] at z
    refine ⟨?_, z⟩
    rintro rfl
    simp at nz
  have done {T : Poly} (et : Telescope (N :: L) T P G c)
      (co : IsCoprime T P) (lt : T.natDegree < P.natDegree) :
      ∃ S : Poly, Telescope (N :: L) S P G c ∧ IsCoprime S P ∧ S ≠ 0 ∧
        S.natDegree + 2 * N.natDegree = P.natDegree := by
    obtain ⟨nz, z⟩ := diff et
    refine ⟨T, et, co, nz, ?_⟩
    have h : (C (c ^ 2) * T.comp G * P).natDegree < (T * P.comp G).natDegree := by
      rw [natDegree_mul (mul_ne_zero ca (compNZ nz)) p, natDegree_C_mul cc,
        natDegree_comp, natDegree_mul nz b, natDegree_comp]
      nlinarith
    rw [natDegree_sub_eq_left_of_natDegree_lt h, natDegree_mul nz b, natDegree_comp] at z
    omega
  obtain ⟨nz, z⟩ := diff e
  rcases lt_trichotomy R.natDegree P.natDegree with lt | eq | gt
  · exact done e cop lt
  · have d₁ : (R * P.comp G).natDegree = P.natDegree + P.natDegree * G.natDegree := by
      rw [natDegree_mul nz b, natDegree_comp, eq]
    have d₂ : (C (c ^ 2) * R.comp G * P).natDegree =
        P.natDegree + P.natDegree * G.natDegree := by
      rw [natDegree_mul (mul_ne_zero ca (compNZ nz)) p, natDegree_C_mul cc,
        natDegree_comp, eq, add_comm]
    have h := coeff_eq_zero_of_natDegree_lt (p := R * P.comp G - C (c ^ 2) * R.comp G * P)
      (n := P.natDegree + P.natDegree * G.natDegree) (by omega)
    rw [coeff_sub, ← d₁, coeff_natDegree, d₁, ← d₂, coeff_natDegree, sub_eq_zero,
      leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_comp cg, leadingCoeff_comp cg, eq] at h
    have rp := leadingCoeff_ne_zero.mpr nz
    have pp := leadingCoeff_ne_zero.mpr p
    have gp := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < G.natDegree))
    have one : c ^ 2 = 1 := by
      apply mul_right_cancel₀ (mul_ne_zero rp (mul_ne_zero pp (pow_ne_zero P.natDegree gp)))
      linear_combination -h
    let u := R.leadingCoeff / P.leadingCoeff
    have unz : u ≠ 0 := div_ne_zero rp pp
    have et : Telescope (N :: L) (R - C u * P) P G c := by
      unfold Telescope at e ⊢
      rw [one, C_1, one_mul] at e
      rw [one, C_1, one_mul, sub_comp, mul_comp, C_comp]
      exact shift e _
    have co : IsCoprime (R - C u * P) P := by
      obtain ⟨a, d, hco⟩ := cop
      exact ⟨a, d + a * C u, by linear_combination hco⟩
    apply done et co
    have hd : (C u * P).degree = R.degree := by
      rw [degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr unz) p), natDegree_C_mul unz,
        degree_eq_natDegree nz, eq]
    have hl : R.leadingCoeff = (C u * P).leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_C]; exact (div_mul_cancel₀ _ pp).symm
    rw [← eq]
    exact natDegree_lt_natDegree (diff et).1 (degree_sub_lt_left hd.symm nz hl)
  · have h : (R * P.comp G).natDegree < (C (c ^ 2) * R.comp G * P).natDegree := by
      rw [natDegree_mul nz b, natDegree_comp, natDegree_mul (mul_ne_zero ca (compNZ nz)) p,
        natDegree_C_mul cc, natDegree_comp]
      nlinarith
    rw [natDegree_sub_eq_right_of_natDegree_lt h, natDegree_mul (mul_ne_zero ca (compNZ nz)) p,
      natDegree_C_mul cc, natDegree_comp] at z
    nlinarith

/-- Universal degree bounds for any nonempty ordered polynomial block. -/
theorem degrees (e : Telescope (N :: L) R P G c)
    (o : Ordered (N :: L) (G.natDegree * N.natDegree))
    (p : P ≠ 0) (cop : IsCoprime R P) (hc : c ≠ 0) (dg : 2 ≤ G.natDegree) :
    let f := P.natDegree
    let D := G.natDegree
    let h := (N :: L).length
    let s := mass (N :: L)
    2 * N.natDegree ≤ f ∧
    2 * s ≤ (2 ^ h - 1) * f ∧ (D - 1) * f ≤ 2 * s ∧
    2 * D * N.natDegree ≤ f + 2 * s ∧ D ≤ 2 ^ h := by
  obtain ⟨S, et, co, nz, ds⟩ := normalize e o p cop hc dg
  have n := (o.2 N (by simp)).1
  have compNZ {Q : Poly} (q : Q ≠ 0) : Q.comp G ≠ 0 := by
    rw [Ne, comp_eq_zero_iff]
    rintro (hz | ⟨_, hz⟩)
    · exact q hz
    · have : G.natDegree = 0 := natDegree_eq_zero.mpr ⟨_, hz.symm⟩
      omega
  have cc := pow_ne_zero 2 hc
  have cot : IsCoprime (C (c ^ 2) * S.comp G) (P.comp G) := by
    have co' : IsCoprime (S.comp G) (P.comp G) := co.map (compRingHom G)
    refine IsCoprime.mul_left ?_ co'
    refine ⟨C ((c ^ 2)⁻¹), 0, ?_⟩
    rw [zero_mul, add_zero, ← map_mul, inv_mul_cancel₀ cc, C_1]
  obtain ⟨l, m, u⟩ := budget et o p (mul_ne_zero (C_ne_zero.mpr cc) (compNZ nz))
    (compNZ p) cot (by rw [natDegree_C_mul cc, natDegree_comp, natDegree_comp]; nlinarith)
  rw [natDegree_comp, mul_comm] at l
  dsimp only
  refine ⟨by omega, ?_, ?_, by nlinarith only [m], ?_⟩
  · rw [Nat.sub_mul, one_mul]; omega
  · rw [Nat.sub_mul, one_mul]; omega
  · exact Nat.le_of_mul_le_mul_right (l.trans u) (by omega)


/-- At maximal pole degree no factor is lost from the full denominator.
The same scalar works for numerator and denominator. -/
theorem maximal (e : Telescope [N,U] R P G 1)
    (p : P ≠ 0) (cop : IsCoprime R P) (n : N ≠ 0) (u : U ≠ 0)
    (dg : G.natDegree = 3) (f : P.natDegree = N.natDegree + U.natDegree) :
    ∃ a : ℚ, a ≠ 0 ∧
      P.comp G = C a * P * (N * U) ^ 2 ∧
      R.comp G = C a * (R * (N * U) ^ 2 - P * (N ^ 2 + U ^ 2)) := by
  have b : P.comp G ≠ 0 := by
    rw [Ne, comp_eq_zero_iff]
    rintro (h | ⟨_, h⟩)
    · exact p h
    · have : G.natDegree = 0 := natDegree_eq_zero.mpr ⟨_, h.symm⟩
      omega
  have co : IsCoprime (P.comp G) (R.comp G) := cop.symm.map (compRingHom G)
  let T := R * (N * U) ^ 2 - P * (N ^ 2 + U ^ 2)
  have h : T * P.comp G = R.comp G * (P * (N * U) ^ 2) := by
    simp only [Telescope, Clears, one_pow, C_1, one_mul] at e
    unfold T
    linear_combination e
  have w := pow_ne_zero 2 (mul_ne_zero n u)
  obtain ⟨V, hv⟩ := co.dvd_of_dvd_mul_left (show P.comp G ∣ R.comp G * (P * (N * U) ^ 2)
    from h ▸ dvd_mul_left _ _)
  have vn := (mul_ne_zero_iff.mp (hv ▸ mul_ne_zero p w : P.comp G * V ≠ 0)).2
  have z := congrArg natDegree hv
  rw [natDegree_mul p w, natDegree_pow, natDegree_mul n u, natDegree_mul b vn,
    natDegree_comp, dg, f] at z
  let v := V.coeff 0
  have vc : V = C v := eq_C_of_natDegree_eq_zero (by omega)
  have vz : v ≠ 0 := fun hz => vn (by rw [vc, hz, C_0])
  rw [vc] at hv
  have tv : T = R.comp G * C v := by
    apply mul_right_cancel₀ b
    rw [h, hv]
    ring
  refine ⟨v⁻¹, inv_ne_zero vz, ?_, ?_⟩
  · rw [mul_assoc, hv, mul_left_comm, ← map_mul, inv_mul_cancel₀ vz, C_1, mul_one]
  · change R.comp G = C v⁻¹ * T
    rw [tv, mul_left_comm, ← map_mul, inv_mul_cancel₀ vz, C_1, mul_one]

/-- Squarefree part with odd multiplicity, retaining the scalar. -/
theorem splitOdd (p : P ≠ 0) : ∃ Q S : Poly, Squarefree Q ∧ P = Q * S ^ 2 := by
  induction P using WellFounded.induction (measure (fun T : Poly => T.natDegree)).wf with
  | h P ih =>
    by_cases sf : Squarefree P
    · exact ⟨P, 1, sf, by simp⟩
    unfold Squarefree at sf
    push Not at sf
    obtain ⟨W, ⟨Y, eq⟩, nw⟩ := sf
    have ww := mul_ne_zero_iff.mp (eq ▸ p : W * W * Y ≠ 0)
    have wn := (mul_ne_zero_iff.mp ww.1).1
    have wd : W.natDegree ≠ 0 := fun h => nw (isUnit_iff_degree_eq_zero.mpr
      (by rw [degree_eq_natDegree wn, h, Nat.cast_zero]))
    have d : Y.natDegree < P.natDegree := by
      rw [eq, natDegree_mul ww.1 ww.2, natDegree_mul wn wn]; omega
    obtain ⟨Q, S, sqf, hy⟩ := ih Y d ww.2
    exact ⟨Q, W * S, sqf, by rw [eq, hy]; ring⟩

/-- Pull back the odd part of the denominator. Every new pair of roots
in the pullback of this squarefree polynomial uses a critical point. -/
theorem oddPullback {Q S M : Poly} {a : ℚ}
    (sf : Squarefree Q) (s : S ≠ 0) (ha : a ≠ 0) (dg : G.natDegree = 3)
    (e : (Q * S ^ 2).comp G = C a * (Q * S ^ 2) * M ^ 2) :
    ∃ H : Poly, Q.comp G = C a * Q * H ^ 2 ∧
      H.natDegree = Q.natDegree ∧ H ∣ derivative G ∧ Q.natDegree ≤ 2 := by
  have compNZ {T : Poly} (t : T ≠ 0) : T.comp G ≠ 0 := by
    rw [Ne, comp_eq_zero_iff]
    rintro (hz | ⟨_, hz⟩)
    · exact t hz
    · have : G.natDegree = 0 := natDegree_eq_zero.mpr ⟨_, hz.symm⟩
      omega
  have sn := compNZ s
  have eq : Q.comp G * (S.comp G) ^ 2 = C a * Q * (S * M) ^ 2 := by
    rw [mul_comp, pow_comp] at e
    rw [e]; ring
  obtain ⟨X₁, Y, Z, rel, x, y⟩ := UniqueFactorizationMonoid.exists_reduced_factors _ sn (S * M)
  have z := (mul_ne_zero_iff.mp (x.symm ▸ sn : Z * X₁ ≠ 0)).1
  have e₁ : Q.comp G * X₁ ^ 2 = C a * Q * Y ^ 2 := by
    rw [← x, ← y, mul_pow, mul_pow] at eq
    apply mul_right_cancel₀ (pow_ne_zero 2 z)
    linear_combination eq
  have rel₂ : IsRelPrime (X₁ ^ 2) (Y ^ 2) := by
    rw [sq, sq]
    exact (rel.mul_left rel).mul_right (rel.mul_left rel)
  have dvd := rel₂.dvd_of_dvd_mul_right (show X₁ ^ 2 ∣ C a * Q * Y ^ 2 by
    rw [← e₁]; exact dvd_mul_left _ _)
  have unit : IsUnit X₁ := by
    apply sf
    obtain ⟨W, hw⟩ := dvd
    refine ⟨C a⁻¹ * W, ?_⟩
    calc
      Q = C a⁻¹ * (C a * Q) := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, C_1, one_mul]
      _ = _ := by rw [hw]; ring
  obtain ⟨H, hH⟩ := (show S.comp G ∣ S * M by
    rw [← x, ← y]
    exact mul_dvd_mul (dvd_refl _) unit.dvd)
  have h : Q.comp G = C a * Q * H ^ 2 := by
    rw [hH, mul_pow] at eq
    apply mul_right_cancel₀ (pow_ne_zero 2 sn)
    linear_combination eq
  have hn := (mul_ne_zero_iff.mp (h ▸ compNZ sf.ne_zero : C a * Q * H ^ 2 ≠ 0)).2
  have d := congrArg natDegree h
  rw [natDegree_comp, dg, natDegree_mul (mul_ne_zero (C_ne_zero.mpr ha) sf.ne_zero) hn,
    natDegree_C_mul ha, natDegree_pow] at d
  have sep := (separable_def Q).mp (PerfectField.separable_iff_squarefree.mpr sf)
  have co : IsCoprime (Q.comp G) ((derivative Q).comp G) := sep.map (compRingHom G)
  have hd : H ∣ derivative G := by
    have dv : H ∣ Q.comp G := by rw [h, sq, ← mul_assoc]; exact dvd_mul_left _ _
    apply (co.of_isCoprime_of_dvd_left dv).dvd_of_dvd_mul_right
    rw [← derivative_comp, h, sq, ← mul_assoc, derivative_mul, derivative_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have le := (natDegree_le_of_dvd hd (derivative_ne_zero.mpr (by omega))).trans
    (natDegree_derivative_le G)
  exact ⟨H, h, by omega, hd, by omega⟩

/-- A rational fixed point where the cancellation factor does not vanish
must have a neutral multiplier. The scales can be polynomials. -/
theorem neutralAt {V W : Poly} {x : ℚ} (p : P ≠ 0) (co : IsCoprime R P)
    (ep : V * P.comp G = W * P * (N * U)^2)
    (er : V * R.comp G = W * (R * (N * U)^2 - P * (N^2+U^2)))
    (fix : G.eval x = x) (vn : V.eval x ≠ 0) :
    W.eval x * (N.eval x * U.eval x)^2 = V.eval x ∧
      ((derivative G).eval x = 1 ∨ (derivative G).eval x = -1) := by
  have hp := congrArg (eval x) ep
  have hr := congrArg (eval x) er
  simp only [eval_comp, fix, eval_mul, eval_sub, eval_add, eval_pow] at hp hr
  have px : P.eval x = 0 := by
    by_contra nz
    have an : W.eval x ≠ 0 := by intro h; simp [h, nz, vn] at hp
    have z : W.eval x * P.eval x ^ 2 * (N.eval x ^ 2 + U.eval x ^ 2) = 0 := by
      linear_combination P.eval x * hr - R.eval x * hp
    have z' := (mul_eq_zero.mp z).resolve_left (mul_ne_zero an (pow_ne_zero _ nz))
    have ne : N.eval x = 0 := by nlinarith [sq_nonneg (U.eval x)]
    simp [ne, nz, vn] at hp
  have rx : R.eval x ≠ 0 := by
    obtain ⟨A, B, h⟩ := co
    intro he
    have t := congrArg (eval x) h
    simp [he, px] at t
  have ax : W.eval x * (N.eval x * U.eval x) ^ 2 = V.eval x := by
    rw [px, zero_mul, sub_zero] at hr
    apply mul_left_cancel₀ rx
    linear_combination -hr
  obtain ⟨D, hd⟩ := (show X - C x ∣ G - C x from dvd_iff_isRoot.mpr
    (by simp [IsRoot, fix]))
  obtain ⟨Z, hz, z⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p x
  have xn : Z.eval x ≠ 0 := fun h => z (dvd_iff_isRoot.mpr h)
  let m := P.rootMultiplicity x
  have mp : m ≠ 0 := ((rootMultiplicity_pos p).mpr (show P.IsRoot x from px)).ne'
  have he : V * D ^ m * Z.comp G = W * Z * (N * U) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero m (X_sub_C_ne_zero x))
    have t : V * ((X - C x) ^ m * Z).comp G = W * ((X - C x) ^ m * Z) * (N * U) ^ 2 := by
      rw [show (X - C x) ^ m * Z = P from hz.symm, ep]
    rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp, hd, mul_pow] at t
    linear_combination t
  have t := congrArg (eval x) he
  simp only [eval_mul, eval_pow, eval_comp, fix] at t
  have d : D.eval x ^ m = 1 := by
    apply mul_left_cancel₀ vn
    apply mul_right_cancel₀ xn
    linear_combination t + Z.eval x * ax
  have dd := congrArg (fun W : Poly => (derivative W).eval x) hd
  simp [derivative_mul] at dd
  rw [dd]
  exact ⟨ax, ((pow_eq_one_iff_of_ne_zero mp).mp d).imp_right And.left⟩

/-- With no denominator cancellation, every rational fixed point is a pole
and has multiplier of absolute value one. -/
theorem neutral {a x : ℚ} (p : P ≠ 0) (co : IsCoprime R P)
    (ep : P.comp G = C a * P * (N * U) ^ 2)
    (er : R.comp G = C a * (R * (N * U) ^ 2 - P * (N ^ 2 + U ^ 2)))
    (fix : G.eval x = x) :
    0 < a ∧ ((derivative G).eval x = 1 ∨ (derivative G).eval x = -1) := by
  obtain ⟨ax,h⟩ := neutralAt (V := 1) (W := C a) p co ((one_mul _).trans ep)
    ((one_mul _).trans er) fix (by simp)
  rw [eval_C, eval_one] at ax
  have ap : 0 < a := by
    by_contra! ha
    have := mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg (N.eval x * U.eval x))
    linarith
  exact ⟨ap,h⟩

/-- A linear squarefree part would force two rational fixed points with
multipliers 1 and 5. This excludes every odd maximal denominator degree. -/
theorem noOddMaximal (e : Telescope [N,U] R P G 1)
    (p : P ≠ 0) (co : IsCoprime R P) (n : N ≠ 0) (u : U ≠ 0)
    (dg : G.natDegree = 3) (f : P.natDegree = N.natDegree + U.natDegree)
    (odd : Odd P.natDegree) : False := by
  obtain ⟨a, an, ep, er⟩ := maximal e p co n u dg f
  obtain ⟨Q, S, sf, eq⟩ := splitOdd p
  have s : S ≠ 0 := by intro h; simp [h, p] at eq
  obtain ⟨H, h, dh, _, dq⟩ := oddPullback (M := N * U) sf s an dg
    (by rw [← eq, ep])
  have q1 : Q.natDegree = 1 := by
    have d := congrArg natDegree eq
    rw [natDegree_mul sf.ne_zero (pow_ne_zero _ s), natDegree_pow] at d
    obtain ⟨i, hi⟩ := odd
    omega
  have hc : H.natDegree = 1 := dh.trans q1
  let l := Q.coeff 1
  let b := H.coeff 1
  let c := H.coeff 0
  have ln : l ≠ 0 := by
    unfold l; rw [← q1, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr sf.ne_zero
  have bn : b ≠ 0 := by
    unfold b; rw [← hc, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < H.natDegree))
  let x := -Q.coeff 0 / l
  have q : Q = C l * (X - C x) := by
    calc
      Q = C l * X + C (Q.coeff 0) := eq_X_add_C_of_natDegree_le_one q1.le
      _ = _ := by
        rw [mul_sub, ← map_mul, show l * x = -Q.coeff 0 by
          unfold x; exact mul_div_cancel₀ _ ln, map_neg, sub_neg_eq_add]
  have form : G - C x = C a * (X - C x) * H ^ 2 := by
    rw [q, mul_comp, C_comp, sub_comp, X_comp, C_comp] at h
    apply mul_left_cancel₀ (C_ne_zero.mpr ln)
    linear_combination h
  have lin : H = C b * X + C c := eq_X_add_C_of_natDegree_le_one hc.le
  have ge (t : ℚ) : G.eval t - x = a * (t - x) * (b * t + c) ^ 2 := by
    have he := congrArg (eval t) form
    simpa only [lin, eval_sub, eval_add, eval_mul, eval_X, eval_pow, eval_C] using he
  have de (t : ℚ) : (derivative G).eval t =
      a * (b * t + c) ^ 2 + 2 * a * (t - x) * (b * t + c) * b := by
    have he := congrArg (fun W : Poly => (derivative W).eval t) form
    simp [lin, derivative_mul, derivative_pow] at he
    linear_combination he
  have gx : G.eval x = x := by simpa using sub_eq_zero.mp (by simpa using ge x : G.eval x - x = 0)
  obtain ⟨ap, dx⟩ := neutral p co ep er gx
  rw [de, sub_self, mul_zero, zero_mul, zero_mul, add_zero] at dx
  have ax : a * (b * x + c) ^ 2 = 1 :=
    dx.resolve_right (by nlinarith [mul_nonneg ap.le (sq_nonneg (b * x + c))])
  let y := -x - 2 * c / b
  have by' : b * y + c = -(b * x + c) := by unfold y; field_simp; ring
  have gy : G.eval y = y := by
    have t := ge y
    rw [by', neg_sq, mul_right_comm, ax] at t
    linarith
  have dy : (derivative G).eval y = 5 := by
    rw [de, by']
    linear_combination 5 * ax - 2 * a * (b * x + c) * by'
  rcases (neutral p co ep er gy).2 with h1 | h1 <;> linarith

/-- A nonzero difference of polynomial squares has degree at least that
of either square root. -/
theorem squareGap (h : (A ^ 2 - B ^ 2).natDegree < B.natDegree) :
    A ^ 2 - B ^ 2 = 0 := by
  by_contra nz
  rw [sq_sub_sq] at h nz
  obtain ⟨p, q⟩ := mul_ne_zero_iff.mp nz
  rw [natDegree_mul p q] at h
  have d := natDegree_sub_le (A + B) (A - B)
  rw [show A + B - (A - B) = C 2 * B by rw [map_ofNat]; ring,
    natDegree_C_mul (by norm_num : (2 : ℚ) ≠ 0)] at d
  omega

/-- Polynomial approximation to a square up to the middle coefficient
forces a constant shift of its square root. -/
theorem middle {K W : Poly} (k : K.natDegree = 0)
    (w : 0 < W.natDegree) (u : U.natDegree = W.natDegree)
    (h : (K * U ^ 2 - W ^ 2).natDegree ≤ W.natDegree) :
    ∃ A B : Poly, A ^ 2 = K ∧ A * U = W + B ∧ B.natDegree = 0 := by
  have vn := ne_zero_of_natDegree_gt w
  have un := ne_zero_of_natDegree_gt (u.symm ▸ w : 0 < U.natDegree)
  have kn : K ≠ 0 := by
    intro hz
    rw [hz, zero_mul, zero_sub, natDegree_neg, natDegree_pow] at h
    omega
  have d₁ : (K * U ^ 2).natDegree = 2 * W.natDegree := by
    rw [natDegree_mul kn (pow_ne_zero _ un), natDegree_pow, u, k, zero_add]
  have d₂ := natDegree_pow W 2
  have cl := coeff_eq_zero_of_natDegree_lt (h.trans_lt (show W.natDegree < 2 * W.natDegree by omega))
  rw [coeff_sub, ← d₁, coeff_natDegree, d₁, ← d₂, coeff_natDegree, sub_eq_zero,
    leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_pow] at cl
  let a := W.leadingCoeff / U.leadingCoeff
  have ul := leadingCoeff_ne_zero.mpr un
  have wl := leadingCoeff_ne_zero.mpr vn
  have al : a ≠ 0 := div_ne_zero wl ul
  have eq : (C a) ^ 2 = K := by
    rw [← map_pow, show a ^ 2 = K.leadingCoeff by
      unfold a; rw [div_pow, ← cl, mul_div_cancel_right₀ _ (pow_ne_zero _ ul)]]
    unfold leadingCoeff
    rw [k]; exact (eq_C_of_natDegree_eq_zero k).symm
  let B := C a * U - W
  refine ⟨C a, B, eq, by unfold B; ring, ?_⟩
  have dp : W.natDegree ≤ (C a * U + W).natDegree := by
    by_contra! bad
    have ha := coeff_eq_zero_of_natDegree_lt bad
    rw [coeff_add, coeff_C_mul, ← u, coeff_natDegree, u, coeff_natDegree] at ha
    have hl : a * U.leadingCoeff = W.leadingCoeff := div_mul_cancel₀ _ ul
    apply wl
    linarith
  by_cases z : B = 0
  · rw [z, natDegree_zero]
  have nz : C a * U + W ≠ 0 := ne_zero_of_natDegree_gt (w.trans_le dp)
  rw [← eq, ← mul_pow, sq_sub_sq, natDegree_mul nz z] at h
  omega

/-- The two final square completions, with arbitrary nonconstant N. -/
theorem complete {K V Y : Poly} (n : 0 < N.natDegree) (kn : K ≠ 0)
    (k : K.natDegree = 0) (v : V.natDegree = 0) (ak : A ^ 2 = K)
    (h : K * (Y ^ 2 - K) * ((2 * V + K) * N ^ 2 + V ^ 2) =
      N ^ 2 * (N ^ 2 - K) * (N ^ 2 + V) ^ 2) : False := by
  have dn := ne_zero_of_natDegree_gt n
  have two (Z : Poly) : (2 * Z).natDegree = Z.natDegree := by
    simpa only [map_ofNat] using natDegree_C_mul (p := Z) (by norm_num : (2 : ℚ) ≠ 0)
  have eight (Z : Poly) : (8 * Z).natDegree = Z.natDegree := by
    simpa only [map_ofNat] using natDegree_C_mul (p := Z) (by norm_num : (8 : ℚ) ≠ 0)
  have cd (m : ℕ) : (K ^ m).natDegree = 0 := by rw [natDegree_pow, k, mul_zero]
  have cst (a : ℚ) (Z : Poly) : (C a * Z).natDegree ≤ Z.natDegree := natDegree_C_mul_le _ _
  by_cases lin : 2 * V + K = 0
  · have j : (4 * (A * K) * Y) ^ 2 - (8 * N ^ 4 - 8 * (K * N ^ 2) + K ^ 2) ^ 2 =
        15 * K ^ 4 := by
      have h' : 4 * (K * (Y ^ 2 - K)) * K ^ 2 =
          N ^ 2 * (N ^ 2 - K) * (2 * N ^ 2 - K) ^ 2 * 4 := by
        have z : K = -(2 * V) := by linear_combination lin
        rw [z] at h ⊢
        linear_combination 16 * h
      linear_combination 4 * h' + 16 * K ^ 2 * Y ^ 2 * ak
    have d : (8 * N ^ 4 - 8 * (K * N ^ 2) + K ^ 2).natDegree = 4 * N.natDegree := by
      have lt : (8 * (K * N ^ 2)).natDegree < (8 * N ^ 4).natDegree := by
        rw [eight, eight, natDegree_mul kn (pow_ne_zero _ dn), k, natDegree_pow, natDegree_pow]
        omega
      rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_sub_eq_left_of_natDegree_lt lt,
        eight, natDegree_pow]
      rw [cd, natDegree_sub_eq_left_of_natDegree_lt lt, eight, natDegree_pow]
      omega
    have d' := cst 15 (K ^ 4)
    rw [map_ofNat, cd] at d'
    have bad := squareGap (A := 4 * (A * K) * Y)
      (B := 8 * N ^ 4 - 8 * (K * N ^ 2) + K ^ 2) (by rw [j, d]; omega)
    rw [j] at bad
    exact (mul_ne_zero (by norm_num : (15 : Poly) ≠ 0) (pow_ne_zero _ kn)) bad
  let D := 2 * V + K
  let Z := D * N ^ 2 + V ^ 2
  have dn' : D.natDegree = 0 := by
    have r := natDegree_add_le (2 * V) K
    rw [two, v, k] at r
    exact Nat.eq_zero_of_le_zero r
  have dz : 0 < Z.natDegree := by
    have q : (V ^ 2).natDegree < (D * N ^ 2).natDegree := by
      rw [natDegree_pow, v, natDegree_mul lin (pow_ne_zero _ dn), natDegree_pow, dn']
      omega
    unfold Z
    rw [natDegree_add_eq_left_of_natDegree_lt q]
    exact lt_of_le_of_lt (Nat.zero_le _) q
  have dvd : Z ∣ V ^ 4 * (V + K) ^ 4 := by
    have m : Z ∣ (D * N ^ 2) * (D * (N ^ 2 - K)) * (D * (N ^ 2 + V)) ^ 2 := by
      refine ⟨D ^ 4 * K * (Y ^ 2 - K), ?_⟩
      unfold Z D
      linear_combination -(2 * V + K) ^ 4 * h
    have aux : Z ∣ (Z - V ^ 2) * (Z - (V + K) ^ 2) * (Z + V * (V + K)) ^ 2 := by
      convert m using 1
      unfold Z D
      ring
    have e₀ : Z ∣ (Z - V ^ 2) * (Z - (V + K) ^ 2) * (Z + V * (V + K)) ^ 2 -
        V ^ 4 * (V + K) ^ 4 := by
      refine ⟨Z ^ 3 - K ^ 2 * Z ^ 2 -
        (2 * V ^ 4 + 4 * V ^ 3 * K + 4 * V ^ 2 * K ^ 2 + 2 * V * K ^ 3) * Z -
        K ^ 2 * V ^ 2 * (V + K) ^ 2, ?_⟩
      ring
    exact (dvd_sub_right aux).mp e₀
  have vv : V ^ 4 * (V + K) ^ 4 = 0 := by
    by_contra nz
    have r := natDegree_le_of_dvd dvd nz
    have dh := natDegree_add_le V K
    rw [k, v] at dh
    have d := natDegree_mul_le (p := V ^ 4) (q := (V + K) ^ 4)
    rw [natDegree_pow, natDegree_pow, v] at d
    omega
  simp only [mul_eq_zero, pow_eq_zero_iff (by decide : 4 ≠ 0)] at vv
  rcases vv with z | z
  · rw [z] at h
    have j : (2 * K * Y) ^ 2 - (N * (2 * N ^ 2 - K)) ^ 2 = 4 * K ^ 3 - K ^ 2 * N ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 dn)
      linear_combination 4 * h
    have d : (2 * N ^ 2 - K).natDegree = 2 * N.natDegree := by
      rw [natDegree_sub_eq_left_of_natDegree_lt, two, natDegree_pow]
      rw [two, natDegree_pow, k]; omega
    have ne : 2 * N ^ 2 - K ≠ 0 := ne_zero_of_natDegree_gt (by rw [d]; omega : 0 < (2 * N ^ 2 - K).natDegree)
    have d' := cst 4 (K ^ 3)
    rw [map_ofNat, cd] at d'
    have lt : (4 * K ^ 3).natDegree < (K ^ 2 * N ^ 2).natDegree := by
      rw [natDegree_mul (pow_ne_zero _ kn) (pow_ne_zero _ dn), cd, natDegree_pow]; omega
    have hd := natDegree_sub_eq_right_of_natDegree_lt lt
    rw [natDegree_mul (pow_ne_zero 2 kn) (pow_ne_zero 2 dn), cd, natDegree_pow] at hd
    have bad := squareGap (A := 2 * K * Y) (B := N * (2 * N ^ 2 - K))
      (by rw [j, hd, natDegree_mul dn ne, d]; omega)
    rw [j] at bad
    rw [bad, natDegree_zero] at hd
    omega
  · have j : (K * Y) ^ 2 + (N * (N ^ 2 - K)) ^ 2 = K ^ 3 := by
      rw [show V = -K by linear_combination z] at h
      have ne : N ^ 2 - K ≠ 0 := by
        intro he
        have eq := congrArg natDegree (sub_eq_zero.mp he)
        rw [natDegree_pow, k] at eq; omega
      apply mul_left_cancel₀ ne
      linear_combination -h
    have d : (N * (N ^ 2 - K)).natDegree = 3 * N.natDegree := by
      have lt : K.natDegree < (N ^ 2).natDegree := by rw [natDegree_pow, k]; omega
      have ne : N ^ 2 - K ≠ 0 := ne_zero_of_natDegree_gt
        ((Nat.zero_le _).trans_lt (lt.trans_eq (natDegree_sub_eq_left_of_natDegree_lt lt).symm))
      rw [natDegree_mul dn ne, natDegree_sub_eq_left_of_natDegree_lt lt, natDegree_pow]; omega
    let L := K * Y
    let T := N * (N ^ 2 - K)
    have t : 0 < T.natDegree := by unfold T; rw [d]; omega
    have tn := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt t)
    have eq : L ^ 2 = K ^ 3 - T ^ 2 := by unfold L T; linear_combination j
    have lt : (K ^ 3).natDegree < (T ^ 2).natDegree := by rw [cd, natDegree_pow]; omega
    have bad := congrArg leadingCoeff eq
    rw [leadingCoeff_sub_of_degree_lt' (degree_lt_degree lt), leadingCoeff_pow, leadingCoeff_pow] at bad
    exact tn (by nlinarith [sq_nonneg L.leadingCoeff])

/-- Equality at the first lower bound and the second upper bound cannot
occur together, for any degree of the first output. -/
theorem noDouble (e : Telescope [N,U] R P G 1)
    (p : P ≠ 0) (cop : IsCoprime R P) (n : 0 < N.natDegree)
    (u : U.natDegree = 2 * N.natDegree) (dg : 3 ≤ G.natDegree)
    (f : P.natDegree = 2 * N.natDegree) : False := by
  have og : U.natDegree < G.natDegree * N.natDegree := by nlinarith
  have o : Ordered [N,U] (G.natDegree * N.natDegree) := by
    simp [Ordered]; omega
  obtain ⟨S, es, _, sn, ds⟩ := normalize e o p cop one_ne_zero (by omega)
  have ds0 : S.natDegree = 0 := by omega
  obtain ⟨r, sr⟩ := natDegree_eq_zero.mp ds0
  have rn : r ≠ 0 := fun hz => sn (by rw [← sr, hz, C_0])
  let H := C r⁻¹ * P
  have hr : P = C r * H := by
    unfold H; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ rn, C_1, one_mul]
  have hd : H.natDegree = 2 * N.natDegree := by
    unfold H; rw [natDegree_C_mul (inv_ne_zero rn), f]
  have hn : H ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < H.natDegree)
  have hg : (H.comp G).natDegree = 2 * N.natDegree * G.natDegree := by rw [natDegree_comp, hd]
  have large : 6 * N.natDegree ≤ (H.comp G).natDegree := by nlinarith
  have hgn := ne_zero_of_natDegree_gt (by omega : 0 < (H.comp G).natDegree)
  have nz := ne_zero_of_natDegree_gt n
  have un := ne_zero_of_natDegree_gt (by omega : 0 < U.natDegree)
  let K := N ^ 2 - H
  let T := K * U ^ 2 - H * N ^ 2
  have ht : T * H.comp G = H * N ^ 2 * U ^ 2 := by
    simp only [Telescope, Clears, one_pow, C_1, one_mul, ← sr, hr, mul_comp, C_comp] at es
    apply mul_left_cancel₀ (pow_ne_zero 2 (C_ne_zero.mpr rn))
    unfold T K
    linear_combination es
  have kh : Clears [U] K (H * N ^ 2) 1 (H.comp G) := by
    rw [Clears, Clears, one_mul]
    exact ht
  have ou : Ordered [U] (G.natDegree * N.natDegree) := by simp [Ordered]; omega
  have d := (gap kh ou (mul_ne_zero hn (pow_ne_zero _ nz)) hgn).2
  rw [one_mul, natDegree_mul hn (pow_ne_zero _ nz), natDegree_pow, hd, u] at d
  have lt : (H * N ^ 2).natDegree < (K * H.comp G - H * N ^ 2).natDegree := by
    rw [natDegree_mul hn (pow_ne_zero _ nz), natDegree_pow, hd]; omega
  have q := natDegree_add_eq_left_of_natDegree_lt lt
  rw [sub_add_cancel] at q
  have kn : K ≠ 0 := by
    have g : 0 < (K * H.comp G).natDegree := by omega
    intro z
    rw [z, zero_mul, natDegree_zero] at g; omega
  rw [natDegree_mul kn hgn] at q
  have k : K.natDegree = 0 := by omega
  have td : T.natDegree ≤ 2 * N.natDegree := by
    have tn : T ≠ 0 := by
      intro z
      rw [z, zero_mul] at ht
      exact mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ nz)) (pow_ne_zero _ un) ht.symm
    have r' := congrArg natDegree ht
    rw [natDegree_mul tn hgn, natDegree_mul (mul_ne_zero hn (pow_ne_zero _ nz)) (pow_ne_zero _ un),
      natDegree_mul hn (pow_ne_zero _ nz), natDegree_pow, natDegree_pow, hd, u] at r'
    omega
  have h : (K * U ^ 2 - (N ^ 2) ^ 2).natDegree ≤ (N ^ 2).natDegree := by
    rw [show K * U ^ 2 - (N ^ 2) ^ 2 = T - K * N ^ 2 by unfold T K; ring]
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_mul kn (pow_ne_zero _ nz), k, zero_add, natDegree_pow]
    exact max_le td le_rfl
  obtain ⟨A, V, ak, av, v⟩ := middle k (by rw [natDegree_pow]; omega)
    (by rw [natDegree_pow, u]) h
  have hv : K * U ^ 2 = (N ^ 2 + V) ^ 2 := by rw [← av, mul_pow, ak]
  have eq : H = N ^ 2 - K := by unfold K; ring
  have gc : H.comp G = (N.comp G) ^ 2 - K := by
    rw [eq, sub_comp, pow_comp]
    congr 1
    conv_lhs => rw [eq_C_of_natDegree_eq_zero k, C_comp]
    exact (eq_C_of_natDegree_eq_zero k).symm
  apply complete (Y := N.comp G) n kn k v ak
  unfold T at ht
  rw [hv, gc, eq] at ht
  linear_combination K * ht + N ^ 2 * (N ^ 2 - K) * hv

/-- A two-output block compatible with greedy growth has cubic transition.
The maximal odd degrees and the lower corner on the doubling face are gone. -/
theorem two (e : Telescope [N,U] R P G 1)
    (p : P ≠ 0) (cop : IsCoprime R P) (n : 0 < N.natDegree)
    (first : 3 * N.natDegree ≤ 2 * U.natDegree)
    (last : 3 * U.natDegree ≤ 2 * G.natDegree * N.natDegree) :
    G.natDegree = 3 ∧ U.natDegree ≤ 2 * N.natDegree ∧ 2 * N.natDegree ≤ P.natDegree ∧
    P.natDegree ≤ N.natDegree + U.natDegree ∧
    (P.natDegree = N.natDegree + U.natDegree → Even P.natDegree) ∧
    (U.natDegree = 2 * N.natDegree → 2 * N.natDegree < P.natDegree) := by
  have dg : 3 ≤ G.natDegree := by by_contra! h; nlinarith
  have og : U.natDegree < G.natDegree * N.natDegree := by nlinarith
  have o : Ordered [N,U] (G.natDegree * N.natDegree) := by simp [Ordered]; omega
  obtain ⟨lo, up, bd, _, d⟩ := degrees e o p cop one_ne_zero (by omega)
  simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.length_cons, List.length_nil] at up bd d
  have ub : 2 * U.natDegree ≤ P.natDegree + 2 * N.natDegree := by
    obtain ⟨S, es, _, sn, ds⟩ := normalize e o p cop one_ne_zero (by omega)
    have pn := ne_zero_of_natDegree_gt (by rw [natDegree_comp]; nlinarith : 0 < (P.comp G).natDegree)
    have h := (gap (R := S * N ^ 2 - P) (P := P * N ^ 2) (N := U) (L := [])
      (A := C ((1:ℚ) ^ 2) * S.comp G) (B := P.comp G) es
      (show Ordered [U] (G.natDegree * N.natDegree) by simp [Ordered]; omega)
      (mul_ne_zero p (pow_ne_zero _ (ne_zero_of_natDegree_gt n))) pn).2
    rw [natDegree_mul p (pow_ne_zero _ (ne_zero_of_natDegree_gt n)), natDegree_pow] at h
    simp only [one_pow, C_1, one_mul] at h
    have l : (S.comp G * (P * N ^ 2)).natDegree <
        ( (S * N ^ 2 - P) * P.comp G - S.comp G * (P * N ^ 2)).natDegree := by
      have z := natDegree_mul_le (p := S.comp G) (q := P * N ^ 2)
      rw [natDegree_comp, natDegree_mul p (pow_ne_zero _ (ne_zero_of_natDegree_gt n)),
        natDegree_pow] at z
      rw [natDegree_comp (p := P)] at h
      nlinarith
    have z := natDegree_add_eq_left_of_natDegree_lt l
    rw [sub_add_cancel] at z
    by_cases he : S * N ^ 2 - P = 0
    · have zpos : 0 < ((S * N ^ 2 - P) * P.comp G).natDegree := by omega
      rw [he, zero_mul, natDegree_zero] at zpos
      omega
    rw [natDegree_mul he pn] at z
    omega
  have g3 : G.natDegree = 3 := by
    by_contra ne
    have g4 : G.natDegree = 4 := by norm_num at d; omega
    rw [g4] at bd
    norm_num at bd
    exact noDouble e p cop n (by omega) dg (by omega)
  rw [g3] at bd last
  norm_num at bd last
  refine ⟨g3, by omega, lo, by omega, ?_, ?_⟩
  · intro eq
    rw [Nat.even_iff]
    by_contra ne
    have od : Odd P.natDegree := ⟨P.natDegree / 2, by omega⟩
    exact noOddMaximal e p cop (ne_zero_of_natDegree_gt n)
      (ne_zero_of_natDegree_gt (by omega : 0 < U.natDegree)) g3 eq od
  · intro double
    exact lt_of_le_of_ne lo (fun he => noDouble e p cop n double dg he.symm)

/-- All degree tuples with linear first output, with arbitrary coefficients. -/
theorem noLinear (e : Telescope [N,U] R P G 1)
    (p : P ≠ 0) (cop : IsCoprime R P) (n : N.natDegree = 1)
    (first : 3 * N.natDegree ≤ 2 * U.natDegree)
    (last : 3 * U.natDegree ≤ 2 * G.natDegree * N.natDegree) : False := by
  obtain ⟨_, up, lo, hi, parity, neq⟩ := two e p cop (by omega) first last
  obtain ⟨i, _⟩ := parity (by have := neq (by omega); omega)
  omega


/-- Differential identities at a quadratic odd part and its center. -/
theorem quadraticRelations {Q H : Poly} {a : ℚ} (dg : G.natDegree = 3)
    (sf : Squarefree Q) (dq : Q.natDegree = 2)
    (hq : Q.comp G = C a * Q * H ^ 2) (dh : H.natDegree = Q.natDegree)
    (div : H ∣ derivative G) :
    (∃ x : ℚ, G.eval x = x ∧ Q.eval x ≠ 0 ∧ ((derivative G).eval x)^2 = 9) ∧
    (derivative G)^2 * Q = 9 * Q.comp G ∧
    2 * derivative (derivative G) * Q + derivative G * derivative Q =
      9 * (derivative Q).comp G ∧
    ∃ u v : ℚ, u ≠ 0 ∧ derivative Q = C u * X + C v ∧
      derivative (derivative Q) = C u ∧
      derivative (derivative (derivative G)) * derivative Q =
        derivative (derivative G) * C u := by
  have gn := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < G.natDegree))
  have qn := leadingCoeff_ne_zero.mpr sf.ne_zero
  obtain ⟨L, hl⟩ := div
  have nz := derivative_ne_zero.mpr (by omega : G.natDegree ≠ 0)
  have p := mul_ne_zero_iff.mp (hl ▸ nz : H * L ≠ 0)
  have ld := congrArg natDegree hl
  rw [natDegree_derivative, natDegree_mul p.1 p.2] at ld
  let l := L.coeff 0
  have lc : L = C l := eq_C_of_natDegree_eq_zero (by omega)
  rw [lc] at hl
  have h₁ := congrArg leadingCoeff hq
  have h₂ := congrArg leadingCoeff hl
  rw [leadingCoeff_comp (by omega), leadingCoeff_mul, leadingCoeff_mul,
    leadingCoeff_C, leadingCoeff_pow, dq] at h₁
  rw [leadingCoeff_derivative, leadingCoeff_mul, leadingCoeff_C, dg] at h₂
  norm_num at h₂
  have hs : l^2 = 9*a := by
    apply mul_left_cancel₀ (mul_ne_zero qn (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr p.1)))
    linear_combination 9 * h₁ - Q.leadingCoeff * (G.leadingCoeff * 3 + H.leadingCoeff * l) * h₂
  have de : (derivative G)^2 * Q = 9 * Q.comp G := by
    rw [hl, mul_pow, ← map_pow, hs, map_mul, map_ofNat, hq]; ring
  have e₁ : 2 * derivative (derivative G) * Q + derivative G * derivative Q =
      9 * (derivative Q).comp G := by
    have r := congrArg derivative de
    simp only [derivative_mul, derivative_sq, map_ofNat, derivative_ofNat,
      derivative_comp] at r
    apply mul_left_cancel₀ nz
    linear_combination r
  have qq : (derivative Q).natDegree = 1 := by rw [natDegree_derivative, dq]
  let u := (derivative Q).coeff 1
  let v := (derivative Q).coeff 0
  have lin : derivative Q = C u * X + C v := eq_X_add_C_of_natDegree_le_one qq.le
  have un : u ≠ 0 := by
    unfold u; rw [← qq, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (derivative_ne_zero.mpr (by omega))
  have q₂ : derivative (derivative Q) = C u := by rw [lin, derivative_add,
    derivative_C_mul_X, derivative_C, add_zero]
  have e₂ : 2 * derivative (derivative (derivative G)) * Q +
      3 * derivative (derivative G) * derivative Q = 8 * derivative G * C u := by
    have r := congrArg derivative e₁
    simp only [derivative_add, derivative_mul, derivative_ofNat,
      derivative_comp, q₂, C_comp] at r
    linear_combination r
  have e₃ : derivative (derivative (derivative G)) * derivative Q =
      derivative (derivative G) * C u := by
    have r := congrArg derivative e₂
    have d₄ : derivative (derivative (derivative (derivative G))) = 0 :=
      derivative_of_natDegree_zero (by simp only [natDegree_derivative,dg])
    simp only [derivative_add, derivative_mul, derivative_ofNat, derivative_C, q₂, d₄] at r
    apply mul_left_cancel₀ (by norm_num : (5 : Poly) ≠ 0)
    linear_combination r
  let x := -v/u
  have qx : (derivative Q).eval x = 0 := by
    rw [lin, eval_add, eval_mul, eval_C, eval_C, eval_X]
    unfold x; field_simp; ring
  have xc : Q.eval x ≠ 0 := by
    obtain ⟨A, B, ex⟩ := (separable_def Q).mp (PerfectField.separable_iff_squarefree.mpr sf)
    intro h
    have r := congrArg (eval x) ex
    simp [h, qx] at r
  have second : (derivative (derivative G)).eval x = 0 := by
    have r := congrArg (eval x) e₃
    simpa [qx,un] using r.symm
  have fix : G.eval x = x := by
    have r := congrArg (eval x) e₁
    simp only [eval_add, eval_mul, eval_comp, second, qx, zero_mul, mul_zero,
      add_zero, eval_ofNat] at r
    rw [lin, eval_add, eval_mul, eval_X, eval_C, eval_C] at r qx
    apply mul_left_cancel₀ un
    linarith
  refine ⟨⟨x,fix,xc,?_⟩,de,e₁,u,v,un,lin,q₂,e₃⟩
  have r := congrArg (eval x) de
  simp only [eval_mul, eval_pow, eval_comp, fix, eval_ofNat] at r
  exact mul_right_cancel₀ xc r

/-- A quadratic odd part forces a fixed point at its critical point.
The multiplier squared there must be nine. -/
theorem quadraticCenter {Q H : Poly} {a : ℚ} (dg : G.natDegree = 3)
    (sf : Squarefree Q) (dq : Q.natDegree = 2)
    (hq : Q.comp G = C a * Q * H ^ 2) (dh : H.natDegree = Q.natDegree)
    (div : H ∣ derivative G) :
    ∃ x : ℚ, G.eval x = x ∧ ((derivative G).eval x) ^ 2 = 9 := by
  obtain ⟨⟨x,h,_,d⟩,_⟩ := quadraticRelations dg sf dq hq dh div
  exact ⟨x,h,d⟩

/-- At maximal degree the denominator of any cubic two-output telescope
must be a square up to a rational scalar. -/
theorem maximalSquare (e : Telescope [N,U] R P G 1)
    (p : P ≠ 0) (co : IsCoprime R P) (n : N ≠ 0) (u : U ≠ 0)
    (dg : G.natDegree = 3) (f : P.natDegree = N.natDegree + U.natDegree) :
    ∃ a : ℚ, ∃ S : Poly, P = C a * S ^ 2 := by
  obtain ⟨a, an, ep, er⟩ := maximal e p co n u dg f
  obtain ⟨Q, S, sf, eq⟩ := splitOdd p
  have s : S ≠ 0 := by intro h; simp [h, p] at eq
  obtain ⟨H, h, dh, div, dq⟩ := oddPullback (M := N * U) sf s an dg
    (by rw [← eq, ep])
  have zero : Q.natDegree = 0 := by
    by_contra ne
    by_cases one : Q.natDegree = 1
    · have d := congrArg natDegree eq
      rw [natDegree_mul sf.ne_zero (pow_ne_zero _ s), natDegree_pow, one] at d
      exact noOddMaximal e p co n u dg f ⟨S.natDegree, by omega⟩
    obtain ⟨x,fix,bad⟩ := quadraticCenter dg sf (by omega) h dh div
    rcases (neutral p co ep er fix).2 with l | l <;> rw [l] at bad <;> norm_num at bad
  exact ⟨_,S,eq.trans (congrArg (fun W => W * S ^ 2) (eq_C_of_natDegree_eq_zero zero))⟩

/-- A single reciprocal square cannot be a polynomial coboundary.
The final identity would put two unequal polynomial squares a constant apart. -/
theorem noSingle (e : Telescope [N] R P G 1)
    (p : P ≠ 0) (co : IsCoprime R P) (n : 0 < N.natDegree)
    (dg : 2 ≤ G.natDegree) : False := by
  have lt : N.natDegree < G.natDegree * N.natDegree := by nlinarith
  have o : Ordered [N] (G.natDegree * N.natDegree) := by simp [Ordered, n, lt]
  obtain ⟨lo,_,bd,_,d⟩ := degrees e o p co one_ne_zero dg
  simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.length_cons, List.length_nil, zero_add, pow_one] at bd d
  have d2 : G.natDegree = 2 := by omega
  rw [d2] at bd
  norm_num at bd
  obtain ⟨S, es, _, sn, ds⟩ := normalize e o p co one_ne_zero dg
  obtain ⟨r, sr⟩ := natDegree_eq_zero.mp (show S.natDegree = 0 by omega)
  have rn : r ≠ 0 := fun hz => sn (by rw [← sr, hz, C_0])
  let H := C r⁻¹ * P
  have hr : P = C r * H := by
    unfold H; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ rn, C_1, one_mul]
  have hd : H.natDegree = 2 * N.natDegree := by
    unfold H; rw [natDegree_C_mul (inv_ne_zero rn)]; omega
  have hn : H ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < H.natDegree)
  have hg : (H.comp G).natDegree = 4 * N.natDegree := by
    rw [natDegree_comp, hd, d2]; omega
  let K := N ^ 2 - H
  have ht : K * H.comp G = H * N ^ 2 := by
    simp only [Telescope, Clears, one_pow, C_1, one_mul, ← sr, hr, mul_comp, C_comp] at es
    apply mul_left_cancel₀ (pow_ne_zero 2 (C_ne_zero.mpr rn))
    unfold K
    linear_combination es
  have nz := ne_zero_of_natDegree_gt n
  have kn : K ≠ 0 := by
    intro z
    rw [z, zero_mul] at ht
    exact mul_ne_zero hn (pow_ne_zero _ nz) ht.symm
  have k : K.natDegree = 0 := by
    have j := congrArg natDegree ht
    rw [natDegree_mul kn (ne_zero_of_natDegree_gt (by omega : 0 < (H.comp G).natDegree)),
      natDegree_mul hn (pow_ne_zero _ nz), hd, hg, natDegree_pow] at j
    omega
  have eq : H = N ^ 2 - K := by unfold K; ring
  have gc : H.comp G = (N.comp G) ^ 2 - K := by
    rw [eq, sub_comp, pow_comp]
    congr 1
    conv_lhs => rw [eq_C_of_natDegree_eq_zero k, C_comp]
    exact (eq_C_of_natDegree_eq_zero k).symm
  rw [gc, eq] at ht
  have sm : (K * (N.comp G) ^ 2 - (N ^ 2) ^ 2).natDegree ≤ (N ^ 2).natDegree := by
    rw [show K * (N.comp G) ^ 2 - (N ^ 2) ^ 2 = K ^ 2 - K * N ^ 2 by
      linear_combination ht]
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_pow, natDegree_mul kn (pow_ne_zero _ nz), k, zero_add, mul_zero, max_eq_right
      (Nat.zero_le _)]
  obtain ⟨A, _, ak, _, _⟩ := middle k (by rw [natDegree_pow]; omega)
    (by rw [natDegree_comp, natDegree_pow, d2]; omega) sm
  have close : (2 * A * N.comp G)^2 - (2 * N^2 - K)^2 = 3 * K^2 := by
    linear_combination 4 * ht + 4 * (N.comp G)^2 * ak
  have dw : (2 * N^2 : Poly).natDegree = 2 * N.natDegree := by
    have two (Z : Poly) : (2 * Z).natDegree = Z.natDegree := by
      simpa only [map_ofNat] using natDegree_C_mul (p := Z) (by norm_num : (2 : ℚ) ≠ 0)
    rw [two, natDegree_pow]
  have short : (3 * K^2 : Poly).natDegree ≤ (K^2).natDegree := by
    simpa only [map_ofNat] using natDegree_C_mul_le (3 : ℚ) (K^2)
  have zero := squareGap (A := 2 * A * N.comp G) (B := 2 * N^2 - K) (by
    rw [close, natDegree_sub_eq_left_of_natDegree_lt (by omega), dw]
    rw [natDegree_pow, k] at short
    omega)
  rw [close] at zero
  exact (mul_ne_zero (by norm_num : (3 : Poly) ≠ 0) (pow_ne_zero _ kn)) zero

end
end SqBlock

#print axioms SqBlock.gap
#print axioms SqBlock.budget
#print axioms SqBlock.shift
#print axioms SqBlock.normalize
#print axioms SqBlock.degrees
#print axioms SqBlock.maximal
#print axioms SqBlock.splitOdd
#print axioms SqBlock.oddPullback
#print axioms SqBlock.neutralAt
#print axioms SqBlock.neutral
#print axioms SqBlock.noOddMaximal
#print axioms SqBlock.squareGap
#print axioms SqBlock.middle
#print axioms SqBlock.complete
#print axioms SqBlock.noDouble
#print axioms SqBlock.two
#print axioms SqBlock.noLinear
#print axioms SqBlock.quadraticRelations
#print axioms SqBlock.quadraticCenter
#print axioms SqBlock.maximalSquare
#print axioms SqBlock.noSingle
