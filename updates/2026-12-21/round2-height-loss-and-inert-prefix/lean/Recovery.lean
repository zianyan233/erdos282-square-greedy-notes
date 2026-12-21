import Pade

/-! Exact reconstruction from a short rational sum and a small error. -/
namespace SqRecover
open Polynomial SqHeight SqOrbit SqProjective SqPade Filter
noncomputable section

variable {x y r : ℕ → ℚ} {m l : ℕ} {W P Q : Poly}

/-- A short linear form on the truncated sum. -/
theorem approx (s : SumForm x y (m+l)) (w : BoundedForm x W (m+m)) :
    ∃ P Q : Poly, P.natDegree ≤ m ∧ Q.natDegree ≤ m ∧ (P ≠ 0 ∨ Q ≠ 0) ∧
    ∃ c : ℚ, 0 < c ∧ ∀ i, ht (x i)^m * |(x i).den ^ m * lin P Q (x i) (y i)| ≤ c := by
  obtain ⟨U,V,u,v,large,eq⟩ := s
  obtain ⟨P,Q,Z,p,q,z,ne,id⟩ := relation u v w.degree w.nz
  obtain ⟨b,bp,wh⟩ := w.bound
  obtain ⟨_,_,d,dp,zh⟩ := control z
  obtain ⟨c,cp,vh⟩ := large
  refine ⟨P,Q,p,q,ne,c*(b*d),by positivity,fun i => ?_⟩
  have ev : lin P Q (x i) (y i) * V.eval (x i) = W.eval (x i)*Z.eval (x i) := by
    have h := congrArg (eval (x i)) id
    simp only [eval_add,eval_mul,eq] at h
    unfold lin
    linear_combination h
  have prod :
      ((x i).den ^ m * lin P Q (x i) (y i)) * value V (m+l) (x i) =
      value W (m+m) (x i) * value Z l (x i) := by
    unfold value
    rw [pow_add,pow_add]
    linear_combination ((x i).den:ℚ)^m * (x i).den^m * (x i).den^l * ev
  have h := htPos (x i)
  apply le_of_mul_le_mul_right _ (pow_pos h l)
  let E := ((x i).den:ℚ)^m * lin P Q (x i) (y i)
  calc
    _ = ht (x i)^(m+l)*|E| := by unfold E; rw [pow_add]; ring
    _ ≤ c * |value V (m+l) (x i)| * |E| := mul_le_mul_of_nonneg_right (vh i) (abs_nonneg _)
    _ = c * (|value W (m+m) (x i)| * |value Z l (x i)|) := by
      rw [mul_assoc,mul_comm |value V _ _|,← abs_mul,← abs_mul,← prod]
    _ ≤ c * (b*(d*ht (x i)^l)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (wh i) (zh (x i)).2 (abs_nonneg _) bp.le) cp.le
    _ = _ := by ring

def Short (x y r : ℕ → ℚ) (m : ℕ) : Prop :=
  ∃ c : ℚ, 0 < c ∧ ∀ i, ht (x i)^(m+m) * |r i-y i| ≤ c

def Cheap (x r : ℕ → ℚ) (m : ℕ) : Prop :=
  ∀ c : ℚ, 0 < c → ∀ᶠ i in atTop, c * ht (r i) < ht (x i)^m

theorem exactLinear (p : P.natDegree ≤ m) (q : Q.natDegree ≤ m)
    (e : Short x y r m) (cost : Cheap x r m)
    {c : ℚ} (cp : 0 < c)
    (a : ∀ i, ht (x i)^m * |(x i).den ^ m * lin P Q (x i) (y i)| ≤ c) :
    ∀ᶠ i in atTop, lin P Q (x i) (r i) = 0 := by
  obtain ⟨L,lp,_,_,grid⟩ := controlLin p q
  obtain ⟨_,_,d,dp,g⟩ := control p
  obtain ⟨b,bp,h⟩ := e
  filter_upwards [cost ((L:ℚ)*(c+d*b)) (by positivity)] with i hi
  let E (z : ℚ) := ((x i).den:ℚ)^m * lin P Q (x i) z
  have ht' := htPos (x i)
  have size : ht (x i)^m * |E (r i)| ≤ c + d*b := by
    have diff : E (r i) = E (y i) + value P m (x i)*(r i-y i) := by
      unfold E lin value; ring
    rw [diff]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ ht (x i)^m)).trans
    rw [mul_add,abs_mul (value P m (x i))]
    refine add_le_add (a i) ?_
    calc
      _ ≤ ht (x i)^m * (d*ht (x i)^m*|r i-y i|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (g (x i)).2 (abs_nonneg _))
          (by positivity)
      _ = d * (ht (x i)^(m+m)*|r i-y i|) := by rw [pow_add]; ring
      _ ≤ d*b := mul_le_mul_of_nonneg_left (h i) dp.le
  obtain ⟨z,hz⟩ := (grid (x i) (r i)).1
  have zd : (z:ℚ) = L * (r i).den * E (r i) := by unfold E; rw [← hz]; ring
  have lpos : (0:ℚ) < L := by positivity
  have rpos : (0:ℚ) < (r i).den := by exact_mod_cast (r i).den_pos
  have xdp : (0:ℚ) < (x i).den := by exact_mod_cast (x i).den_pos
  by_contra hn
  have nz : z ≠ 0 := by
    intro z0
    rw [z0,Int.cast_zero] at zd
    unfold E at zd
    exact absurd zd.symm (by positivity)
  have lo : (1:ℚ) ≤ |(z:ℚ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |z| from Int.add_one_le_of_lt (abs_pos.mpr nz))
  apply hi.not_ge
  calc
    ht (x i)^m ≤ ht (x i)^m*|(z:ℚ)| := le_mul_of_one_le_right (by positivity) lo
    _ = L * (r i).den * (ht (x i)^m * |E (r i)|) := by
      rw [zd,abs_mul,abs_of_pos (mul_pos lpos rpos)]; ring
    _ ≤ L * (r i).den * (c+d*b) :=
      mul_le_mul_of_nonneg_left size (by positivity)
    _ = L*(c+d*b)*(r i).den := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (denLe _) (by positivity)

theorem avoid (inj : Function.Injective x) (nz : P ≠ 0) :
    ∀ᶠ i in atTop, P.eval (x i) ≠ 0 := by
  obtain ⟨M,b⟩ := ((finite_setOfPred_isRoot nz).preimage (f := x) inj.injOn).bddAbove
  filter_upwards [eventually_gt_atTop M] with i hi
  exact fun z => hi.not_ge (b (show x i ∈ {t | P.IsRoot t} from z))

def EventuallyRep (x r : ℕ → ℚ) (R S : Poly) : Prop :=
  IsCoprime R S ∧ ∀ᶠ i in atTop, R.eval (x i) = r i*S.eval (x i)

/-- Reconstruction at all sufficiently late samples, with a *single*
reduced pair and no recurrence assumption on the parameters. -/
theorem recover (inj : Function.Injective x)
    (s : SumForm x y (m+l)) (w : BoundedForm x W (m+m))
    (e : Short x y r m) (cost : Cheap x r m) :
    ∃ R S : Poly, EventuallyRep x r R S ∧ deg R S < m := by
  obtain ⟨P,Q,p,q,ne,_,cp,a⟩ := approx s w
  have ev := exactLinear p q e cost cp a
  have pn : P ≠ 0 := by
    intro bad
    obtain ⟨i,hi,hn⟩ := (ev.and (avoid inj (ne.resolve_left (not_not.mpr bad)))).exists
    exact hn (by simpa [lin,bad] using hi)
  obtain ⟨S,R,T,rel,ps,qr⟩ := UniqueFactorizationMonoid.exists_reduced_factors _ pn (-Q)
  have tn : T ≠ 0 := fun z => pn (by rw [← ps,z,zero_mul])
  have rep : EventuallyRep x r R S := by
    refine ⟨rel.symm.isCoprime,?_⟩
    filter_upwards [ev,avoid inj tn] with i hi nz
    apply mul_left_cancel₀ nz
    rw [mul_left_comm (T.eval _),← eval_mul,← eval_mul,ps,qr,eval_neg]
    unfold lin at hi
    linarith
  refine ⟨R,S,rep,?_⟩
  obtain ⟨K,kp,h⟩ := lower rep.1 rfl
  by_contra! bad
  obtain ⟨i,he,lt⟩ := (rep.2.and (cost K kp)).exists
  exact lt.not_ge ((pow_le_pow_right₀ (htOne (x i)) bad).trans (h _ _ he))

end
end SqRecover
