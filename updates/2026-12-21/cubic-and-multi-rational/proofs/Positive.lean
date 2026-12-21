import RealCubic
import Fixed

/-! A real pole which is positive on both sides has only such preimages.
In the case of one odd real pole, its odd preimage must therefore be itself. -/
namespace SqPositive
open Polynomial Filter Topology
noncomputable section

variable {P R N U S Q J L G : ℝ[X]} {x : ℝ}

theorem regular (p : P ≠ 0) {l : Filter ℝ} (lim : l ≤ 𝓝 x)
    (ne : ∀ᶠ t in l, t ≠ x) : ∀ᶠ t in l, P.eval t ≠ 0 := by
  have closed : IsClosed ({t | P.IsRoot t} \ {x}) := (finite_setOfPred_isRoot p).sdiff.isClosed
  have h : ∀ᶠ t in 𝓝 x, t ∉ {t | P.IsRoot t} \ {x} :=
    closed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [h.filter_mono lim,ne] with t ht nt
  exact fun e => ht ⟨e,nt⟩

/-- Approach a simple zero on whichever side makes the product positive. -/
theorem side {b c : ℝ} (bn : b ≠ 0) (f : ℝ → ℝ) (ct : Continuous f)
    (fn : f c ≠ 0) :
    ∃ l : Filter ℝ, l.NeBot ∧ l ≤ 𝓝 c ∧ (∀ᶠ t in l, t ≠ c) ∧
      ∀ᶠ t in l, 0 < b*(t-c)*f t := by
  have cont : Continuous (fun t => b*f t) := continuous_const.mul ct
  rcases (mul_ne_zero bn fn).lt_or_gt with neg|pos
  · refine ⟨𝓝[<] c,inferInstance,nhdsWithin_le_nhds,?_,?_⟩
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ne_of_lt ht
    have s : ∀ᶠ t in 𝓝 c, b*f t < 0 := cont.continuousAt.eventually (gt_mem_nhds neg)
    filter_upwards [s.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht u
    rw [mul_right_comm]
    exact mul_pos_of_neg_of_neg ht (sub_neg.mpr u)
  refine ⟨𝓝[>] c,inferInstance,nhdsWithin_le_nhds,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ne_of_gt ht
  have s : ∀ᶠ t in 𝓝 c, 0 < b*f t := cont.continuousAt.eventually (lt_mem_nhds pos)
  filter_upwards [s.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht u
  rw [mul_right_comm]
  exact mul_pos ht (sub_pos.mpr u)

theorem scalar {p r q s a b : ℝ} (ab : a*b ≠ 0) (pn : p ≠ 0) (pos : 0 < q*s)
    (tel : (r*q-s*p)*(a*b)^2 = p*q*(a^2+b^2)) :
    0 < p*r ∧ (s*p)^2 ≤ (p*r)*(q*s) := by
  have h : (s*p)^2 ≤ (p*r)*(q*s) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero ab)
    have nz := mul_nonneg (mul_nonneg (sq_nonneg p) pos.le) (add_nonneg (sq_nonneg a) (sq_nonneg b))
    linear_combination -p*s*tel + nz
  have sn : s ≠ 0 := fun h => pos.ne' (by rw [h,mul_zero])
  have h' := pos_of_mul_pos_left ((sq_pos_of_ne_zero (mul_ne_zero sn pn)).trans_le h) pos.le
  exact ⟨h',h⟩

def Equation (P R G N U : ℝ[X]) : Prop :=
  (R*P.comp G-R.comp G*P)*(N*U)^2 = P*P.comp G*(N^2+U^2)

theorem approach (p : P ≠ 0) (n : N ≠ 0) (u : U ≠ 0) (co : IsCoprime R P)
    (fac : P = Q*S^2) (tel : Equation P R G N U)
    (py : P.eval (G.eval x) = 0) {l : Filter ℝ} [l.NeBot] (lim : l ≤ 𝓝 x)
    (ne : ∀ᶠ t in l, t ≠ x)
    (pos : ∀ᶠ t in l, 0 < P.eval (G.eval t)*R.eval (G.eval t)) :
    P.eval x = 0 ∧ 0 ≤ Q.eval x*R.eval x := by
  have ev : ∀ᶠ t in l, 0 < Q.eval t*R.eval t ∧
      (R.eval (G.eval t)*P.eval t)^2 ≤
        (P.eval t*R.eval t)*(P.eval (G.eval t)*R.eval (G.eval t)) := by
    filter_upwards [regular p lim ne,regular n lim ne,regular u lim ne,pos] with t ht hn hu hp
    have e := congrArg (eval t) (show _ = _ from tel)
    simp only [eval_mul,eval_pow,eval_sub,eval_comp,eval_add] at e
    obtain ⟨a,b⟩ := scalar (mul_ne_zero hn hu) ht hp e
    rw [fac,eval_mul,eval_pow,mul_right_comm] at a
    exact ⟨pos_of_mul_pos_left a (sq_nonneg _),b⟩
  have tend (A : ℝ[X]) : Tendsto A.eval l (𝓝 (A.eval x)) :=
    A.continuous.continuousAt.tendsto.mono_left lim
  have comp (A : ℝ[X]) : Tendsto (fun t => A.eval (G.eval t)) l (𝓝 (A.eval (G.eval x))) :=
    A.continuous.continuousAt.tendsto.comp (tend G)
  have h := le_of_tendsto_of_tendsto (((comp R).mul (tend P)).pow 2)
    (((tend P).mul (tend R)).mul ((comp P).mul (comp R))) (ev.mono fun _ e => e.2)
  rw [py,zero_mul,mul_zero] at h
  have rn : R.eval (G.eval x) ≠ 0 := by
    obtain ⟨A,B,k⟩ := co
    intro z
    have q := congrArg (eval (G.eval x)) k
    simp [py,z] at q
  exact ⟨(mul_eq_zero.mp (by nlinarith : R.eval (G.eval x)*P.eval x = 0)).resolve_left rn,
    ge_of_tendsto ((tend Q).mul (tend R)) (ev.mono fun _ e => e.1.le)⟩

theorem pull (p : P ≠ 0) (n : N ≠ 0) (u : U ≠ 0) (co : IsCoprime R P)
    (fac : P = Q*S^2) (tel : Equation P R G N U) (pc : P.comp G ≠ 0)
    {a b : ℝ} (an : a ≠ 0) (q : Q = C a*(X-C b))
    (py : P.eval (G.eval x) = 0) (sy : 0 < Q.eval (G.eval x)*R.eval (G.eval x)) :
    P.eval x = 0 ∧ 0 < Q.eval x*R.eval x := by
  have good {l : Filter ℝ} (lim : l ≤ 𝓝 x) (ne : ∀ᶠ t in l, t ≠ x) :
      ∀ᶠ t in l, 0 < P.eval (G.eval t)*R.eval (G.eval t) := by
    have ct : Continuous (fun t => Q.eval (G.eval t)*R.eval (G.eval t)) :=
      (Q.continuous.comp G.continuous).mul (R.continuous.comp G.continuous)
    have ev : ∀ᶠ t in 𝓝 x, 0 < Q.eval (G.eval t)*R.eval (G.eval t) :=
      ct.continuousAt.eventually (lt_mem_nhds sy)
    filter_upwards [ev.filter_mono lim,regular pc lim ne] with t hp ht
    rw [eval_comp,fac,eval_mul,eval_pow] at ht
    rw [fac,eval_mul,eval_pow,mul_right_comm]
    exact mul_pos hp (lt_of_le_of_ne (sq_nonneg _) (fun z => ht (by rw [← z,mul_zero])))
  have ne : ∀ᶠ t in 𝓝[>] x, t ≠ x := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ne_of_gt ht
  obtain ⟨px,hx⟩ := approach p n u co fac tel py nhdsWithin_le_nhds ne
    (good nhdsWithin_le_nhds ne)
  have rn : R.eval x ≠ 0 := by
    obtain ⟨A,B,k⟩ := co
    intro z
    have h := congrArg (eval x) k
    simp [px,z] at h
  refine ⟨px,hx.lt_of_ne ?_⟩
  intro h
  have qx := (mul_eq_zero.mp h.symm).resolve_right rn
  rw [q,eval_mul,eval_C,eval_sub,eval_X,eval_C] at qx
  have xb := sub_eq_zero.mp ((mul_eq_zero.mp qx).resolve_left an)
  subst b
  obtain ⟨l,nl,lim,nt,neg⟩ := side (c := x) (neg_ne_zero.mpr an) R.eval R.continuous rn
  obtain ⟨t,ht,gn,en,ep⟩ := (neg.and ((good lim nt).and
    ((regular n lim nt).and ((regular u lim nt).and (regular p lim nt))))).exists
  obtain ⟨un,pn⟩ := ep
  have e := congrArg (eval t) (show _ = _ from tel)
  simp only [eval_mul,eval_pow,eval_sub,eval_comp,eval_add] at e
  have h' := (scalar (mul_ne_zero en un) pn gn e).1
  rw [fac,q,eval_mul,eval_mul,eval_C,eval_sub,eval_X,eval_C,eval_pow,
    mul_right_comm] at h'
  rw [neg_mul,neg_mul] at ht
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (neg_pos.mp ht).le (sq_nonneg _))) h'

/-- Finiteness and real surjectivity turn backward closure into forward closure. -/
theorem forward (p : P ≠ 0) (dg : G.natDegree = 3)
    (back : ∀ t : ℝ, P.eval (G.eval t) = 0 ∧ 0 < Q.eval (G.eval t)*R.eval (G.eval t) →
      P.eval t = 0 ∧ 0 < Q.eval t*R.eval t)
    (px : P.eval x = 0 ∧ 0 < Q.eval x*R.eval x) : 0 < Q.eval (G.eval x)*R.eval (G.eval x) := by
  let A := {t : ℝ | P.eval t = 0 ∧ 0 < Q.eval t*R.eval t}
  have _ : Finite A := ((finite_setOfPred_isRoot p).subset
    (show A ⊆ {t | P.IsRoot t} from fun _ h => h.1)).to_subtype
  have pre (y : A) : ∃ t : A, G.eval t.val = y.val := by
    obtain ⟨t,ht⟩ := SqRealCubic.oddRoot (P := G - C y.val) (by rw [natDegree_sub_C,dg]; decide)
    rw [eval_sub,eval_C,sub_eq_zero] at ht
    exact ⟨⟨t,back _ (ht.symm ▸ y.property)⟩,ht⟩
  choose s hs using pre
  have inj : Function.Injective s := by
    intro a b h
    exact Subtype.ext ((hs a).symm.trans ((congrArg (fun t : A => G.eval t.val) h).trans (hs b)))
  obtain ⟨y,hy⟩ := (Finite.surjective_of_injective inj) ⟨x,px⟩
  have g := hs y
  rw [hy] at g
  change G.eval x = y.val at g
  rw [g]
  exact y.property.2

theorem oddPreimage (p : P ≠ 0) (n : N ≠ 0) (u : U ≠ 0) (co : IsCoprime R P)
    (fac : P = Q*S^2) (tel : Equation P R G N U) (pc : P.comp G ≠ 0)
    (dg : G.natDegree = 3) {a b c d : ℝ} (an : a ≠ 0) (q : Q = C a*(X-C b))
    (cn : c ≠ 0) (comp : Q.comp G = C c*(X-C d)*L^2) (cd : IsCoprime (C c*(X-C d)) Q) :
    False := by
  have qz : Q.eval (G.eval d) = 0 := by rw [← eval_comp,comp]; simp
  have py : P.eval (G.eval d) = 0 := by rw [fac,eval_mul,qz,zero_mul]
  have rn : R.eval (G.eval d) ≠ 0 := by
    obtain ⟨A,B,k⟩ := co
    intro z
    have h := congrArg (eval (G.eval d)) k
    simp [py,z] at h
  obtain ⟨l,nl,lim,nt,h⟩ := side (c := d) cn (fun t => R.eval (G.eval t))
    (R.continuous.comp G.continuous) rn
  have pos : ∀ᶠ t in l, 0 < P.eval (G.eval t)*R.eval (G.eval t) := by
    filter_upwards [h,regular pc lim nt] with t ht he
    rw [fac,mul_comp,comp,eval_mul,eval_mul,eval_mul,eval_C,eval_sub,eval_X,eval_C,
      eval_pow,pow_comp,eval_pow,eval_comp] at he
    have nz : L.eval t*S.eval (G.eval t) ≠ 0 := by
      intro e
      apply he
      rw [mul_assoc,← mul_pow,e]; ring
    rw [fac,eval_mul,← eval_comp,comp,eval_mul,eval_mul,eval_C,eval_sub,eval_X,
      eval_C,eval_pow,eval_pow]
    rw [mul_assoc (c*(t-d)),← mul_pow,mul_right_comm]
    exact mul_pos ht (sq_pos_of_ne_zero nz)
  obtain ⟨pd,hd⟩ := approach p n u co fac tel py lim nt pos
  have sp : 0 < Q.eval d*R.eval d := by
    apply hd.lt_of_ne
    intro e
    rcases mul_eq_zero.mp e.symm with h|h
    · obtain ⟨A,B,k⟩ := cd
      have t := congrArg (eval d) k
      simp [h] at t
    obtain ⟨A,B,k⟩ := co
    have t := congrArg (eval d) k
    simp [pd,h] at t
  have bad := forward (Q := Q) (R := R) p dg
    (fun _ e => pull p n u co fac tel pc an q e.1 e.2) ⟨pd,sp⟩
  rw [qz,zero_mul] at bad
  exact lt_irrefl _ bad

open SqBlock

theorem same {G N U Q J P R S L : Poly} (e : Telescope [N,U] R P G 1) (p : P ≠ 0)
    (co : IsCoprime R P) (n : N ≠ 0) (u : U ≠ 0) (dg : G.natDegree = 3)
    (fac : P = Q*S^2) (dq : Q.natDegree = 1) (dj : J.natDegree = 1)
    (cd : IsCoprime J Q) (comp : Q.comp G = J*L^2) : False := by
  obtain ⟨a,b,an,q⟩ := SqFixed.lin dq
  obtain ⟨c,d,cn,j⟩ := SqFixed.lin dj
  let i := algebraMap ℚ ℝ
  have t : (R*P.comp G-R.comp G*P)*(N*U)^2 = P*P.comp G*(N^2+U^2) := by
    simp only [Telescope,Clears,one_pow,C_1,one_mul] at e
    linear_combination e
  have tel := congrArg (Polynomial.map i) t
  have eq := congrArg (Polynomial.map i) comp
  have md : IsCoprime (J.map i) (Q.map i) := cd.map (mapRingHom i)
  rw [j] at eq md
  simp only [Polynomial.map_comp,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_add,
    Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X] at tel eq md
  have pc := Polynomial.map_ne_zero (f := i) (SqCubic.compNZ dg p)
  rw [Polynomial.map_comp] at pc
  exact oddPreimage (Q := Q.map i) (S := S.map i) (a := i a) (b := i b) (c := i c) (d := i d)
    (Polynomial.map_ne_zero p) (Polynomial.map_ne_zero n) (Polynomial.map_ne_zero u)
    (co.map (mapRingHom i)) (by rw [fac,Polynomial.map_mul,Polynomial.map_pow]) tel pc
    (by rw [natDegree_map,dg]) (by rw [← map_zero i]; exact i.injective.ne an)
    (by rw [q,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C])
    (by rw [← map_zero i]; exact i.injective.ne cn) eq md

end
end SqPositive
#print axioms SqPositive.regular
#print axioms SqPositive.side
#print axioms SqPositive.scalar
#print axioms SqPositive.approach
#print axioms SqPositive.pull
#print axioms SqPositive.forward
#print axioms SqPositive.oddPreimage
#print axioms SqPositive.same
