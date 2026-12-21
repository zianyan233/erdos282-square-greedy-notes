import Split
import Rates

/-! Passage from a whole block on the rational orbit to a polynomial identity. -/
namespace SqReduction
open Polynomial SqHeight SqOrbit SqHeights SqRates SqProjective SqCharts SqBlock
noncomputable section

variable {x z f r : ℕ → ℚ} {n : ℕ → ℕ} {h : ℕ} {G H A B P R D : SqBlock.Poly}

theorem clear (inj : Function.Injective z) (L : List SqBlock.Poly)
    (non : ∀ N ∈ L, ∀ i, N.eval (z i) ≠ 0)
    (endp : ∀ i, A.eval (z i) = f i * B.eval (z i))
    (start : ∀ i, R.eval (z i) =
      (f i + (L.map (fun N => 1/N.eval (z i)^2)).sum) * P.eval (z i)) :
    Clears L R P A B := by
  induction L generalizing R P with
  | nil =>
    simp only [List.map_nil,List.sum_nil,add_zero] at start
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨i,rfl⟩
    rw [Set.mem_ofPred_eq,eval_mul,eval_mul,start,endp]
    ring
  | cons N L ih =>
    apply ih (fun V hv => non V (by simp [hv]))
    intro i
    have nz := non N (by simp) i
    rw [eval_sub,eval_mul,eval_mul,eval_pow,start,List.map_cons,List.sum_cons]
    field_simp
    ring

theorem transition (ch : Chart x z) (ix : Function.Injective x)
    (tr : Represents G H x (fun i => x (i+1)))
    (step : ∀ i, D.eval (z i) = z (i+1)) : D.natDegree = deg G H := by
  have ch' : Chart (fun i => x (i+1)) (fun i => z (i+1)) := by
    rcases ch with rfl|⟨a,av,e⟩
    · exact Or.inl rfl
    exact Or.inr ⟨a,fun i => av _,fun i => e _⟩
  have s := (chartRate ch).comp (polyRate step)
  have t := (ofRep tr).comp (chartRate ch')
  rw [one_mul] at s
  rw [mul_one] at t
  exact s.unique ix t

def PolynomialBlock (x f : ℕ → ℚ) (n : ℕ → ℕ) (h d e : ℕ) : Prop :=
  ∃ (z : ℕ → ℚ) (D T S : SqBlock.Poly) (N : Fin h → SqBlock.Poly),
    Chart x z ∧ Function.Injective z ∧ D.natDegree = d ∧ (∀ i, D.eval (z i) = z (i+1)) ∧
    Represents T S z f ∧ S ≠ 0 ∧ deg T S = e ∧
    (∀ j : Fin h, (∀ i, (N j).eval (z i) = (n (h*i+j):ℚ)) ∧
      (∀ A B, Represents A B x (fun i => (n (h*i+j):ℚ)) → (N j).natDegree = deg A B)) ∧
    Telescope (List.ofFn N) T S D 1

theorem polynomial (g : Greedy n r) (hp : 0 < h)
    (trans : Represents G H x (fun i => x (i+1))) (out : SqMulti.Emits x n h)
    (tail : Represents R P x f)
    (tel : ∀ i, f i - f (i+1) = ∑ j ∈ Finset.range h, 1/(n (h*i+j):ℚ)^2)
    (m : PolynomialModel x) :
    PolynomialBlock x f n h (deg G H) (deg R P) := by
  obtain ⟨z,ch,inj,⟨D,step⟩,all⟩ := m
  obtain ⟨A,B,ab⟩ := out 0 hp
  have ix := injective ab (SqMulti.phase g hp 0)
  have emit (j : Fin h) : ∃ V : SqBlock.Poly, ∀ i, V.eval (z i) = (n (h*i+j):ℚ) := by
    obtain ⟨M,L,o⟩ := out j j.isLt
    have rep : Represents M L x (fun i => ((n (h*i+j):ℤ):ℚ)) := by simpa using o
    simpa [On] using all M L _ rep
  choose N hn using emit
  obtain ⟨T,S,t⟩ := changeTail ch tail
  have e := (chartRate ch).comp (ofRep t)
  rw [one_mul] at e
  refine ⟨z,D,T,S,N,ch,inj,transition ch ix trans step,step,t,?_,e.unique ix (ofRep tail),
    fun j => ⟨hn j,fun _ _ rj => sameDegree ch ix rj (hn j)⟩,?_⟩
  · exact fun s => regular t 0 (by simp [s])
  unfold Telescope
  rw [one_pow,C_1,one_mul]
  apply clear (f := fun i => f (i+1)) inj
  · intro V v i
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp v
    rw [hn]
    exact_mod_cast (g.pos _).ne'
  · intro i
    rw [eval_comp,eval_comp,step,t.2]
  intro i
  rw [List.map_ofFn,List.sum_ofFn,t.2]
  have sum : (∑ j : Fin h, 1/(N j).eval (z i)^2) = ∑ j ∈ Finset.range h, 1/(n (h*i+j):ℚ)^2 := by
    simp only [hn]
    exact Fin.sum_univ_eq_sum_range (fun j => 1/(n (h*i+j):ℚ)^2) h
  apply congrArg (fun v => v * S.eval (z i))
  exact (sub_eq_iff_eq_add'.mp (tel i)).trans (congrArg (f (i+1)+·) sum.symm)

/-- Simultaneous reduction including the telescope itself and all projective degrees. -/
theorem classification (g : Greedy n r) (hp : 0 < h)
    (trans : Represents G H x (fun i => x (i+1))) (out : SqMulti.Emits x n h)
    (tail : Represents R P x f)
    (tel : ∀ i, f i - f (i+1) = ∑ j ∈ Finset.range h, 1/(n (h*i+j):ℚ)^2) :
    3^h ≤ deg G H * 2^h ∧ deg G H < 2^h ∧
      (PolynomialBlock x f n h (deg G H) (deg R P) ∨ SqSplit.RealPair x G H) := by
  obtain ⟨lo,hi,m⟩ := SqSplit.telescope g hp trans out tail tel
  exact ⟨lo,hi,m.imp_left (polynomial g hp trans out tail tel)⟩

end
end SqReduction
#print axioms SqReduction.clear
#print axioms SqReduction.transition
#print axioms SqReduction.polynomial
#print axioms SqReduction.classification
