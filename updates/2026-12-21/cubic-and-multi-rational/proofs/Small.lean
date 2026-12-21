import Exceptional
import Cross
import Budget
import Transfer

/-! Combined degree exclusions in the first four output degrees. -/
namespace SqSmall
open Polynomial SqBlock
noncomputable section

def Candidates (a b f : ℕ) : Prop :=
  (a = 2 ∧ b = 4 ∧ f = 6) ∨
  (a = 3 ∧ b = 6 ∧ f = 8) ∨
  (a = 4 ∧ ((b = 6 ∨ b = 7) ∧ (f = 8 ∨ f = 10) ∨ b = 8 ∧ (f = 9 ∨ f = 10)))

theorem small {N U R P G : Poly} (e : Telescope [N,U] R P G 1) (p : P ≠ 0)
    (co : IsCoprime R P) (n : 0 < N.natDegree)
    (first : 3*N.natDegree ≤ 2*U.natDegree)
    (last : 3*U.natDegree ≤ 2*G.natDegree*N.natDegree)
    (sm : N.natDegree ≤ 4) : G.natDegree = 3 ∧ Candidates N.natDegree U.natDegree P.natDegree := by
  obtain ⟨g,ub,lo,hi,_,strict⟩ := two e p co n first last
  have nn := ne_zero_of_natDegree_gt n
  have un := ne_zero_of_natDegree_gt (by omega : 0 < U.natDegree)
  have one : N.natDegree ≠ 1 := fun h => noLinear e p co h first last
  have two : N.natDegree = 2 → U.natDegree ≠ 3 := fun h k => SqAdjacent.noTwoThree e p co h k last
  have three : N.natDegree = 3 → U.natDegree = 6 ∧ P.natDegree = 8 := fun h =>
    (SqCross.oddOutput e p co n first last (Or.inl ⟨1,by omega⟩)).2.2 h
  have top (k : ℕ) (h : P.natDegree = 2*k+1) : P.natDegree+2 < N.natDegree+U.natDegree :=
    lt_of_not_ge (fun he => SqOdd.noOddTop e p co nn un g he ⟨k,h⟩)
  have mx := SqExceptional.maximalMod e p co nn un g
  have := top 2
  have := top 4
  have := top 5
  exact ⟨g,by unfold Candidates; omega⟩

open SqHeight SqProjective SqHeights

theorem rational {x r f : ℕ → ℚ} {n : ℕ → ℕ} {G H A B E J R P : SqBlock.Poly}
    (g : Greedy n r) (trans : Represents G H x (fun i => x (i+1)))
    (left : Represents A B x (fun i => (n (2*i):ℚ)))
    (right : Represents E J x (fun i => (n (2*i+1):ℚ)))
    (tail : Represents R P x f)
    (tel : ∀ i, f i - f (i+1) = 1/(n (2*i):ℚ)^2 + 1/(n (2*i+1):ℚ)^2) :
    deg G H = 3 ∧ 2 ≤ deg A B ∧
    (deg A B = 2 → deg E J = 4) ∧
    (deg A B = 3 → deg E J = 6 ∧ deg R P = 8) ∧
    (deg A B = 4 → deg E J = 7 → deg R P = 8 ∨ deg R P = 10) := by
  obtain ⟨dg,first,ub,lo,hi⟩ := SqBudget.two g trans left right tail tel
  have pos := SqMulti.nonconstant left (SqMulti.phase g (by decide : 0 < 2) 0)
  have h := SqTransfer.oddDegrees g trans left right tail tel
  have one : deg A B ≠ 1 := by
    intro t
    have := (h (Or.inl ⟨0,by omega⟩)).1
    omega
  refine ⟨dg,by omega,?_,?_,?_⟩
  · intro a
    by_cases b : deg E J = 3
    · exact (h (Or.inr ⟨1,by omega⟩)).2.2.2.2.2.1 a
    omega
  · intro a
    exact (h (Or.inl ⟨1,by omega⟩)).2.2.2.2.2.2 a
  intro a b
  obtain ⟨_,_,_,lt,odd,_⟩ := h (Or.inr ⟨3,by omega⟩)
  have ne : deg R P ≠ 9 := by intro t; have := odd ⟨4,by omega⟩; omega
  omega

end
end SqSmall
#print axioms SqSmall.small
#print axioms SqSmall.rational
