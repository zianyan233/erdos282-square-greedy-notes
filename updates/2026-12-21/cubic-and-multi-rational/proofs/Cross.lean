import MaximalReal
import Odd
import ThreeFive

/-! Consequences on the two top faces. -/
namespace SqCross
open Polynomial SqBlock SqMaximalReal SqOdd
noncomputable section

variable {N U R P G : Poly}

/-- Unlike the minimum-degree calculation alone, this covers every possible
transition degree and every denominator degree for the pair (3,5). -/
theorem noThreeFive (e : Telescope [N,U] R P G 1) (p : P ≠ 0)
    (co : IsCoprime R P) (n : N.natDegree = 3) (u : U.natDegree = 5)
    (last : 3*U.natDegree ≤ 2*G.natDegree*N.natDegree) : False := by
  obtain ⟨g,_,lo,hi,_⟩ := two e p co (by omega) (by omega) last
  have nn := ne_zero_of_natDegree_gt (by omega : 0 < N.natDegree)
  have un := ne_zero_of_natDegree_gt (by omega : 0 < U.natDegree)
  rcases lt_trichotomy P.natDegree 7 with l|l|l
  · exact SqThreeFive.noThreeFive e p co n u g (by omega)
  · exact noOddAdjacent e p co nn un g (by omega) ⟨3,by omega⟩
  obtain ⟨m,hm⟩ := (maximalEven e p co nn un g (by omega)).1
  omega

theorem oddOutput (e : Telescope [N,U] R P G 1) (p : P ≠ 0)
    (co : IsCoprime R P) (n : 0 < N.natDegree)
    (first : 3*N.natDegree ≤ 2*U.natDegree)
    (last : 3*U.natDegree ≤ 2*G.natDegree*N.natDegree)
    (odd : Odd N.natDegree ∨ Odd U.natDegree) :
    P.natDegree < N.natDegree + U.natDegree ∧
    (Odd P.natDegree → P.natDegree+2 < N.natDegree+U.natDegree) ∧
    (N.natDegree = 3 → U.natDegree = 6 ∧ P.natDegree = 8) := by
  obtain ⟨g,ub,lo,hi,_,strict⟩ := two e p co n first last
  have nn := ne_zero_of_natDegree_gt n
  have un := ne_zero_of_natDegree_gt (by omega : 0 < U.natDegree)
  have h : P.natDegree < N.natDegree + U.natDegree := by
    apply hi.lt_of_ne
    intro eq
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩,_⟩ := maximalEven e p co nn un g eq
    rcases odd with ⟨k,hk⟩|⟨k,hk⟩ <;> omega
  have top (od : Odd P.natDegree) : P.natDegree+2 < N.natDegree+U.natDegree :=
    lt_of_not_ge (fun he => noOddTop e p co nn un g he od)
  refine ⟨h,top,?_⟩
  intro nd
  have five : U.natDegree ≠ 5 := fun u => noThreeFive e p co nd u last
  have := strict (by omega)
  have seven : P.natDegree ≠ 7 := by
    intro j
    have := top ⟨3,by omega⟩
    omega
  omega

end
end SqCross
#print axioms SqCross.noThreeFive
#print axioms SqCross.oddOutput
