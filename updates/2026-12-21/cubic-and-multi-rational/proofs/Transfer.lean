import Rates
import Cross

/-! From the orbit-point identity to the two-output polynomial telescope. -/
namespace SqTransfer
open Polynomial SqHeight SqHeights SqRates SqOrbit SqCharts SqProjective
noncomputable section

variable {n : ℕ → ℕ} {x z r f : ℕ → ℚ} {A B E J G H R P N U : Poly}

theorem clear (g : Greedy n r) (inj : Function.Injective z)
    (trans : ∀ i, G.eval (z i) = z (i+1))
    (left : ∀ i, N.eval (z i) = (n (2*i):ℚ))
    (right : ∀ i, U.eval (z i) = (n (2*i+1):ℚ))
    (tail : Represents R P z f)
    (tel : ∀ i, f i - f (i+1) = 1/(n (2*i):ℚ)^2 + 1/(n (2*i+1):ℚ)^2) :
    SqBlock.Telescope [N,U] R P G 1 := by
  simp only [SqBlock.Telescope,SqBlock.Clears,one_pow,C_1,one_mul]
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨i,rfl⟩
  simp only [Set.mem_ofPred_eq,eval_sub,eval_mul,eval_pow,eval_comp,trans,left,right,tail.2]
  have a := g.pos (2*i)
  have b := g.pos (2*i+1)
  have h := tel i
  field_simp at h
  linear_combination P.eval (z i)*P.eval (z (i+1))*h

theorem proper (e : SqBlock.Telescope [N,U] R P G 1)
    (p : P ≠ 0) (a : 0 < N.natDegree) (n : N.natDegree < U.natDegree) (g : G.natDegree = 3) :
    deg R P = P.natDegree := by
  apply max_eq_right
  by_contra! lt
  have rn := ne_zero_of_natDegree_gt ((Nat.zero_le _).trans_lt lt)
  have b := SqCubic.compNZ g p
  have o : SqBlock.Ordered [N,U] (U.natDegree+1) := by simp [SqBlock.Ordered]; omega
  have d := (SqBlock.gap e o p b).2
  simp only [one_pow,C_1,one_mul] at d
  have h : (R*P.comp G).natDegree < (R.comp G*P).natDegree := by
    rw [natDegree_mul rn b,natDegree_mul (SqCubic.compNZ g rn) p,natDegree_comp,natDegree_comp,g]
    omega
  rw [natDegree_sub_eq_right_of_natDegree_lt h,natDegree_mul (SqCubic.compNZ g rn) p,
    natDegree_comp,natDegree_comp,g] at d
  omega

/-- If either projective output degree is odd the pair model is impossible.
In the remaining chart the spacing tests and all three degrees are preserved. -/
theorem oddReduction (g : Greedy n r)
    (trans : Represents G H x (fun i => x (i+1)))
    (left : Represents A B x (fun i => (n (2*i):ℚ)))
    (right : Represents E J x (fun i => (n (2*i+1):ℚ)))
    (tail : Represents R P x f)
    (tel : ∀ i, f i - f (i+1) = 1/(n (2*i):ℚ)^2 + 1/(n (2*i+1):ℚ)^2)
    (odd : Odd (deg A B) ∨ Odd (deg E J)) :
    ∃ N U S T D : Poly, SqBlock.Telescope [N,U] S T D 1 ∧ T ≠ 0 ∧ IsCoprime S T ∧
      N.natDegree = deg A B ∧ U.natDegree = deg E J ∧ T.natDegree = deg R P ∧
      D.natDegree = 3 ∧ 0 < N.natDegree ∧ 3*N.natDegree ≤ 2*U.natDegree ∧
      3*U.natDegree ≤ 2*D.natDegree*N.natDegree := by
  have out : SqMulti.Emits x n 2 := by
    intro j hj
    interval_cases j
    · exact ⟨A,B,left⟩
    · exact ⟨E,J,right⟩
  have a : Represents A B x (fun i => ((n (2*i):ℤ):ℚ)) := by simpa using left
  have b : Represents E J x (fun i => ((n (2*i+1):ℤ):ℚ)) := by simpa using right
  have mod : PolynomialModel x := by
    rcases SqMulti.models g (by decide) trans out with m|⟨Q,_,_,_,_,_,all⟩
    · exact m
    obtain ⟨i,_,_,hi,_⟩ := all A B _ a
    obtain ⟨j,_,_,hj,_⟩ := all E J _ b
    rcases odd with ⟨k,hk⟩|⟨k,hk⟩ <;> omega
  obtain ⟨z,ch,inj,⟨D,step⟩,all⟩ := mod
  obtain ⟨N,hN⟩ := all A B _ a
  obtain ⟨U,hU⟩ := all E J _ b
  simp only [Int.cast_natCast] at hN hU
  obtain ⟨S,T,t⟩ := changeTail ch tail
  have p : T ≠ 0 := fun e => regular t 0 (by simp [e])
  have phase : Function.Injective (fun i => (n (2*i):ℚ)) :=
    SqMulti.phase g (by decide : 0 < 2) 0
  have ix := injective left phase
  have de := sameDegree ch ix left hN
  have du := sameDegree ch ix right hU
  have pos : 0 < N.natDegree := de.symm ▸ SqMulti.nonconstant left phase
  have e := clear g inj step hN hU t tel
  have first := phaseSpacing g inj (fun i => 2*i) (polyRate hN) (polyRate hU)
  have next : Rate z (fun i => (n (2*i+1+1):ℚ)) (D.natDegree*N.natDegree) := by
    have k := (polyRate step).comp (polyRate (x := fun i => z (i+1))
      (y := fun i => (n (2*i+1+1):ℚ)) (A := N) (fun i => by
        rw [hN,show 2*(i+1) = 2*i+1+1 by omega]))
    exact k
  have last := phaseSpacing g inj (fun i => 2*i+1) (polyRate hU) next
  rw [← Nat.mul_assoc] at last
  have dg := (SqBlock.two e p t.1 pos first last).1
  have rate := (chartRate ch).comp (ofRep t)
  rw [one_mul,proper e p pos (by omega) dg] at rate
  exact ⟨N,U,S,T,D,e,p,t.1,de,du,rate.unique ix (ofRep tail),dg,pos,first,last⟩

theorem oddDegrees (g : Greedy n r)
    (trans : Represents G H x (fun i => x (i+1)))
    (left : Represents A B x (fun i => (n (2*i):ℚ)))
    (right : Represents E J x (fun i => (n (2*i+1):ℚ)))
    (tail : Represents R P x f)
    (tel : ∀ i, f i - f (i+1) = 1/(n (2*i):ℚ)^2 + 1/(n (2*i+1):ℚ)^2)
    (odd : Odd (deg A B) ∨ Odd (deg E J)) :
    2 ≤ deg A B ∧ deg E J ≤ 2*deg A B ∧ 2*deg A B ≤ deg R P ∧
      deg R P < deg A B + deg E J ∧
      (Odd (deg R P) → deg R P+2 < deg A B+deg E J) ∧
      (deg A B = 2 → deg E J = 4) ∧
      (deg A B = 3 → deg E J = 6 ∧ deg R P = 8) := by
  obtain ⟨N,U,S,T,D,e,p,co,dn,du,dt,_,pos,first,last⟩ :=
    oddReduction g trans left right tail tel odd
  rw [← dn,← du] at odd
  rw [← dn,← du,← dt]
  obtain ⟨_,ub,lo,_⟩ := SqBlock.two e p co pos first last
  obtain ⟨lt,adj,three⟩ := SqCross.oddOutput e p co pos first last odd
  have one : N.natDegree ≠ 1 := fun h => SqBlock.noLinear e p co h first last
  have twoThree := SqAdjacent.noTwoThree e p co
  exact ⟨by omega,ub,lo,lt,adj,fun h => by
    have t : U.natDegree ≠ 3 := fun u => twoThree h u last
    omega,three⟩

end
end SqTransfer
#print axioms SqTransfer.clear
#print axioms SqTransfer.proper
#print axioms SqTransfer.oddReduction
#print axioms SqTransfer.oddDegrees
