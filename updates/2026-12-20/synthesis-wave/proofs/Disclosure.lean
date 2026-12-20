import TerminalLCM

/-!
# Disclosing earlier inert factors in the four-root count

These are the congruence cancellation and real inequalities of DISCLOSURE.md.
The asymptotic counting argument is separate from these finite implications.
-/

namespace OMA.Disclosure

open OMA.TerminalLCM

/-- Cancellation in the modulus for the unknown V. A known root sharing
the top level with d is harmless when the prime is inert. -/
theorem restore {ι : Type*} {s : Finset ι} {n : ι → ℕ} {R L A V W : ℕ}
    (hL : L ≠ 0) (hmin : s.lcm n = L) (hr : R ∣ L)
    (hc : ∀ p : ℕ, p.Prime → p ∣ R →
      (maxima s n L p).card ≤ 1 ∨ (p % 4 = 3 ∧ (maxima s n L p).card ≤ 2))
    (ha : A = ∑ i ∈ s, (L / n i)^2)
    (he : A * V^2 ≡ A * W^2 [MOD R^2]) : V^2 ≡ W^2 [MOD R^2] := by
  have hcop : R.Coprime A := by
    apply Nat.coprime_of_dvd
    intro p hp hd hz
    rw [ha] at hz
    have h := maxima_many hp hL hmin (hd.trans hr) hz
    rcases hc p hp hd with h1 | ⟨h3,h2⟩
    · exact (by omega)
    · have := h.2 h3
      omega
  exact Nat.ModEq.cancel_left_of_coprime (hcop.pow_left 2).gcd_eq_one he

/-- The final parameter inequality comes from the fourth earlier group. -/
theorem phase {x : ℝ} (hx' : x < 177147/41336) :
    ∃ a : ℝ, 16*x/81 < a ∧ a < 17/20 ∧
      16*a/81 < 3*((7-6*a-2*(4*x/9-1))/2) := by
  have h : 16*x/81 < min (17/20) ((21/2-3*(4*x/9-1))*81/745) := by
    apply lt_min <;> linarith
  obtain ⟨a,ha,hb⟩ := exists_between h
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hb
  exact ⟨a,ha,h₁,by linarith⟩

/-- If neither direct saving works, every group from the fourth on fits
the partial disclosure estimate after any unsuccessful full disclosures. -/
theorem margins {a b w y e U L V : ℝ}
    (ha : 0 < a) (ha' : a < 17/20) (hb : b < 91/100) (hw : 0 ≤ w)
    (hp : 16*a/81 < 3*((7-6*a-2*b)/2))
    (hu : U = 2-a-b+w) (hl : L = (b+y+2*e+w-a-1)/2) (hv : V = 3*U-2*L)
    (hy : U ≤ y) (hc : 2 ≤ 5*a-b-y-2*e+w) :
    0 < U ∧ 0 < U-L ∧ 8*a/27 < V ∧ L+16*a/81 < V ∧
      0 < 4-2*b-2*e-2*(4*a/9) := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- X pays for the full groups, E measures the additional modulus
recovered when these groups are known. -/
theorem whole {a b w y e X E U L : ℝ}
    (hu : U = 2-a-b+w) (hl : L = (b+y+2*e+w-a-1)/2)
    (hX : X < U) (hE : L < X+E) :
    a+b-w+X+max (1+y-2*(a-w-e+E)-3*X) 0 < 2 := by
  rcases le_total (1+y-2*(a-w-e+E)-3*X) 0 with h|h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

/-- Room in the modulus for a partially revealed group. The ideal
disclosed weight U-X can be decreased slightly by strictness. -/
theorem partial_room {a b w y e X E g U L V : ℝ}
    (hu : U = 2-a-b+w) (hl : L = (b+y+2*e+w-a-1)/2) (hv : V = 3*U-2*L)
    (hX : 0 ≤ X) (hE : 0 ≤ E) (hg : g ≤ 4*a/9) (h : X+g < V+2*E)
    (hm : 0 < 4-2*b-2*e-2*(4*a/9)) :
    0 < 2*(a-w-e+E)+3*X-2*(g-(U-X))-max (1+y-g-2*(U-X)) 0 := by
  rcases le_total (1+y-g-2*(U-X)) 0 with ht|ht
  · rw [max_eq_right ht]
    linarith
  · rw [max_eq_left ht]
    linarith

/-- Group one has a single distinguished inert prime. Its weight f
is excluded from the list of groups to be revealed. Group two has
weights g and d. Group three has weights h and c. K,E denote the
total weights of all groups from the third on.

The three options are to use groups two and three before the small
groups, to omit group three, or to use group two last. -/
theorem route {a b w y e U L V f g d h c K E : ℝ}
    (ha : 0 < a) (ha' : a < 17/20) (hb : b < 91/100) (hw : 0 ≤ w)
    (hp : 16*a/81 < 3*((7-6*a-2*b)/2))
    (hu : U = 2-a-b+w) (hl : L = (b+y+2*e+w-a-1)/2) (hv : V = 3*U-2*L)
    (hy : U ≤ y) (hc : 2 ≤ 5*a-b-y-2*e+w)
    (hf : f ≤ 2*a/3) (hg : g+d ≤ 4*a/9) (hh : h+c ≤ 8*a/27)
    (he : e = d+E) (hy' : y = f+g+K) (hk : h ≤ K) :
    L < g+d+K+E ∧
      (g+h < V ∨
      (g < V ∧ L < g+d+K+E-(h+c)) ∨
      (L < K+E ∨ K+g < V+2*E)) := by
  have hm := margins ha ha' hb hw hp hu hl hv hy hc
  constructor
  · linarith
  by_cases h1 : g+h < V
  · exact Or.inl h1
  right
  by_cases h2 : g < V
  · left
    exact ⟨h2,by linarith [hm.2.1]⟩
  right
  by_cases h3 : L < K+E
  · exact Or.inl h3
  right
  have h4 : K ≤ 6*a+4*b-10+2*a/3+2*(4*a/9) := by linarith
  linarith

end OMA.Disclosure
