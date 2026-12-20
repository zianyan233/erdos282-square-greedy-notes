import Disclosure

/-! # One large marked prime on the third earlier root

Finite inequalities in the refined four-root counting argument. All
variables are logarithmic weights. The analytic construction is separate.
-/

namespace OMA.BurnRoute

/-- Place a distinguished atom of weight r on group three. -/
theorem phase {x : ℝ} (lo : 429/100 ≤ x) (hi : x < 24057/5600) :
    ∃ a r : ℝ, 16*x/81 < a ∧ a < 84858/100000 ∧ 4*x/9-1 < 9093/10000 ∧
      23/100 < r ∧ r < 8*a/27 ∧ r < 2-a-(4*x/9-1) ∧
      4*a/9 < r+3*((7-6*a-2*(4*x/9-1))/2) := by
  have hs : 16*x/81 < min (84858/100000) ((25/2-4*(4*x/9-1))*9/94) := by
    apply lt_min <;> linarith
  obtain ⟨a,h₁,h₂⟩ := exists_between hs
  obtain ⟨ha,hb⟩ := lt_min_iff.mp h₂
  have ht : max (23/100) (4*a/9-3*((7-6*a-2*(4*x/9-1))/2)) < 2-a-(4*x/9-1) := by
    apply max_lt <;> linarith
  obtain ⟨r,h₃,h₄⟩ := exists_between ht
  obtain ⟨hr,ht'⟩ := max_lt_iff.mp h₃
  exact ⟨a,r,h₁,ha,by linarith,hr,by linarith,h₄,by linarith⟩

/-- Groups beyond the fourth fit in any unfinished order. -/
theorem margins {a b w y e U L V : ℝ}
    (ha : 0 < a) (ha' : a < 84858/100000) (hb : b < 9093/10000) (hw : 0 ≤ w)
    (hu : U = 2-a-b+w) (hl : L = (b+y+2*e+w-a-1)/2) (hv : V = 3*U-2*L)
    (hy : U ≤ y) (hc : 2 ≤ 5*a-b-y-2*e+w) :
    0 < U ∧ 0 < U-L ∧ (7-6*a-2*b)/2 ≤ U-L ∧ 8*a/27 < V ∧
    L+32*a/243 < V ∧ 0 < 4-2*b-2*e-2*(4*a/9) := by
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- Group two has weights g,d, three has h,c, four has i,j.
K,E are the totals starting at group three. In any order using
group three we may take it first, allowing its large mark to fit. -/
theorem order {a b w y e U L V f g d h c i j K E r : ℝ}
    (ha : 0 < a) (ha' : a < 84858/100000) (hb : b < 9093/10000) (hw : 0 ≤ w)
    (hu : U = 2-a-b+w) (hl : L = (b+y+2*e+w-a-1)/2) (hv : V = 3*U-2*L)
    (hy : U ≤ y) (hc : 2 ≤ 5*a-b-y-2*e+w)
    (hf : f ≤ 2*a/3) (hg : g+d ≤ 4*a/9) (hh : h+c ≤ 8*a/27)
    (hi : i+j ≤ 16*a/81) (hd0 : 0 ≤ d) (hc0 : 0 ≤ c) (hj0 : 0 ≤ j)
    (he : e = d+E) (hy' : y = f+g+K) (hk : h+i ≤ K) (hE : c+j ≤ E)
    (hr : 23/100 < r) (hr' : 4*a/9 < r+3*((7-6*a-2*b)/2))
    (hatom : r ≤ h ∨ h ≤ 8*a/27-r) :
    L < g+d+K+E ∧
    (L < h+c ∨
     (g+h+i < V) ∨
     (g+h < V ∧ L < g+d+K+E-(i+j)) ∨
     (g+i < V ∧ L < g+d+K+E-(h+c)) ∨
     (g < V ∧ L < g+d+K+E-(h+c)-(i+j)) ∨
     (h+i < V ∧ (L < K+E ∨ K+g < V+2*E))) := by
  have hΔ := (margins ha ha' hb hw hu hl hv hy hc).2.2.1
  constructor
  · linarith
  by_cases h3 : L < h+c
  · exact Or.inl h3
  right
  by_cases h2 : g < V
  · by_cases hall : g+h+i < V
    · exact Or.inl hall
    right
    by_cases h23 : g+h < V
    · exact Or.inl ⟨h23,by linarith⟩
    right
    by_cases h24 : g+i < V
    · exact Or.inl ⟨h24,by linarith⟩
    right
    left
    refine ⟨h2,?_⟩
    by_cases hg' : L < g+d
    · -- K+E also includes every later group's contribution.
      linarith
    linarith
  right; right; right; right
  have hsm : h ≤ 8*a/27-r := hatom.resolve_left (by intro hbig; linarith)
  refine ⟨by linarith, ?_⟩
  by_cases hdone : L < K+E
  · exact Or.inl hdone
  right
  have hbnd : K ≤ 6*a+4*b-10+2*a/3+2*(4*a/9) := by linarith
  linarith

end OMA.BurnRoute
