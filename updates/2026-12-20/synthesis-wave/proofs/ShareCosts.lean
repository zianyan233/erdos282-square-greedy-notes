import BlockNorm

/-!
# Squared moduli for primes occurring on two or three roots

Deterministic inequalities used in the weighted ordering proof. The
incidence weights are logarithms. At a single vertex we can save twice
the incoming weight, capped by the remaining outgoing weight.
-/

namespace OMA.ShareCosts

def gain (i j : ℝ) := min (2*i) j

/-- For an edge of weight w and other incident weight z, either recover
the edge by divisors, or use the two-variable count after giving w. -/
theorem block {w z : ℝ} (hz : 0 ≤ z)
    (h : 7*z ≤ 33*w) : 7/20*(w+z) ≤ max w (gain w z) := by
  unfold gain
  rcases le_total z w with h'|h'
  · exact le_max_of_le_left (by linarith)
  exact le_max_of_le_right (le_min (by linarith) (by linarith))

/-- In the remaining graph no edge is large at both endpoints. The
larger endpoint has room for a greedy choice of leaves. -/
theorem light {w a b : ℝ} (hw : 0 < w) (h : 33*w < 7*(a+b-2*w)) :
    (a < 3*w → 3*w < b) ∧ (a < 2*w → w < 7/33*b) ∧
    (3*a < 4*w → w < 21/113*b) := by
  exact ⟨by intro; linarith, by intro; linarith, by intro; linarith⟩

theorem star {s d e : ℝ} (hd : 0 ≤ d) (hl : 7/33*d ≤ s)
    (hu : s ≤ 14/33*d) (he : e ≤ s) :
    7/20*(d+e) ≤ gain s (d-s) := by
  exact le_min (by linarith) (by linarith)

theorem smallStar {s d e : ℝ} (hd : 0 ≤ d) (hl : 21/113*d ≤ s)
    (hu : s ≤ 42/113*d) (he : e ≤ s/3) :
    7/20*(d+e) ≤ gain s (d-s) := by
  exact le_min (by linarith) (by linarith)

/-- Total incoming weight t for edges dominant at the opposite end,
including the very dominant subcollection of weight u. -/
theorem premium {t u d : ℝ} (hd : 0 ≤ d)
    (ht : t ≤ 7/33*d) (hu : u ≤ 21/113*d) :
    t/10 + u/20 ≤ d/30 := by linarith

/-- With incident weight normalized to one, a means the weight before
the vertex. Moving mass to the larger of two neighbors lowers the sum
of the scores in the two orders interchanging these neighbors. -/
def f (a : ℝ) := gain a (1-a)

theorem spread {a b t : ℝ} (hab : a ≤ b) (ht : 0 ≤ t) :
    f (a-t) + f (b+t) ≤ f a + f b := by
  unfold f gain
  have l := min_le_left (2*(a-t)) (1-(a-t))
  have r := min_le_right (2*(b+t)) (1-(b+t))
  have l' := min_le_right (2*(a-t)) (1-(a-t))
  have r' := min_le_left (2*(b+t)) (1-(b+t))
  rcases le_total (2*a) (1-a) with ha|ha <;>
    rcases le_total (2*b) (1-b) with hb|hb
  · rw [min_eq_left ha,min_eq_left hb]; linarith
  · rw [min_eq_left ha,min_eq_right hb]; linarith
  · rw [min_eq_right ha,min_eq_left hb]; linarith
  · rw [min_eq_right ha,min_eq_right hb]; linarith

/-- Average over the six permutations of the vertex and two neighbors. -/
noncomputable def two (t : ℝ) := (f t + f (1-t))/6

/-- Average over the 24 permutations with three neighbors. -/
noncomputable def three (a b c : ℝ) :=
  (f a + f (1-a) + f b + f (1-b) + f c + f (1-c))/12

theorem short {t : ℝ} (_ht : 0 ≤ t) (hu : t ≤ 1/3) :
    f t + f (1-t) = 3*t := by
  unfold f gain
  rw [min_eq_left (show 2*t ≤ 1-t by linarith),
    min_eq_right (show 1-(1-t) ≤ 2*(1-t) by linarith)]
  ring

theorem middle {t : ℝ} (ht : 1/3 ≤ t) (hu : t ≤ 2/3) :
    f t + f (1-t) = 1 := by
  unfold f gain
  rw [min_eq_right (show 1-t ≤ 2*t by linarith),
    min_eq_right (show 1-(1-t) ≤ 2*(1-t) by linarith)]
  ring

theorem threeScore {a b t : ℝ} (ha : 1/3 ≤ a) (ha' : a ≤ 1/2)
    (hb : 1/3 ≤ b) (hb' : b ≤ 1/2) (ht : 0 ≤ t) (ht' : t ≤ 1/3) :
    three a b t = 1/6+t/4 := by
  unfold three
  linarith only [middle ha (show a ≤ 2/3 by linarith),
    middle hb (show b ≤ 2/3 by linarith), short ht ht']

/-- No neighbor of weight greater than a third. -/
theorem balanced : 1/5+1/30 ≤ three (1/3) (1/3) (1/3) := by
  norm_num [three,f,gain,min_def]

/-- Exactly one weight between a third and a half. -/
theorem oneLarge {x : ℝ} (h : 1/3 ≤ x) (h' : x ≤ 1/2) :
    3/20*x+1/5*(1-x)+1/30 ≤ three x (1/3) (2/3-x) := by
  rw [threeScore h h' (le_refl _) (by norm_num) (by linarith) (by linarith)]
  linarith

/-- Two weights between a third and a half. -/
theorem twoLarge {a b t : ℝ} (ha : 1/3 ≤ a) (ha' : a ≤ 1/2)
    (hb : 1/3 ≤ b) (hb' : b ≤ 1/2) (ht : 0 ≤ t) (ht' : t ≤ 1/3) :
    3/20*(1-t)+7/20*t ≤ three a b t := by
  rw [threeScore ha ha' hb hb' ht ht']
  linarith

/-- t is the total normalized weight outside the unique dominant edge. -/
theorem dominant {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    (t ≤ 1/4 → 7/20*t ≤ two t) ∧
    (1/4 ≤ t → (1-t)/20 + min (7/20*t) (t/5+1/30) ≤ two t) := by
  unfold two
  constructor
  · intro h
    rw [short ht (by linarith)]
    linarith
  intro h
  rcases le_total t (1/3) with h₁|h₁
  · rw [short ht h₁]
    linarith [min_le_left (7/20*t) (t/5+1/30)]
  rw [middle h₁ (by linarith)]
  linarith [min_le_right (7/20*t) (t/5+1/30)]

/-- Pair an order with its reversal when counting triple labels. -/
theorem reverse {i j d : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hd : i+j ≤ d) :
    3*i*j ≤ d*(gain i j + gain j i) := by
  unfold gain
  have hd' : 0 ≤ d := by linarith
  rcases le_total (2*i) j with h|h
  · rw [min_eq_left h, min_eq_right (show i ≤ 2*j by linarith)]
    nlinarith
  rcases le_total (2*j) i with h'|h'
  · rw [min_eq_right h, min_eq_left h']
    nlinarith
  rw [min_eq_right h, min_eq_right h']
  nlinarith [sq_nonneg (i-j)]

/-- If a heaviest vertex has no partner with one third of its degree,
at least a third of its incident weight avoids both other vertices. -/
theorem disjointMass {d a b : ℝ} (ha : 3*a ≤ d) (hb : 3*b ≤ d) :
    d/3 ≤ d-a-b := by linarith

/-- Deleting two vertices with codegree e removes weight at most 5e. -/
theorem matching {a b e : ℝ} (ha : a ≤ 3*e) (hb : b ≤ 3*e) :
    a+b-e ≤ 5*e := by linarith

/-- Combine disjoint-neighbor orders with the reduction to a pair graph. -/
theorem triples {g b s : ℝ} (hg : 7/20*(g/5/4) ≤ s) (hb : b/60 ≤ s) :
    7/820*(g+b) ≤ s := by linarith

/-- Logs of the powerful, two-root, three-root, and higher parts are
w,t,v,r. P is the log of the exterior product with multiplicity. -/
theorem price {w t v r P : ℝ} (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hp : 2*w+2*t+3*v+4*r ≤ P) :
    w/2+t+v+r-max (7/20*t) (7/820*v) ≤ 833/2500*P := by
  linarith [le_max_left (7/20*t) (7/820*v),le_max_right (7/20*t) (7/820*v)]

end OMA.ShareCosts
