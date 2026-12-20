import Mathlib

/-!
# A local obstruction to consecutive square ratios

There is no need to factor the common square class or enumerate Pell units.
Write the incoming reciprocal as 1/B.  If the next denominator is B c²,
the gap is A² with n = A c.  The greedy rounding at the following step
then determines both the next gap and the next ratio.
-/

namespace SqPell

/-- Strict greedy root for the incoming reciprocal 1/B. -/
def Cut (B n : ℕ) := B < n^2 ∧ n^2 + 1 < B + 2*n

variable {B n m c A k : ℕ}

theorem uniqueRoot (hn : Cut B n) (hm : Cut B m) : n = m := by
  unfold Cut at *
  rcases lt_trichotomy n m with h | h | h
  · nlinarith [Nat.pow_le_pow_left (show n+1 ≤ m by omega) 2,
      Nat.mul_le_mul_left (m+n) (show n+1 ≤ m by omega)]
  · exact h
  · nlinarith [Nat.pow_le_pow_left (show m+1 ≤ n by omega) 2,
      Nat.mul_le_mul_left (n+m) (show m+1 ≤ n by omega)]

/-- The ratio of consecutive denominators determines an integral gap root. -/
theorem extract (hb : 0 < B) (hc : 1 < c) (hn : Cut B n)
    (step : 1/(B:ℚ) - 1/(n:ℚ)^2 = 1/((B:ℚ)*c^2)) :
    ∃ a : ℕ, 0 < a ∧ a < 2*c ∧ n = a*c ∧ B + a^2 = n^2 := by
  have np : 0 < n := by have := hn.1; nlinarith
  have clear : n^2*c^2 = B*c^2 + n^2 := by
    have e : (n:ℚ)^2*c^2 = B*c^2 + (n:ℚ)^2 := by
      field_simp at step
      linarith
    exact_mod_cast e
  have d : c^2 ∣ n^2 := (Nat.dvd_add_right (dvd_mul_left (c^2) B)).mp
    (clear ▸ dvd_mul_left (c^2) (n^2))
  obtain ⟨a, ha⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp d
  have ac : n = a*c := ha.trans (mul_comm _ _)
  have eq : B + a^2 = n^2 := by
    apply Nat.mul_right_cancel (by positivity : 0 < c^2)
    rw [add_mul, ← mul_pow, ← ac, ← clear]
  have ap : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ac; omega)
  refine ⟨a,ap,?_,ac,eq⟩
  apply (Nat.mul_lt_mul_left ap).mp
  nlinarith [hn.2]

/-- The precise rounding rule, including the odd half-integer case. -/
theorem rounding (hc : 1 < c) (hp : 0 < A) (small : A < 2*c)
    (eq : B + A^2 = (A*c)^2) (cut : Cut (B*c^2) m)
    (hk : 2*k ≤ A) (hk' : A ≤ 2*k+1) :
    m + k = A*c^2 := by
  have ac : A ≤ A*c^2 := Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show k ≤ A*c^2 by omega)
  have base : B*c^2 + A*(A*c^2) = (A*c^2)^2 := by
    linear_combination (norm := ring) c^2 * eq
  have eqv : B*c^2 + A*(A*c^2) = (v+k)^2 := by rw [base]; congr 1; omega
  have pos : 0 < v := by omega
  have g : Cut (B*c^2) v := by
    constructor
    · have le := Nat.mul_le_mul_right (A*c^2) hk
      by_cases z : k = 0
      · subst k; nlinarith
      nlinarith [congrArg (fun i => 2*k*i) hv]
    · have bound : (k+1)^2 < A*c^2 := by
        by_cases one : A = 1
        · subst A
          have : k = 0 := by omega
          rw [this]; nlinarith
        exact (Nat.pow_le_pow_left (by omega : k+1 ≤ c) 2).trans_lt
          (by nlinarith [Nat.mul_le_mul_right (c^2) (show 2 ≤ A by omega)])
      nlinarith [Nat.mul_le_mul_right (A*c^2) hk',
        congrArg (fun i => (2*k+1)*i) hv]
  rw [uniqueRoot cut g]; omega

/-- If A = 2k+1, a further square ratio would require a divisor of
k(k+1) with square (2k+1)c²+k². Reducing modulo 2k+1 rules this out. -/
theorem oddGap {d : ℕ} (kc : k < c)
    (sq : d^2 = (2*k+1)*c^2 + k^2) (dv : d ∣ k*(k+1)) : k = 0 := by
  by_contra hk
  let a := 2*k+1
  have big : 1 < a := by unfold a; omega
  obtain ⟨j,hj⟩ := dv
  have lt : (2*j)^2 < a := by
    have cp : 0 < c := by omega
    have ap : 0 < a := by omega
    apply (Nat.mul_lt_mul_right (by positivity : 0 < a*c^2)).mp
    calc
      (2*j)^2 * (a*c^2) ≤ (2*j)^2 * d^2 := Nat.mul_le_mul_left _ (by unfold a; omega)
      _ = (2*k)^2 * (k+1)^2 := by rw [← mul_pow, ← mul_pow]; congr 1; nlinarith
      _ < a^2 * c^2 := mul_lt_mul_of_lt_of_le_of_pos_of_nonneg
        (Nat.pow_lt_pow_left (by unfold a; omega : 2*k < a) (by decide : 2 ≠ 0))
        (Nat.pow_le_pow_left kc 2) (by positivity) (by positivity)
      _ = a * (a*c^2) := by ring
  have md : (↑((2*j)^2 : ℕ) : ZMod a) = ↑(1:ℕ) := by
    have h : (2:ZMod a)*k + 1 = 0 := by
      have ha := ZMod.natCast_self a
      change (↑(2*k+1:ℕ) : ZMod a) = 0 at ha
      push_cast at ha
      exact ha
    have hd := congrArg (Nat.cast : ℕ → ZMod a) sq
    have he := congrArg (Nat.cast : ℕ → ZMod a) hj
    push_cast at hd he ⊢
    rw [h,zero_mul,zero_add] at hd
    have s : (2*(k:ZMod a))^2 = 1 := by
      rw [show 2*(k:ZMod a) = -1 by linear_combination h]; ring
    have t : (2*((k:ZMod a)+1))^2 = 1 := by
      rw [show 2*((k:ZMod a)+1) = 1 by linear_combination h]; ring
    calc
      (2*(j:ZMod a))^2 = (2*j)^2*(2*k)^2 := by rw [s, mul_one]
      _ = (2*(k:ZMod a))^2*(2*(k+1))^2 := by
        linear_combination -16 * (d*j + (k:ZMod a)*(k+1)) * he - 16 * (j:ZMod a)^2 * hd
      _ = 1 := by rw [s, t, one_mul]
  have e := ((ZMod.natCast_eq_natCast_iff _ _ _).mp md).eq_of_lt_of_lt lt big
  rw [mul_pow] at e
  omega

/-- The complete transition law. Either halve A, or repeat c once at A=1. -/
theorem jump {a d : ℕ} (hc : 1 < c) (hp : 0 < A) (small : A < 2*c)
    (eq : B + A^2 = (A*c)^2) (cut : Cut (B*c^2) m)
    (ha : 0 < a) (root : m = a*d) (gap : B*c^2 + a^2 = m^2) :
    (A = 2*a ∧ d+1 = 2*c^2) ∨ (A = 1 ∧ a = c ∧ d = c) := by
  have base : B*c^2 + A*(A*c^2) = (A*c^2)^2 := by
    linear_combination (norm := ring) c^2 * eq
  rcases Nat.even_or_odd A with ⟨k,hk⟩ | ⟨k,hk⟩
  · have r := rounding hc hp small eq cut (k := k) (by omega) (by omega)
    have same : a = k := by
      have e : a^2 = k^2 := by
        rw [← r, show A = 2*k by omega] at base
        nlinarith
      rw [sq, sq] at e
      exact Nat.mul_self_inj.mp e
    subst k
    left
    refine ⟨by omega, (Nat.eq_of_mul_eq_mul_left ha ?_)⟩
    rw [show A = 2*a by omega] at r
    nlinarith
  · have r := rounding hc hp small eq cut (k := k) (by omega) (by omega)
    have sq : a^2 = (2*k+1)*c^2 + k^2 := by
      have r' : B*c^2 + A*(m+k) = (m+k)^2 := by rw [r,base]
      rw [hk] at r r'
      nlinarith
    have dv : a ∣ k*(k+1) := by
      have e : a^2 = m + k*(k+1) := by rw [hk] at r; nlinarith
      rw [root] at e
      apply (Nat.dvd_add_right (dvd_mul_right a d)).mp
      rw [← e, pow_two]
      exact dvd_mul_right _ _
    have zero := oddGap (by omega : k < c) sq dv
    subst k
    have same : a = c := by simpa [pow_two, Nat.mul_self_inj] using sq
    subst a
    right
    refine ⟨by omega, rfl, Nat.eq_of_mul_eq_mul_left ha ?_⟩
    rw [hk] at r
    nlinarith

/-- Once the ratio root is odd, a repeat is fatal and every other
transition decreases A. The same conclusion follows after the first
halving from an even ratio root. -/
theorem noPath (a c : ℕ → ℕ) (ap : ∀ i, 0 < a i) (cp : ∀ i, 1 < c i)
    (rule : ∀ i, (a i = 2*a (i+1) ∧ c (i+1)+1 = 2*c i^2) ∨
      (a i = 1 ∧ a (i+1) = c i ∧ c (i+1) = c i)) : False := by
  have halve (i : ℕ) (h : a i ≠ 1) :=
    (rule i).resolve_right (fun r => h r.1)
  have oddOccurs : ∃ i, Odd (c i) := by
    have h : ∃ i, a i ≠ 1 := by
      by_contra! hn
      have := cp 0
      rcases rule 0 with l | r <;> simp only [hn] at * <;> omega
    obtain ⟨i, hi⟩ := h
    exact ⟨i+1, c i^2-1, by have := (halve i hi).2; omega⟩
  classical
  have ex : ∃ v, ∃ i, Odd (c i) ∧ a i = v := by
    obtain ⟨i, hi⟩ := oddOccurs
    exact ⟨_, i, hi, rfl⟩
  obtain ⟨i,⟨k,hk⟩,hi⟩ := Nat.find_spec ex
  rcases rule i with ⟨l,r⟩ | ⟨_,e,_⟩
  · have h : Odd (c (i+1)) := ⟨c i^2-1, by omega⟩
    have := Nat.find_min' ex (m := a (i+1)) ⟨i+1,h,rfl⟩
    have := ap (i+1)
    omega
  · have := cp i
    have := (halve (i+1) (by omega)).1
    omega

/-- Only the integer square ratios are needed. No assumption about
a fundamental unit, squarefree part or rate of growth enters the proof. -/
theorem noSquareRatios (B n c : ℕ → ℕ) (bp : ∀ i, 0 < B i)
    (cp : ∀ i, 1 < c i) (ratio : ∀ i, B (i+1) = B i * c i ^ 2)
    (cut : ∀ i, Cut (B i) (n i))
    (step : ∀ i, 1/(B i:ℚ) - 1/(n i:ℚ)^2 = 1/(B (i+1):ℚ)) : False := by
  have each (i : ℕ) := extract (bp i) (cp i) (cut i) (by
    rw [step, ratio]; push_cast; rfl)
  choose a ap sm rt gap using each
  apply noPath a c ap cp
  intro i
  have h := gap i
  rw [rt i] at h
  exact jump (cp i) (ap i) (sm i) h (by rw [← ratio]; apply cut)
    (ap (i+1)) (rt (i+1)) (by rw [← ratio]; apply gap)

/-- Nested variable-index Pell tails are impossible for *every* positive D. -/
theorem noNested {D : ℕ} (hd : 0 < D) (u n : ℕ → ℕ)
    (hu : 0 < u 0) (inc : StrictMono u) (nest : ∀ i, u i ∣ u (i+1))
    (step : ∀ i, 1/((D:ℚ)*(u i:ℚ)^2) - 1/(n i:ℚ)^2 =
      1/((D:ℚ)*(u (i+1):ℚ)^2))
    (cut : ∀ i, (n i:ℚ)^2 > (D:ℚ)*(u i:ℚ)^2 ∧
      ((n i:ℚ)-1)^2 < (D:ℚ)*(u i:ℚ)^2) : False := by
  choose c hc using nest
  apply noSquareRatios (fun i => D*u i^2) n c
  · intro i
    have : 0 < u i := hu.trans_le (inc.monotone (Nat.zero_le _))
    positivity
  · intro i
    have h := inc (Nat.lt_succ_self i)
    rw [hc] at h
    by_contra! h'
    exact h.not_ge (by simpa using Nat.mul_le_mul_left (u i) h')
  · intro i
    rw [hc i, mul_pow, mul_assoc]
  · intro i
    constructor
    · exact_mod_cast (cut i).1
    · have h : (n i:ℚ)^2 + 1 < (D:ℚ)*(u i:ℚ)^2 + 2*n i := by linarith [(cut i).2]
      exact_mod_cast h
  · simpa using step

end SqPell

#print axioms SqPell.uniqueRoot
#print axioms SqPell.extract
#print axioms SqPell.rounding
#print axioms SqPell.oddGap
#print axioms SqPell.jump
#print axioms SqPell.noPath
#print axioms SqPell.noSquareRatios
#print axioms SqPell.noNested
