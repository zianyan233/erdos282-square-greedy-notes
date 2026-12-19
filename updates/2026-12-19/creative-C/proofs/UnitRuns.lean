import FormalConjectures.ErdosProblems.«282»

/-!
# Bounded runs of unit remainders after a square gap

For the least unused root n, the gap for a reciprocal integer 1/Q is n² - Q.
The lemmas below allow any set of removed smaller squares. The upper bound on
the length of a run is independent of the initial denominator.
-/

open Erdos282

namespace OMA.UnitRuns

def Ready (A : Set ℕ) (n : ℕ) : Prop :=
  A ⊆ {m | IsSquare m} ∧ ∀ j : ℕ, n ≤ j → j^2 ∈ A

def entry (n h : ℕ) : ℚ := 1 / ((n : ℚ)^2 - h)

def Low (A : Set ℕ) (x : ℚ) (length : ℕ) : Prop :=
  ∀ i < length, (greedyUnitFractionRem A x i).num ≤ 1

theorem later {n m : ℕ} {A : Set ℕ} (ha : Ready A n) (hn : n < m) :
    Ready (A \ {n^2}) m := by
  refine ⟨fun _ h => ha.1 h.1, fun j hj => ⟨ha.2 j (by omega), ?_⟩⟩
  change j^2 ≠ n^2
  exact (Nat.pow_lt_pow_left (by omega : n < j) (by decide : 2 ≠ 0)).ne'

-- The order argument follows the available-square lemma in sq-repo/lean/LocalObstructions.lean.
theorem choose {n h : ℕ} {A : Set ℕ} (ha : Ready A n) (hp : 0 < h)
    (hb : h + 1 < 2*n) :
    greedyUnitFractionRem A (entry n h) 0 = entry n h - 1 / (n : ℚ)^2 ∧
    ∀ i, greedyUnitFractionRem A (entry n h) (i+1) =
      greedyUnitFractionRem (A \ {n^2}) (entry n h - 1 / (n : ℚ)^2) i := by
  have hn : 1 < n := by omega
  have hn' : 1 < (n : ℚ) := by exact_mod_cast hn
  have hh : (h : ℚ) + 1 < 2*n := by exact_mod_cast hb
  have hd : 0 < (n : ℚ)^2 - h := by nlinarith
  have hx : 0 < entry n h := by unfold entry; positivity
  have hi : 1 / entry n h = (n : ℚ)^2 - h := by simp [entry]
  have hs : sInf {m : ℕ | m ∈ A ∧ 1 / entry n h ≤ m} = n^2 := by
    apply IsLeast.csInf_eq
    constructor
    · exact ⟨ha.2 n le_rfl, by rw [hi, Nat.cast_pow]; exact sub_le_self _ (by positivity)⟩
    · rintro m ⟨hm, he⟩
      obtain ⟨j,rfl⟩ := ha.1 hm
      rw [← pow_two] at he ⊢
      rw [hi, Nat.cast_pow] at he
      by_contra! hl
      have hj : j < n := by nlinarith
      have hj' : (j : ℚ) + 1 ≤ n := by exact_mod_cast hj
      nlinarith
  constructor
  · rw [greedyUnitFractionRem, if_neg hx.not_ge]
    simp only [hs, Nat.cast_pow]
  · intro i
    rw [greedyUnitFractionRem, if_neg hx.not_ge]
    simp only [hs, Nat.cast_pow]

theorem charge {n h : ℕ} {A : Set ℕ} (ha : Ready A n) (hp : 0 < h)
    (hb : h + 1 < 2*n) :
    0 < (greedyUnitFractionRem A (entry n h) 0).num ∧
    h ∣ n^4 * (greedyUnitFractionRem A (entry n h) 0).num.natAbs := by
  let y := greedyUnitFractionRem A (entry n h) 0
  have hn : 1 < (n : ℚ) := by exact_mod_cast (show 1 < n by omega)
  have hh : (h : ℚ) + 1 < 2*n := by exact_mod_cast hb
  have hd : 0 < (n : ℚ)^2 - h := by nlinarith
  have he : y = h / (((n : ℚ)^2 - h) * n^2) := by
    unfold y
    rw [(choose ha hp hb).1, entry]
    field_simp
    ring
  have hy : 0 < y.num := Rat.num_pos.mpr (by rw [he]; positivity)
  refine ⟨hy, y.den + y.num.natAbs * n^2, ?_⟩
  have habs : (y.num.natAbs : ℚ) = y.num := by
    rw [Nat.cast_natAbs, abs_of_pos hy]
  have hden := y.den_pos
  have hh' := y.num_div_den.trans he
  rw [← habs] at hh'
  have hcross := (div_eq_div_iff (by positivity) (by positivity)).mp hh'
  change n^4 * y.num.natAbs = h * (y.den + y.num.natAbs * n^2)
  exact_mod_cast (show (n : ℚ)^4 * y.num.natAbs = h * (y.den + y.num.natAbs * (n : ℚ)^2)
    by linarith only [hcross])

theorem unit_dvd {n h L : ℕ} {A : Set ℕ} (ha : Ready A n) (hp : 0 < h)
    (hb : h + 1 < 2*n) (hl : Low A (entry n h) (L+1)) : h ∣ n^4 := by
  obtain ⟨hy,hd⟩ := charge ha hp hb
  have h1 : (greedyUnitFractionRem A (entry n h) 0).num = 1 :=
    le_antisymm (hl 0 (by omega)) (by omega)
  simpa [h1] using hd

theorem advance {n u k m h L : ℕ} {A : Set ℕ} (ha : Ready A n) (hp : 0 < u)
    (hb : u^2 + 1 < 2*n) (hl : Low A (entry n (u^2)) (L+1))
    (hk : n^2 = u*k) (he : m^2 + n^2 = k^2 + h) :
    Low (A \ {n^2}) (entry m h) L := by
  have hn : 1 < (n : ℚ) := by exact_mod_cast (show 1 < n by nlinarith)
  have hh : (u : ℚ)^2 + 1 < 2*n := by exact_mod_cast hb
  have hd : 0 < (n : ℚ)^2 - u^2 := by nlinarith
  have hx : (n : ℚ)^2 = u*k := by exact_mod_cast hk
  have hm : (m : ℚ)^2 + n^2 = k^2 + h := by exact_mod_cast he
  have hv : (m : ℚ)^2 - h = k^2 - (n : ℚ)^2 := by linarith
  have hu : (u : ℚ)^2 * ((k : ℚ)^2 - n^2) = ((n : ℚ)^2 - u^2) * n^2 := by
    linear_combination -(n^2 + (u : ℚ)*k) * hx
  have heq : entry n (u^2) - 1 / (n : ℚ)^2 = entry m h := by
    unfold entry
    rw [Nat.cast_pow, hv, ← mul_div_mul_left (1 : ℚ) ((k : ℚ)^2 - n^2) (show (u : ℚ)^2 ≠ 0 by positivity),
      hu]
    field_simp
    ring
  intro i hi
  have hh' := hl (i+1) (by omega)
  rw [(choose ha (by positivity : 0 < u^2) hb).2 i, heq] at hh'
  exact hh'

theorem divides_square {n u L : ℕ} {A : Set ℕ} (ha : Ready A n) (hp : 0 < u)
    (hb : u^2 + 1 < 2*n) (hl : Low A (entry n (u^2)) (L+1)) : u ∣ n^2 := by
  apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
  rw [← pow_mul]
  exact unit_dvd ha (by positivity) hb hl

/-- The odd-gap case uses the full denominator reduction, including any
common factors of the two roots. -/
theorem odd_charge {n u t k : ℕ} {A : Set ℕ} (ha : Ready A n) (hu : u = 2*t+1)
    (hb : u^2 + 1 < 2*n) (hl : Low A (entry n (u^2)) 2)
    (hk : n^2 = u*k) (hm : n + t < k) (hg : t^2 + 2*t + 1 < k) :
    k + t^2 ∣ (t*(t+1))^4 := by
  let m := k-t
  have hs : k = m + t := by unfold m; omega
  have hnm : n < m := by omega
  have ht : m^2 + n^2 = k^2 + (k+t^2) := by
    rw [hk,hu,hs]
    ring
  have hr := advance ha (by omega : 0 < u) hb hl hk ht
  have h' := unit_dvd (later ha hnm) (by omega : 0 < k+t^2) (by omega) hr
  have hm2 : m^2 ≡ (t*(t+1))^2 [MOD k + t^2] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨(t : ℤ)*(t+1) - m, ?_⟩
    rw [hs]
    push_cast
    ring
  have hm4 := hm2.pow 2
  rw [← pow_mul, ← pow_mul] at hm4
  exact (hm4.dvd_iff dvd_rfl).mp h'

/-- If the odd square gap exceeds one and two subtractions stay in the
unit fractions, the current root has a polynomial upper bound. -/
theorem odd_bound {n u t : ℕ} {A : Set ℕ} (ha : Ready A n)
    (hu : u = 2*t+1) (ht : 0 < t) (hb : u^2 + 1 < 2*n)
    (hl : Low A (entry n (u^2)) 2) : n ≤ u^5 := by
  by_contra! h
  have hp : 0 < u := by omega
  obtain ⟨k,hk⟩ := divides_square ha hp hb hl
  have h8 : u^8 < k := by
    apply Nat.lt_of_mul_lt_mul_left (a := u)
    rw [← hk, ← pow_succ']
    exact lt_of_le_of_lt (Nat.pow_le_pow_right hp (by decide : 9 ≤ 5*2))
      (by rw [pow_mul]; exact Nat.pow_lt_pow_left h (by decide))
  have h2 := Nat.pow_le_pow_right hp (by decide : 2 ≤ 8)
  have hg : t^2 + 2*t + 1 < k := by nlinarith
  have hm : n+t < k := by
    have hh : 2*u+1 ≤ n := by nlinarith [Nat.pow_le_pow_right hp (by decide : 2 ≤ 5)]
    apply Nat.lt_of_mul_lt_mul_left (a := u)
    rw [← hk]
    nlinarith
  have hc := Nat.le_of_dvd (by positivity) (odd_charge ha hu hb hl hk hm hg)
  have hc' := Nat.pow_le_pow_left (show t*(t+1) ≤ u^2 by nlinarith) 4
  rw [← pow_mul, show 2*4 = 8 by decide] at hc'
  omega

theorem exceptional_one {t : ℕ} (ht : 3 ≤ t)
    (hd : (2*t+1)^3 + t^2 ∣ (t*(t+1))^4) : False := by
  let f := 8*t^2 + 5*t + 1
  have hc : f.Coprime t := by
    rw [show f = 1 + (8*t+5)*t by unfold f; ring, Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  rw [show (2*t+1)^3 + t^2 = (t+1)*f by unfold f; ring,
    show (t*(t+1))^4 = (t+1)*(t^4*(t+1)^3) by ring] at hd
  have hd' := (hc.pow_right 4).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < t+1) hd)
  have ha : (t+1)*(8*t^2-3*t+4) ≡ 4 [MOD f] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨-(t : ℤ), ?_⟩
    unfold f
    rw [Nat.cast_mul, Nat.cast_add (8*t^2-3*t) 4, Nat.cast_sub (by nlinarith : 3*t ≤ 8*t^2)]
    push_cast
    ring
  have hd'' : f ∣ 4^3 := by
    apply ((ha.pow 3).dvd_iff dvd_rfl).mp
    rw [mul_pow]
    exact dvd_mul_of_dvd_left hd' _
  have hle := Nat.le_of_dvd (by decide : 0 < 4^3) hd''
  unfold f at hle
  nlinarith

theorem one_bound {n : ℕ} {A : Set ℕ} (ha : Ready A n)
    (hn : 7 ≤ n) (ho : Odd n) (hl : Low A (entry n (1^2)) 3) : False := by
  obtain ⟨t,ht⟩ := ho
  have hm : n < n^2 := by nlinarith
  have hr := advance (m := n^2) (h := n^2) ha (by decide : 0 < 1)
    (by omega) hl (show n^2 = 1*n^2 by ring) (by ring)
  have h3 : 2*n^2 ≤ n^3 := by nlinarith [Nat.mul_le_mul_right (n^2) hn]
  have hd := odd_charge (k := n^3) (later ha hm) ht (by nlinarith) hr
    (by ring) (by nlinarith) (by nlinarith)
  rw [ht] at hd
  exact exceptional_one (by omega) hd

/-- As long as the remainder stays a unit fraction, an even gap root 2v
must halve. This does not assume that 2v divides the selected root. -/
theorem halve {n v L : ℕ} {A : Set ℕ} (ha : Ready A n) (hv : 0 < v)
    (hb : (2*v)^2 + 1 < 2*n) (hl : Low A (entry n ((2*v)^2)) (L+1)) :
    ∃ m, Ready (A \ {n^2}) m ∧ n^2 = 2*v*(m+v) ∧ 2*v^3 < m ∧
      v^2 + 1 < 2*m ∧ Low (A \ {n^2}) (entry m (v^2)) L := by
  obtain ⟨k,hk⟩ := divides_square ha (by positivity : 0 < 2*v) hb hl
  have hn : 2*v^2+1 ≤ n := by nlinarith
  have hn' : 2*v+1 ≤ n := by nlinarith
  have hnk : n+v < k := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2*v)
    rw [← hk]
    nlinarith [Nat.mul_le_mul_right n hn']
  have hkv : 2*v^3+v < k := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2*v)
    rw [← hk]
    nlinarith [Nat.pow_le_pow_left hn 2]
  let m := k-v
  have hm : k = m+v := by unfold m; omega
  have hgm : v^2 + 1 < 2*m := by
    have h2 := Nat.pow_le_pow_right hv (by decide : 2 ≤ 3)
    omega
  refine ⟨m, later ha (by omega), by rw [hk,hm], by omega, hgm, ?_⟩
  exact advance ha (by positivity) hb hl hk (by rw [hk,hm]; ring)

theorem two_halvings {n u t : ℕ} {A : Set ℕ} (ha : Ready A n)
    (hu : u = 2*t+1) (hb : (2*(2*u))^2 + 1 < 2*n)
    (hl : Low A (entry n ((2*(2*u))^2)) 5) : False := by
  have hp : 0 < u := by omega
  obtain ⟨m,hm,_,hm',hm'',h1⟩ := halve ha (by positivity) hb hl
  obtain ⟨j,hj,he,_,hj',h2⟩ := halve hm hp hm'' h1
  have hg : 7*u^5 < j := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2*u)
    have hm3 := Nat.pow_lt_pow_left hm' (by decide : 2 ≠ 0)
    have h6 := Nat.pow_le_pow_right hp (by decide : 2 ≤ 6)
    nlinarith only [he,hm3,h6]
  by_cases hz : t = 0
  · have h : u = 1 := by omega
    rw [h] at he hg h2
    have ho : Odd j := by
      have hx : m^2 % 4 = 0 ∨ m^2 % 4 = 1 := by
        rw [Nat.pow_mod]
        have hm4 : m%4 = 0 ∨ m%4 = 1 ∨ m%4 = 2 ∨ m%4 = 3 := by omega
        rcases hm4 with r|r|r|r <;> rw [r] <;> decide
      exact ⟨j/2, by omega⟩
    exact one_bound hj (by omega) ho h2
  · exact (odd_bound hj hu (by omega) hj' (fun i hi => h2 i (by omega))).not_gt (by omega)

theorem force_exit {n t : ℕ} {A : Set ℕ} (k : ℕ) (ha : Ready A n)
    (hb : (2^(k+2)*(2*t+1))^2 + 1 < 2*n) :
    ¬ Low A (entry n ((2^(k+2)*(2*t+1))^2)) (k+5) := by
  induction k generalizing n A with
  | zero =>
    rw [show 2^(0+2)*(2*t+1) = 2*(2*(2*t+1)) by ring] at hb ⊢
    exact two_halvings ha rfl hb
  | succ k ih =>
    rw [show 2^(k.succ+2)*(2*t+1) = 2*(2^(k+2)*(2*t+1)) by
      rw [show k.succ+2 = k+2+1 by omega, pow_succ']; ring] at hb ⊢
    intro hl
    obtain ⟨_,ha',_,_,hb',hl'⟩ := halve ha (by positivity) hb hl
    exact ih ha' hb' hl'

/-- For u divisible by 4, some reduced numerator exceeds one among
the first v₂(u)+3 remainders. No coprimality assumption is needed. -/
theorem square_gap_exit {n u : ℕ} {A : Set ℕ} (k t : ℕ)
    (hu : u = 2^(k+2)*(2*t+1)) (ha : Ready A n) (hb : u^2 + 1 < 2*n) :
    ∃ i < k+5, 1 < (greedyUnitFractionRem A (1 / ((n : ℚ)^2 - (u : ℚ)^2)) i).num := by
  subst u
  have he := force_exit k ha hb
  unfold Low entry at he
  push Not at he
  simpa only [Nat.cast_pow] using he

end OMA.UnitRuns
