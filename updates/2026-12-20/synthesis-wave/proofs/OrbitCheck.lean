import GreedyDebt

/-!
# Kernel checking of a greedy square prefix

The list of bit lengths helps the arithmetic produce a candidate. Its
accuracy is immaterial to soundness. Two natural-number inequalities
check each root before the recursive call. All remainders are unreduced.
-/

namespace OMA.OrbitCheck

open Erdos282 GreedyDebt Finset

/-- Precision doubling for a candidate integer square root. -/
def near : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, b, a =>
    if b ≤ 1 then 1 else
    let t := b/2
    let d := near k (b-t) (a >>> (2*t)) <<< t
    (d + a/d)/2

def root (b a : ℕ) : ℕ :=
  let r := near 32 b a
  if r*r > a then r else r+1

/-- Check the actual ordinary step, allowing the first unused root
as soon as it exceeds the previous root by exactly one. -/
def test (p : ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, a, b => p a b
  | z::zs, prev, a, b =>
    let n := max (prev+1) (root z (b/a))
    let m := n*n
    let t := a*m
    ((decide (b<t)) && (decide (prev < n)) &&
      ((n == prev+1) || decide (a*((n-1)*(n-1)) < b))) &&
      test p zs n (t-b) (b*m)

/-- Semantics of an endpoint certificate. -/
def Requires (p : ℕ → ℕ → Bool) (r : ℕ) : Prop :=
  ∀ {a b m : ℕ} {n : ℕ → ℕ}, 0 < a → 0 < b → p a b = true →
    (∀ j < m, 0 < n j) → (a:ℚ)/b = ∑ j ∈ range m, 1/(n j:ℚ)^2 → r ≤ m

/-- Identify the root using only the trial inequalities and availability. -/
theorem chosen {a b k n t : ℕ} {S : Set ℕ}
    (ha : 0 < a) (hb : 0 < b) (hS : Ready S ((a:ℚ)/b) k)
    (ht : sInf {d : ℕ | d ∈ S ∧ 1 / ((a:ℚ)/b) ≤ (d:ℚ)} = t^2)
    (hkn : k < n) (hhi : b < a*(n*n))
    (hlo : n = k+1 ∨ a*((n-1)*(n-1)) < b) : t = n := by
  let U := {d : ℕ | d ∈ S ∧ 1 / ((a:ℚ)/b) ≤ (d:ℚ)}
  have hm (j : ℕ) : 1 / ((a:ℚ)/b) ≤ ((j^2:ℕ):ℚ) ↔ b ≤ a*(j*j) := by
    rw [one_div, inv_div, div_le_iff₀ (by positivity), mul_comm]
    norm_cast
    rw [pow_two]
  have hmem : n^2 ∈ U := ⟨hS.2.1 n hkn, (hm n).mpr hhi.le⟩
  have hnh : t^2 ≤ n^2 := ht ▸ (Nat.sInf_le hmem)
  have htmem : t^2 ∈ U := ht ▸ Nat.sInf_mem (show U.Nonempty from ⟨_,hmem⟩)
  have hkt := hS.2.2 (by positivity) _ htmem.1 htmem.2
  have htt := (hm t).mp htmem.2
  have ht1 : t ≤ n := by nlinarith
  by_contra hne
  rcases hlo with h|h
  · have : k < t := by nlinarith
    omega
  · have htn : t ≤ n-1 := by omega
    exact (not_lt_of_ge (htt.trans (Nat.mul_le_mul_left a (Nat.mul_le_mul htn htn)))) h

/-- A successful trace and its terminal test give a lower bound on
the length of any genuine terminating run of the upstream recursion. -/
theorem sound {p : ℕ → ℕ → Bool} {r : ℕ} (hp : Requires p r) (zs : List ℕ)
    {a b k m : ℕ} {S : Set ℕ} {f : ℕ → ℕ}
    (ha : 0 < a) (hb : 0 < b) (hS : Ready S ((a:ℚ)/b) k)
    (h : test p zs k a b = true) (hr : Run S ((a:ℚ)/b) k f m) :
    zs.length+r ≤ m := by
  induction zs generalizing S a b k m f with
  | nil =>
    obtain ⟨hf,_,he⟩ := hr.spec
    exact (show ([] : List ℕ).length+r ≤ m by
      simpa using hp ha hb (by simpa [test] using h) (fun j hj => Nat.zero_le k |>.trans_lt (hf j hj)) he)
  | cons z zs ih =>
    cases m with
    | zero =>
      change (a:ℚ)/b = 0 at hr
      exact (ne_of_gt (by positivity : 0 < (a:ℚ)/b) hr).elim
    | succ m =>
      obtain ⟨hpos,_,hsel,htail⟩ := hr
      let n := max (k+1) (root z (b/a))
      simp only [test, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨hhi,hkn⟩,hlo⟩,hrest⟩ := h
      have hfn : f 0 = n := chosen ha hb hS hsel hkn hhi hlo
      have hn : 0 < n := (Nat.zero_le k).trans_lt hkn
      obtain ⟨j,_,hj,_,hS'⟩ := hS.step hpos
      have he : j = n := by rw [hsel,hfn] at hj; nlinarith
      have hval : (a:ℚ)/b - 1/(n:ℚ)^2 =
          ((a*(n*n)-b:ℕ):ℚ) / ((b*(n*n):ℕ):ℚ) := by
        rw [Nat.cast_sub (show b ≤ a*(n*n) from hhi.le)]
        push_cast
        field_simp
      rw [he,hval] at hS'
      rw [hfn,hval] at htail
      have hm := ih (Nat.sub_pos_of_lt hhi) (show 0 < b*(n*n) by positivity) hS' hrest htail
      simp only [List.length_cons]
      omega

/-- Translate the length into the zero-based time convention. -/
theorem nonzero {p : ℕ → ℕ → Bool} {r a b t : ℕ} (hp : Requires p r)
    (zs : List ℕ) (ha : 0 < a) (hb : 0 < b) (h : test p zs 0 a b = true)
    (ht : t+1 < zs.length+r) :
    greedyUnitFractionRem {d | IsSquare d} ((a:ℚ)/b) t ≠ 0 := by
  intro hz
  obtain ⟨m,n,hm,hr⟩ := extract t (by positivity) (initial _) hz
  exact (not_le_of_gt ht) ((sound hp zs ha hb (initial _) h hr).trans hm)

end OMA.OrbitCheck
