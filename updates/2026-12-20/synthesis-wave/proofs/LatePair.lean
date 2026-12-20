import TerminalLCM

/-!
# Separation of two nearby numerators with fixed second roots

Two expansions share the inspected prefix of sum s. Their next roots
drop by d as the numerator increases by h. Once their following roots
are prescribed and the two remaining errors are small, the mixed
difference of the reciprocal square identifies the numerator.
-/

namespace OMA.LatePair

open Finset

def sq (x : ℚ) := 1/x^2

set_option maxHeartbeats 1000000 in
theorem mixed {a b d : ℚ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    6*d*b/(a+b+d)^4 ≤ (sq a - sq (a+d)) - (sq (a+b) - sq (a+b+d)) := by
  unfold sq
  rw [← sub_nonneg]
  field_simp
  ring_nf
  positivity

variable {q U p p' h x x' d y z : ℕ} {s : ℚ}

/-- Exact arithmetic separation, uniform in the common prefix. -/
theorem gap (hx : 0 < x) (hx' : x < x') (hd : 0 < d) (hu : x'+d ≤ U) :
    6/(U:ℚ)^4 ≤ (sq x - sq (↑x+d)) - (sq x' - sq (↑x'+d)) := by
  have hxq : 0 < (x:ℚ) := by exact_mod_cast hx
  have hdq : 1 ≤ (d:ℚ) := by exact_mod_cast hd
  have hb : 1 ≤ (x':ℚ)-x := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast hx'
  have huq : (x':ℚ)+d ≤ U := by exact_mod_cast hu
  have h := mixed hxq (show 0 < (x':ℚ)-x by linarith) (show 0 < (d:ℚ) by linarith)
  rw [add_sub_cancel] at h
  apply le_trans _ h
  exact div_le_div₀ (by nlinarith) (by nlinarith) (by positivity)
    (pow_le_pow_left₀ (by positivity) huq 4)

/-- S is the prefix sum. The third term r is allowed to be zero. -/
def fits (q U : ℕ) (s : ℚ) (p x y : ℕ) : Prop :=
  ∃ r : ℚ, 0 ≤ r ∧ r < 1/(U:ℚ)^4 ∧ (p:ℚ)/q = s + sq x + sq y + r

def close (q U : ℕ) (s : ℚ) (p h x d y z : ℕ) : Prop :=
  0 < x ∧ 0 < d ∧ x+d ≤ U ∧ fits q U s p (x+d) y ∧ fits q U s (p+h) x z

theorem ordered (hp : close q U s p h x d y z)
    (hp' : close q U s p' h x' d y z) : x' ≤ x := by
  by_contra! hlt
  obtain ⟨hx,hd,_,⟨a,ha,ha',he⟩,b,hb,hb',hf⟩ := hp
  obtain ⟨_,_,hu,⟨c,hc,hc',hg⟩,k,hk,hk',hj⟩ := hp'
  have hgap := gap hx hlt hd hu
  rw [Nat.cast_add] at he hf hg hj
  rw [add_div] at hf hj
  have hUpos : 0 < 1 / (U : ℚ) ^ 4 := by
    have : 0 < U := by omega
    positivity
  have h6 : (6 : ℚ) / (U : ℚ) ^ 4 = 6 * (1 / (U : ℚ) ^ 4) := by ring
  linarith only [he,hf,hg,hj,hgap,ha,ha',hb,hb',hc,hc',hk,hk',hUpos,h6]

theorem identify (hq : 0 < q) (hU : q ≤ U^4)
    (hp : fits q U s p x y) (hp' : fits q U s p' x y) : p ≤ p' := by
  obtain ⟨a,_,ha,he⟩ := hp
  obtain ⟨b,hb,_,hf⟩ := hp'
  have hq' : 0 < (q:ℚ) := by exact_mod_cast hq
  have hh : (q:ℚ) ≤ (U:ℚ)^4 := by exact_mod_cast hU
  by_contra! hlt
  have hl : (p':ℚ)+1 ≤ p := by exact_mod_cast hlt
  have hl' := div_le_div_of_nonneg_right hl hq'.le
  rw [add_div] at hl'
  linarith [div_le_div_of_nonneg_left (show (0:ℚ) ≤ 1 by norm_num) hq' hh]

/-- A numerator gap, a root drop and the two next roots fix both numerators. -/
theorem unique (hq : 0 < q) (hU : q ≤ U^4)
    (hp : close q U s p h x d y z) (hp' : close q U s p' h x' d y z) :
    x = x' ∧ p = p' := by
  have hxx := le_antisymm (ordered hp' hp) (ordered hp hp')
  subst x'
  exact ⟨rfl,le_antisymm (identify hq hU hp.2.2.2.1 hp'.2.2.2.1)
    (identify hq hU hp'.2.2.2.1 hp.2.2.2.1)⟩

/-- For fixed h, only |D| |Y|² small-error pairs are possible. -/
theorem pairs (hq : 0 < q) (hU : q ≤ U^4) (A D Y : Finset ℕ)
    (hw : ∀ a ∈ A, ∃ d ∈ D, ∃ y ∈ Y, ∃ z ∈ Y, ∃ x, close q U s a h x d y z) :
    A.card ≤ D.card * Y.card^2 := by
  classical
  have ht (a : ↥A) : ∃ c : ℕ × ℕ × ℕ, c ∈ D ×ˢ Y ×ˢ Y ∧
      ∃ x, close q U s a h x c.1 c.2.1 c.2.2 := by
    obtain ⟨d,hd,y,hy,z,hz,x,hx⟩ := hw a a.property
    exact ⟨(d,y,z),mem_product.mpr ⟨hd,mem_product.mpr ⟨hy,hz⟩⟩,x,hx⟩
  choose c hc hw' using ht
  let f : ↥A → ↥(D ×ˢ Y ×ˢ Y) := fun a => ⟨c a,hc a⟩
  have hi : Function.Injective f := by
    intro a b hab
    have he : c a = c b := congrArg Subtype.val hab
    obtain ⟨x,hx⟩ := hw' a
    obtain ⟨x',hx'⟩ := hw' b
    rw [he] at hx
    exact Subtype.ext (unique hq hU hx hx').2
  simpa only [card_product, pow_two] using card_le_card_of_injective hi

end OMA.LatePair
