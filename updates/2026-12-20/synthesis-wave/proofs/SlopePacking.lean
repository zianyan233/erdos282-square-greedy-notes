import TerminalLCM

/-!
# Counting primitive pairs satisfying a weighted norm congruence

Each odd prime of M costs a single sign bit even if M contains high powers.
Within a sign class the cross determinant is divisible by M². An integer
slope index separates primitive pairs in a dyadic box.
-/

namespace OMA.SlopePacking
open Finset

variable {M A B x y u v X Y : ℕ}

/-- Only A needs to be inverted in the comparison. -/
theorem cross (hc : M.Coprime A)
    (h : M^2 ∣ A*x^2+B*y^2) (k : M^2 ∣ A*u^2+B*v^2) :
    (x*v)^2 ≡ (u*y)^2 [MOD M^2] := by
  have h₁ := (Nat.modEq_zero_iff_dvd.mpr h).mul_right (v^2)
  have h₂ := (Nat.modEq_zero_iff_dvd.mpr k).mul_right (y^2)
  rw [zero_mul, add_mul, mul_assoc, mul_assoc, ← mul_pow, ← mul_pow] at h₁ h₂
  rw [mul_comm v y] at h₂
  exact Nat.ModEq.cancel_left_of_coprime (hc.pow_left 2).gcd_eq_one
    (Nat.ModEq.add_right_cancel' _ (h₁.trans h₂.symm))

/-- Compare both slopes with one reference slope a/b at p. -/
theorem same {a b p : ℕ} (hp : p.Prime) (hb : p.Coprime b)
    (h : (x*b)^2 ≡ (a*y)^2 [MOD p]) (k : (u*b)^2 ≡ (a*v)^2 [MOD p])
    (hs : (x*b ≡ a*y [MOD p]) ↔ (u*b ≡ a*v [MOD p])) :
    x*v ≡ u*y [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  apply Nat.ModEq.cancel_right_of_coprime hb.gcd_eq_one
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [← ZMod.natCast_eq_natCast_iff] at h k
  simp only [← ZMod.natCast_eq_natCast_iff] at hs
  push_cast at h k hs ⊢
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h₁|h₁
  · linear_combination (v:ZMod p)*h₁ - (y:ZMod p)*(hs.mp h₁)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp k with h₂|h₂
  · linear_combination (v:ZMod p)*(hs.mpr h₂) - (y:ZMod p)*h₂
  linear_combination (v:ZMod p)*h₁ - (y:ZMod p)*h₂

/-- Once all signs agree, cancellation of the sum restores the entire
modulus, including all higher powers. -/
theorem lift (ho : M.Coprime 2) (hu : M.Coprime u)
    (h : x^2 ≡ u^2 [MOD M^2])
    (hs : ∀ p : ℕ, p.Prime → p ∣ M → x ≡ u [MOD p]) :
    x ≡ u [MOD M^2] := by
  have hc : M.Coprime (x+u) := by
    apply Nat.coprime_of_dvd
    intro p hp hd hz
    have hs' := (hs p hp hd).add (Nat.ModEq.refl (n := p) u)
    rw [← two_mul] at hs'
    have hm := ((ho.mul_right hu).of_dvd_left hd).gcd_eq_one
    rw [Nat.gcd_eq_left ((hs'.dvd_iff (dvd_refl p)).mp hz)] at hm
    exact hp.ne_one hm
  apply Nat.ModEq.cancel_right_of_coprime (hc.pow_left 2).gcd_eq_one
  rw [show x*(x+u) = x^2+x*u by ring, show u*(x+u) = u^2+x*u by ring]
  exact h.add (Nat.ModEq.refl _)

/-- An integer bin for the ratio x/y, with Y ≤ y ≤ 2Y. -/
def bin (M Y x y : ℕ) := (2*Y)^2*x / (M^2*y)

theorem bin_bound (hM : 0 < M) (hY : 0 < Y) (hx : x ≤ X) (hy : Y ≤ y) :
    bin M Y x y ≤ 4*X*Y/M^2 := by
  unfold bin
  calc
    _ ≤ (2*Y)^2*X/(M^2*Y) := by
      apply (Nat.div_le_div_right (Nat.mul_le_mul_left _ hx)).trans
      exact Nat.div_le_div_left (Nat.mul_le_mul_left _ hy) (by positivity)
    _ = _ := by
      rw [show (2*Y)^2*X = Y*(4*X*Y) by ring, mul_comm (M^2),
        Nat.mul_div_mul_left _ _ hY]

theorem separate (hM : 0 < M) (hy : 0 < y) (hv : 0 < v)
    (hy' : y ≤ 2*Y) (hv' : v ≤ 2*Y) (hk : bin M Y x y = bin M Y u v)
    (h : x*v ≡ u*y [MOD M^2]) : x*v ≤ u*y := by
  have h₁ := Nat.lt_mul_div_succ ((2*Y)^2*x) (show 0 < M^2*y by positivity)
  have h₂ := Nat.div_mul_le_self ((2*Y)^2*u) (M^2*v)
  unfold bin at hk
  rw [hk] at h₁
  have h₃ : M^2*(y*v) ≤ M^2*(2*Y)^2 := by
    rw [sq (2*Y)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hy' hv')
  apply h.le_of_lt_add
  apply Nat.lt_of_mul_lt_mul_left (a := (2*Y)^2)
  linarith only [Nat.mul_lt_mul_of_pos_right h₁ hv, Nat.mul_le_mul_right y h₂, h₃]

/-- In one residue class and one slope bin there is at most one
primitive pair. -/
theorem unique (hM : 0 < M) (hx : 0 < x) (hy : 0 < y) (hv : 0 < v)
    (hy' : y ≤ 2*Y) (hv' : v ≤ 2*Y) (hxy : x.Coprime y) (huv : u.Coprime v)
    (hk : bin M Y x y = bin M Y u v) (h : x*v ≡ u*y [MOD M^2]) :
    x = u ∧ y = v := by
  have he := le_antisymm (separate hM hy hv hy' hv' hk h)
    (separate hM hv hy hv' hy' hk.symm h.symm)
  have hxu : x = u := Nat.dvd_antisymm
    (hxy.dvd_of_dvd_mul_right (he ▸ dvd_mul_right x v : x ∣ u*y))
    (huv.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right u y : u ∣ x*v))
  subst u
  exact ⟨rfl,(Nat.eq_of_mul_eq_mul_left hx he).symm⟩

/-- No coefficient height bound, no squarefreeness assumption. The
positive primitive solutions in the box fit into this many bins. -/
theorem count (s : Finset (ℕ × ℕ)) (hM : 0 < M) (ho : M.Coprime 2)
    (hY : 0 < Y) (hc : M.Coprime A)
    (hs : ∀ z ∈ s, 0 < z.1 ∧ z.1 ≤ X ∧ Y ≤ z.2 ∧ z.2 ≤ 2*Y ∧
      z.1.Coprime z.2 ∧ M.Coprime z.1 ∧ M.Coprime z.2 ∧ M^2 ∣ A*z.1^2+B*z.2^2) :
    s.card ≤ 2^M.primeFactors.card * (4*X*Y/M^2+1) := by
  classical
  rcases s.eq_empty_or_nonempty with h|⟨⟨a,b⟩,hab⟩
  · simp [h]
  obtain ⟨_,_,_,_,_,_,hb,h₀⟩ := hs (a,b) hab
  let sign (z : ℕ × ℕ) := M.primeFactors.filter fun p ↦ z.1*b ≡ a*z.2 [MOD p]
  let f (z : ℕ × ℕ) := (sign z, bin M Y z.1 z.2)
  rw [← card_powerset, ← card_range (4*X*Y/M^2+1), ← card_product]
  apply card_le_card_of_injOn f
  · intro z hz
    obtain ⟨_,hx,hy,_⟩ := hs z hz
    exact mem_product.mpr ⟨mem_powerset.mpr (filter_subset ..),
      mem_range.mpr (Nat.lt_succ_of_le (bin_bound hM hY hx hy))⟩
  rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv he
  obtain ⟨hx,_,hy,hy',h₁,hxM,_,hf⟩ := hs (x,y) hxy
  obtain ⟨_,_,hv,hv',h₂,_,hvM,hg⟩ := hs (u,v) huv
  have hsign : sign (x,y) = sign (u,v) := congrArg Prod.fst he
  have hbin : bin M Y x y = bin M Y u v := congrArg Prod.snd he
  have ht : u*y ≡ x*v [MOD M^2] := by
    apply lift ho (hxM.mul_right hvM) (cross hc hg hf)
    intro p hp hd
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,hd,hM.ne'⟩
    have hm : (p ∈ sign (u,v)) ↔ (p ∈ sign (x,y)) := by rw [hsign]
    simp only [sign, mem_filter, hmem, true_and] at hm
    have hd' : p ∣ M^2 := hd.trans (dvd_pow_self _ (by decide))
    exact same hp (hb.of_dvd_left hd) ((cross hc hg h₀).of_dvd hd')
      ((cross hc hf h₀).of_dvd hd') hm
  exact Prod.ext_iff.mpr (unique hM hx (hY.trans_le hy) (hY.trans_le hv)
    hy' hv' h₁ h₂ hbin ht.symm)

end OMA.SlopePacking
