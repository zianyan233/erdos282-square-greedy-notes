import Amplify
import Sparse

/-! A progression inside each fixed arithmetic test in SqSparse.
All new inputs have numerator one. The index of the quadratic block
is independent of the parameters defining that test. -/

open Finset Erdos282 Departure SqInert SqSparse UniqueFactorizationMonoid
noncomputable section
namespace SqAmplify

def modulus (b m : ℕ) := den (Z b m)
def point (D i : ℕ) := 1 + D * (1 + D*i)
def denom (j v : ℕ) := (2^j)^2 * (v^2-1)
def unit (q : ℕ) : ℚ := 1 / (q : ℚ)
def compatible (b m : ℕ) (s : Finset ℕ) :=
  Shape b m s ∧ modulus b m ∣ num (Z b m) * L s ^ 2

variable {b m j v i D q p V : ℕ} {s : Finset ℕ}

theorem modulus_size (hb : 3 ≤ b) (hm : Odd m) :
    4 ∣ modulus b m ∧ 4 ≤ modulus b m := by
  have hz := (size hb hm).1
  have hd := (fraction hz (size hb hm).2).2.2.1
  have d : 4 ∣ modulus b m := by
    unfold modulus den
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 4 _) _) _
  exact ⟨d,Nat.le_of_dvd hd d⟩

/-- The specific progression preserves *each* prescribed simple inert prime. -/
theorem point_near (hb : 3 ≤ b) (hm : Odd m) (pp : p.Prime)
    (mod : p % 4 = 3) (near : Near p (2^b*m)) (i : ℕ) :
    Near p (point (modulus b m) i) := by
  let z := Z b m
  have hz : 8 ≤ z := (size hb hm).1
  have ho : z % 2 = 1 := (size hb hm).2
  have h : Near p z := persist pp mod near b
  have un := (plusUnit pp mod h).1
  obtain ⟨a,ha,hu⟩ := h
  have nd : ¬ p ∣ 2 := fun d => by have := Nat.le_of_dvd (by decide : 0 < 2) d; omega
  have ex : ¬ p ∣ exitRoot z := by
    have id : 2 * exitRoot z + z = 2 * z^3 + 1 := by
      have : z ≤ z^3 := le_self_pow₀ (by omega) (by decide)
      unfold exitRoot
      omega
    intro hd
    have eq := congrArg (Nat.cast : ℕ → ZMod p) id
    have ze := congrArg (Nat.cast : ℕ → ZMod p) ha
    push_cast at eq ze
    rw [ZMod.natCast_self,zero_mul,add_zero] at ze
    rw [ze,(ZMod.natCast_eq_zero_iff _ _).mpr hd] at eq
    apply nd
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -eq
  let a' := 4*z^4*a*exitRoot z^2
  have h4 : ¬ p ∣ 4 := pp.not_dvd_mul nd nd
  have fresh : ¬ p ∣ a' := pp.not_dvd_mul
    (pp.not_dvd_mul (pp.not_dvd_mul h4 (mt pp.dvd_of_dvd_pow un)) hu)
    (mt pp.dvd_of_dvd_pow ex)
  have md : modulus b m = p*a' := by
    change 4*z^4*(z-1)*exitRoot z^2 = _
    rw [show z-1=p*a by omega]
    unfold a'
    ring
  refine ⟨a'*(1+modulus b m*i),?_,pp.not_dvd_mul fresh ?_⟩
  · unfold point
    rw [md]
    ring
  · rw [Nat.dvd_add_left (dvd_mul_of_dvd_left (show p ∣ modulus b m from ⟨_,md⟩) i)]
    exact pp.not_dvd_one

theorem denom_pos (j : ℕ) (hv : 8 ≤ v) : 0 < denom j v := by
  have : 0 < v^2-1 := Nat.sub_pos_of_lt (by nlinarith)
  unfold denom
  positivity

theorem start_unit (j : ℕ) (hv : 8 ≤ v) : start j v = unit (denom j v) := by
  unfold unit denom start
  rw [Nat.cast_mul, Nat.cast_sub (by nlinarith : 1 ≤ v^2)]
  push_cast
  rfl

theorem unit_admissible (j : ℕ) (hv : 8 ≤ v) :
    (unit (denom j v) : ℝ) ∈ Set.Ico 0 (Real.pi^2/6-1) := by
  have hd : 63 ≤ denom j v := by
    have : 64 ≤ v^2 := by nlinarith
    exact le_trans (by omega : 63 ≤ v^2-1) (Nat.le_mul_of_pos_left _ (by positivity))
  have h : (63:ℝ) ≤ denom j v := by exact_mod_cast hd
  unfold unit
  push_cast
  refine ⟨by positivity,?_⟩
  have a := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 63) h
  nlinarith [Real.pi_gt_three]

theorem simple_unit (pp : p.Prime) (mod : p % 4 = 3) (h : Near p v)
    (hv : 8 ≤ v) (j : ℕ) : Simple p (unit (denom j v)) := by
  have hplus := (plusUnit pp mod h).2
  obtain ⟨a,ha,hu⟩ := h
  let c := (2^j)^2 * a * (v+1)
  have nd : ¬ p ∣ 2 := fun d => by have := Nat.le_of_dvd (by decide : 0 < 2) d; omega
  have hc : ¬ p ∣ c :=
    pp.not_dvd_mul (pp.not_dvd_mul (mt pp.dvd_of_dvd_pow (mt pp.dvd_of_dvd_pow nd)) hu) hplus
  have eq : denom j v = p*c := by
    unfold denom c
    rw [show v^2-1=p*a*(v+1) by rw [ha]; exact Nat.sub_eq_of_eq_add (by ring)]
    ring
  have hpos : 0 < p*c := eq ▸ denom_pos j hv
  refine ⟨1,c,0,pp.not_dvd_one,hc,?_⟩
  unfold unit
  rw [eq]
  simp only [mul_zero, Nat.cast_zero, add_zero, Nat.cast_one, one_div]
  exact inv_mul_cancel₀ (by positivity)

theorem modulus_dvd (D i j : ℕ) : D ∣ denom j (point D i) := by
  apply dvd_mul_of_dvd_right
  refine ⟨(1+D*i)*(point D i+1), Nat.sub_eq_of_eq_add ?_⟩
  unfold point
  ring

theorem form (hb : 3 ≤ b) (hm : Odd m) (hj : 2*b+4 ≤ j)
    (hv : 8 ≤ v) (hv' : v = point (modulus b m) i)
    (large : exitRoot (Z b m)^3 < v)
    (h : packet b j v s) : Shape b m s := by
  obtain ⟨lb,g,val,_,highs⟩ := h
  have sp : Spaced (exitRoot (Z b m)) s := by
    refine ⟨fun a ha => ?_,g⟩
    have h1 : v ≤ a := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^j)).trans (lb a ha)
    have h2 := large.trans_le h1
    have h3 : exitRoot (Z b m) ≤ exitRoot (Z b m)^3 :=
      le_self_pow₀ (exit_bounds (size hb hm).1).1 (by decide)
    exact ⟨h3.trans_lt h2, h2.trans_le (by nlinarith)⟩
  refine ⟨sp,show 4 ≤ (high b s).card by omega,?_⟩
  intro p pp mod near
  have hn : Near p v := hv'.symm ▸ point_near hb hm pp mod near i
  have sim := simple_unit pp mod hn hv j
  rw [← start_unit j hv,← val] at sim
  obtain ⟨d,c,a⟩ := inertSum pp mod (fun i hi => (Nat.zero_le _).trans_lt (sp.1 i hi).1) sim
  exact ⟨d,c,a,thirdHeight sp c⟩

/-- For a unit sum, a visible square in the lcm pays its full root
against the radical, regardless of how many further primes occur. -/
theorem square_price {w : ℕ} (_hq : 0 < q) (hl : 0 < L s)
    (he : q*S s = L s^2) (hw : w^2 ∣ L s) :
    w*R s ≤ L s ∧ w^2*(R s)^2 ≤ q*S s := by
  obtain ⟨d,hd⟩ := hw
  have hs : 0 < S s := Nat.pos_of_ne_zero fun z => by
    rw [z,mul_zero] at he
    exact (show 0 < L s^2 by positivity).ne he
  have hrad : R s ∣ w*d := by
    apply (exists_dvd_pow_iff_radical_dvd (by positivity : L s*S s ≠ 0)).mp
    have div : L s*S s ∣ L s^3 := ⟨q,by rw [pow_succ,← he]; ring⟩
    apply Exists.intro 6
    apply div.trans
    rw [hd]
    exact ⟨d^3,by ring⟩
  have low : w*R s ≤ L s := Nat.le_of_dvd hl
    (by rw [hd]; simpa only [sq,mul_assoc] using Nat.mul_dvd_mul_left w hrad)
  exact ⟨low, by rw [he, ← mul_pow]; exact Nat.pow_le_pow_left low 2⟩

theorem extract (hb : 3 ≤ b) (hm : Odd m) (hj : 2*b+4 ≤ j)
    (hv : 8 ≤ v) (hv' : v = point (modulus b m) i)
    (large : exitRoot (Z b m)^3 < v) (hbound : 2^j ≤ v)
    (hit : ∃ t, greedyUnitFractionRem {d | IsSquare d} (unit (denom j v)) t = 0) :
    ∃ s, compatible b m s ∧ denom j v * S s = L s^2 ∧ 0 < L s ∧
      v ^ (2^j) * R s ^ 2 < S s := by
  obtain ⟨t,ht⟩ := hit
  rw [← start_unit j hv] at ht
  obtain ⟨s,h⟩ := from_hit b hv hbound ht
  have shape := form hb hm hj hv hv' large h
  have hw : (tower j v)^2 ∣ L s := dvd_lcm (f := id) h.2.2.2.1
  have hl : 0 < L s := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun a ha =>
    ((Nat.zero_le _).trans_lt (shape.1.1 a ha).1).ne')
  have hq := denom_pos j hv
  have clear : denom j v * S s = L s ^ 2 := by
    have eq : unit (denom j v) = value s := (start_unit j hv).symm.trans h.2.2.1.symm
    simpa [S,L] using OMA.TerminalLCM.clear (a := 1) (n := id) hq.ne' hl.ne'
      (fun _ ha => dvd_lcm (f := id) ha) eq
  have hd : modulus b m ∣ L s^2 := by
    rw [← clear]
    exact dvd_mul_of_dvd_left (hv'.symm ▸ modulus_dvd _ i _) _
  refine ⟨s,⟨shape,dvd_mul_of_dvd_right hd _⟩,clear,hl,?_⟩
  have h4 : 4 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ j)
  have lt : denom j v < v^(2^j) := by
    calc
      _ < (2^j)^2 * v^2 := Nat.mul_lt_mul_of_pos_left
        (Nat.sub_lt (by positivity) (by decide)) (by positivity)
      _ ≤ v^2 * v^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbound _)
      _ = v^4 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega : 0 < v) h4
  have hR : 0 < R s := Nat.radical_pos _
  apply lt_of_mul_lt_mul_left _ hq.le
  calc
    _ < v^(2^j) * (v^(2^j)*R s^2) := Nat.mul_lt_mul_of_pos_right lt (by positivity)
    _ = (v^(2^j))^2 * R s^2 := by ring
    _ ≤ (tower j v)^2 * R s^2 := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (towerSize j (by omega)) _)
    _ ≤ _ := (square_price hq hl clear hw).2

end SqAmplify
