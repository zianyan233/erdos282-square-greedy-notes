import FormalConjectures.ErdosProblems.«282»

/-!
# Finite prime slice of a reciprocal-square sum

At a prime ℓ ≡ 3 mod 4, only three roots may carry ℓ in a sufficiently
short terminal word. This file proves the local obstruction and a counting
bound with explicit integer parameters. The argument uses exact arithmetic
and does not invoke the conjecture in the imported module.
-/

namespace OMA.PrimeSlice

variable {ℓ : ℕ} [hp : Fact ℓ.Prime]

/-- A rational with a denominator prime to ℓ, allowing negative values. -/
def Regular (ℓ : ℕ) (r : ℚ) : Prop :=
  ∃ A B : ℤ, (B : ZMod ℓ) ≠ 0 ∧ r * (B : ℚ) = (A : ℚ)

theorem regular_zero : Regular ℓ 0 :=
  ⟨0, 1, by simp, by simp⟩

theorem Regular.add {r s : ℚ} (hr : Regular ℓ r) (hs : Regular ℓ s) : Regular ℓ (r+s) := by
  obtain ⟨A,B,hB,hr⟩ := hr
  obtain ⟨C,D,hD,hs⟩ := hs
  refine ⟨A*D+C*B, B*D, by rw [Int.cast_mul]; exact mul_ne_zero hB hD, ?_⟩
  push_cast
  linear_combination (D : ℚ) * hr + (B : ℚ) * hs

theorem Regular.sub {r s : ℚ} (hr : Regular ℓ r) (hs : Regular ℓ s) : Regular ℓ (r-s) := by
  obtain ⟨A,B,hB,hr⟩ := hr
  obtain ⟨C,D,hD,hs⟩ := hs
  refine ⟨A*D-C*B, B*D, by rw [Int.cast_mul]; exact mul_ne_zero hB hD, ?_⟩
  push_cast
  linear_combination (D : ℚ) * hr - (B : ℚ) * hs

theorem regular_term {x : ℕ} (hx : ¬ ℓ ∣ x) : Regular ℓ (1/(x:ℚ)^2) := by
  have h : (x : ZMod ℓ) ≠ 0 := mt (ZMod.natCast_eq_zero_iff x ℓ).mp hx
  have h' : x ≠ 0 := by rintro rfl; simp at hx
  refine ⟨1, (x:ℤ)^2, ?_, ?_⟩
  · push_cast
    exact pow_ne_zero _ h
  · push_cast
    field_simp

theorem regular_sum (t : Finset ℕ) (ht : ∀ n ∈ t, ¬ ℓ ∣ n) :
    Regular ℓ (∑ n ∈ t, 1/(n:ℚ)^2) := by
  induction t using Finset.induction_on with
  | empty => simpa using (regular_zero (ℓ := ℓ))
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (regular_term (ht i (Finset.mem_insert_self i t))).add
      (ih fun n hn => ht n (Finset.mem_insert_of_mem hn))

/-- If the difference of two inputs is regular at ℓ, their numerators agree modulo ℓ. -/
theorem numerator_mod {p u m : ℕ} (hm : 0 < m)
    (h : Regular ℓ ((p:ℚ)/(ℓ*m) - (u:ℚ)/(ℓ*m))) : p ≡ u [MOD ℓ] := by
  have hℓ := hp.out.pos
  obtain ⟨A,B,hB,h⟩ := h
  have he : ((p:ℤ)-u)*B = A*ℓ*m := by
    have h' : ((p:ℚ)-u)*B = A*ℓ*m := by
      rw [← sub_div] at h
      field_simp at h
      linarith
    exact_mod_cast h'
  have hz := congrArg (fun j : ℤ => (j : ZMod ℓ)) he
  push_cast at hz
  rw [ZMod.natCast_self, mul_zero, zero_mul] at hz
  rw [← ZMod.natCast_eq_natCast_iff]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hB)

theorem irregular_input {p m : ℕ} (hp' : ¬ ℓ ∣ p) (hm : 0 < m) :
    ¬ Regular ℓ ((p:ℚ)/(ℓ*m)) := by
  intro h
  exact hp' (Nat.modEq_zero_iff_dvd.mp (numerator_mod (p:=p) (u:=0) hm (by simpa)))

/-- Anisotropy of the binary sum of squares over the residue field. -/
theorem binary {x y : ZMod ℓ} (hℓ : ℓ % 4 = 3) (h : x^2 + y^2 = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · simp [hy] at h
    exact ⟨h,hy⟩
  exfalso
  apply (ZMod.exists_sq_eq_neg_one_iff (p:=ℓ)).mp _ hℓ
  refine ⟨x/y, ?_⟩
  rw [← pow_two,div_pow,eq_div_iff (pow_ne_zero _ hy)]
  linear_combination -h

theorem ternary {x y z : ZMod ℓ} (hℓ : ℓ % 4 = 3) (h : x^2 + y^2 + z^2 = 0) :
    (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0) := by
  by_cases hx : x = 0
  · left
    exact ⟨hx,binary hℓ (by simpa [hx] using h)⟩
  by_cases hy : y = 0
  · exact (hx (binary (x:=x) (y:=z) hℓ (by simpa [hy] using h)).1).elim
  by_cases hz : z = 0
  · exact (hx (binary (x:=x) (y:=y) hℓ (by simpa [hz] using h)).1).elim
  exact Or.inr ⟨hx,hy,hz⟩

/-- Strip ℓ once from a root. In the other case leave the root unchanged. -/
def cut (ℓ x : ℕ) := if ℓ ∣ x then x / ℓ else x

def top (ℓ x : ℕ) := if ℓ ∣ x then 1 else ℓ

theorem cut_pos {x : ℕ} (hx : 0 < x) : 0 < cut ℓ x := by
  unfold cut
  split_ifs with h
  · exact Nat.div_pos (Nat.le_of_dvd hx h) hp.out.pos
  exact hx

theorem cut_unit {x : ℕ} (hx : 0 < x) (h : x < ℓ^2) : (cut ℓ x : ZMod ℓ) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  unfold cut
  split_ifs with hd
  · intro h'
    have hh := Nat.mul_dvd_mul_left ℓ h'
    rw [Nat.mul_div_cancel' hd, ← pow_two] at hh
    exact h.not_ge (Nat.le_of_dvd hx hh)
  exact hd

theorem top_zero {x : ℕ} : (top ℓ x : ZMod ℓ) = 0 ↔ ¬ ℓ ∣ x := by
  unfold top
  split_ifs <;> simp_all

theorem cut_frac {x : ℕ} (hx : 0 < x) :
    (ℓ : ℚ)^2 * (1/(x:ℚ)^2) = (top ℓ x:ℚ)^2 / (cut ℓ x:ℚ)^2 := by
  have hℓ := hp.out.pos
  unfold cut top
  split_ifs with hd
  · rw [Nat.cast_div hd (by positivity : (ℓ:ℚ) ≠ 0), Nat.cast_one]
    field_simp
  · ring

/-- The first residue equation, possibly with a nonunit stripped denominator. -/
theorem residue {p m x y z : ℕ} {r : ℚ} (hm : ¬ ℓ ∣ m)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hr : Regular ℓ r)
    (heq : (p:ℚ)/(ℓ*m) = 1/(x:ℚ)^2 + 1/(y:ℚ)^2 + 1/(z:ℚ)^2 + r) :
    ((top ℓ x : ZMod ℓ) * cut ℓ y * cut ℓ z)^2 +
      ((top ℓ y : ZMod ℓ) * cut ℓ x * cut ℓ z)^2 +
      ((top ℓ z : ZMod ℓ) * cut ℓ x * cut ℓ y)^2 = 0 := by
  have hℓ := hp.out.pos
  have hm0 : m ≠ 0 := by intro h; simp [h] at hm
  have hm' : (m:ZMod ℓ) ≠ 0 := mt (ZMod.natCast_eq_zero_iff m ℓ).mp hm
  have hx' := cut_pos (ℓ:=ℓ) hx
  have hy' := cut_pos (ℓ:=ℓ) hy
  have hz' := cut_pos (ℓ:=ℓ) hz
  obtain ⟨A,B,hB,hr⟩ := hr
  have hh := congrArg (fun u : ℚ => (ℓ:ℚ)^2 * u) heq
  rw [mul_add,mul_add,mul_add,cut_frac hx,cut_frac hy,cut_frac hz] at hh
  let T := (top ℓ x * cut ℓ y * cut ℓ z)^2 + (top ℓ y * cut ℓ x * cut ℓ z)^2 +
    (top ℓ z * cut ℓ x * cut ℓ y)^2
  let D := (cut ℓ x * cut ℓ y * cut ℓ z)^2
  have hi : (ℓ:ℤ)*p*D*B = (m:ℤ) * (T*B + (ℓ:ℤ)^2 * D * A) := by
    have hq : (ℓ:ℚ)*p*D*B = (m:ℚ) * (T*B + (ℓ:ℚ)^2 * D * A) := by
      unfold D T
      push_cast
      field_simp at hh
      linear_combination (B : ℚ) * hh + (m:ℚ) * ℓ^2 * (cut ℓ x:ℚ)^2 *
        (cut ℓ y:ℚ)^2 * (cut ℓ z:ℚ)^2 * hr
    exact_mod_cast hq
  have hv := congrArg (fun j : ℤ => (j : ZMod ℓ)) hi
  push_cast at hv
  rw [ZMod.natCast_self] at hv
  have ht : (T:ZMod ℓ) = 0 := by simpa [hm', hB] using hv.symm
  unfold T at ht
  push_cast at ht
  exact ht

/-- With at most three possible multiples, all three are forced. The largest
root x has no assumed valuation bound. -/
theorem three_forced {p m x y z : ℕ} {r : ℚ} (hℓ : ℓ % 4 = 3)
    (hp' : ¬ ℓ ∣ p) (hm : ¬ ℓ ∣ m) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hy' : y < ℓ^2) (hz' : z < ℓ^2) (hr : Regular ℓ r)
    (heq : (p:ℚ)/(ℓ*m) = 1/(x:ℚ)^2 + 1/(y:ℚ)^2 + 1/(z:ℚ)^2 + r) :
    ℓ ∣ x ∧ ℓ ∣ y ∧ ℓ ∣ z := by
  have h := residue hm hx hy hz hr heq
  have hyu := cut_unit hy hy'
  have hzu := cut_unit hz hz'
  rcases ternary hℓ h with ⟨a,b,c⟩|⟨a,b,c⟩
  · have nx : ¬ ℓ ∣ x := top_zero.mp (by simpa [hyu,hzu] using a)
    have hxu : (cut ℓ x : ZMod ℓ) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      simp [cut,nx]
    have ny : ¬ ℓ ∣ y := top_zero.mp (by simpa [hxu,hzu] using b)
    have nz : ¬ ℓ ∣ z := top_zero.mp (by simpa [hxu,hyu] using c)
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at hm)
    exfalso
    apply irregular_input hp' hm0
    rw [heq]
    exact (((regular_term nx).add (regular_term ny)).add (regular_term nz)).add hr
  · exact ⟨by by_contra h; simp [top_zero.mpr h] at a,
           by by_contra h; simp [top_zero.mpr h] at b,
           by by_contra h; simp [top_zero.mpr h] at c⟩

/-- The quadratic congruence for a triple of cofactors. -/
def Equation (ℓ a b c : ℕ) : Prop :=
  ((b:ZMod ℓ)*c)^2 + ((a:ZMod ℓ)*c)^2 + ((a:ZMod ℓ)*b)^2 = 0

theorem cofactor_eq {p m a b c : ℕ} {r : ℚ} (hm : ¬ ℓ ∣ m)
    (hx : 0 < ℓ*a) (hy : 0 < ℓ*b) (hz : 0 < ℓ*c) (hr : Regular ℓ r)
    (heq : (p:ℚ)/(ℓ*m) = 1/((ℓ*a:ℕ):ℚ)^2 + 1/((ℓ*b:ℕ):ℚ)^2 +
      1/((ℓ*c:ℕ):ℚ)^2 + r) : Equation ℓ a b c := by
  have h := residue hm hx hy hz hr heq
  simpa [Equation,top,cut,Nat.mul_div_cancel_left _ hp.out.pos] using h

/-- For fixed b,c, the two solutions for a differ by sign. -/
theorem cofactor_sign {a a' b c : ℕ} (hb : (b:ZMod ℓ) ≠ 0) (hc : (c:ZMod ℓ) ≠ 0)
    (h : Equation ℓ a b c) (h' : Equation ℓ a' b c) :
    (a:ZMod ℓ) = a' ∨ (a:ZMod ℓ) = -a' := by
  unfold Equation at h h'
  have hk : (c:ZMod ℓ)^2 + (b:ZMod ℓ)^2 ≠ 0 := by
    intro hz
    have h0 : ((b:ZMod ℓ)*c)^2 = 0 := by linear_combination h - (a:ZMod ℓ)^2 * hz
    exact pow_ne_zero _ (mul_ne_zero hb hc) h0
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  apply mul_right_cancel₀ hk
  linear_combination h - h'

/-- One bit distinguishes the two possible signs of a residue. -/
def side (ℓ a : ℕ) : ℕ := if (a:ZMod ℓ).val ≤ (-(a:ZMod ℓ)).val then 0 else 1

theorem side_lt (ℓ a : ℕ) : side ℓ a < 2 := by unfold side; split <;> decide

theorem resolve_side {a b : ℕ} (hs : side ℓ a = side ℓ b)
    (h : (a:ZMod ℓ) = b ∨ (a:ZMod ℓ) = -b) : a ≡ b [MOD ℓ] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  rcases h with h|h
  · exact h
  unfold side at hs
  rw [h, neg_neg] at hs
  rw [h]
  apply ZMod.val_injective
  split_ifs at hs <;> omega

omit hp in
theorem recover_nat {a b : ℕ} (hdiv : a / ℓ = b / ℓ) (hmod : a ≡ b [MOD ℓ]) : a = b := by
  calc
    a = a % ℓ + ℓ * (a/ℓ) := (Nat.mod_add_div a ℓ).symm
    _ = b % ℓ + ℓ * (b/ℓ) := by rw [hdiv, show a % ℓ = b % ℓ from hmod]
    _ = b := Nat.mod_add_div _ _

def tail3 (x y z : ℕ) : ℚ := 1/(x:ℚ)^2 + 1/(y:ℚ)^2 + 1/(z:ℚ)^2

/-- The earlier roots can contribute an arbitrary regular rational. -/
def Box (ℓ m X Y Z p : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ x ≤ X ∧ 0 < y ∧ y ≤ Y ∧ 0 < z ∧ z ≤ Z ∧
    Regular ℓ ((p:ℚ)/(ℓ*m) - tail3 x y z)

/-- A witness after division by ℓ, with the residue condition included. -/
structure Data (ℓ m X Y Z p a b c : ℕ) : Prop where
  ha : a ≤ X / ℓ
  hb : b ∈ Finset.Icc 1 (Y/ℓ)
  hc : c ∈ Finset.Icc 1 (Z/ℓ)
  hb' : (b:ZMod ℓ) ≠ 0
  hc' : (c:ZMod ℓ) ≠ 0
  eqn : Equation ℓ a b c
  reg : Regular ℓ ((p:ℚ)/(ℓ*m) - tail3 (ℓ*a) (ℓ*b) (ℓ*c))

theorem box_data {m X Y Z p : ℕ} (hℓ : ℓ % 4 = 3)
    (hp' : ¬ ℓ ∣ p) (hm : ¬ ℓ ∣ m) (hY : Y < ℓ^2) (hZ : Z < ℓ^2)
    (h : Box ℓ m X Y Z p) : ∃ a b c : ℕ, Data ℓ m X Y Z p a b c := by
  obtain ⟨x,y,z,hx,hxX,hy,hyY,hz,hzZ,hr⟩ := h
  have heq : (p:ℚ)/(ℓ*m) = 1/(x:ℚ)^2 + 1/(y:ℚ)^2 + 1/(z:ℚ)^2 +
      ((p:ℚ)/(ℓ*m) - tail3 x y z) := by unfold tail3; ring
  have hcu := cut_unit (ℓ:=ℓ) hz (hzZ.trans_lt hZ)
  have hbu := cut_unit (ℓ:=ℓ) hy (hyY.trans_lt hY)
  obtain ⟨⟨a,rfl⟩, ⟨b,rfl⟩, ⟨c,rfl⟩⟩ :=
    three_forced hℓ hp' hm hx hy hz (hyY.trans_lt hY) (hzZ.trans_lt hZ) hr heq
  refine ⟨a,b,c,?_,?_,?_,?_,?_,cofactor_eq hm hx hy hz hr heq,hr⟩
  · exact (Nat.le_div_iff_mul_le hp.out.pos).mpr (mul_comm a ℓ ▸ hxX)
  · have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hy)
    exact Finset.mem_Icc.mpr ⟨hb,(Nat.le_div_iff_mul_le hp.out.pos).mpr (mul_comm b ℓ ▸ hyY)⟩
  · have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hz)
    exact Finset.mem_Icc.mpr ⟨hc,(Nat.le_div_iff_mul_le hp.out.pos).mpr (mul_comm c ℓ ▸ hzZ)⟩
  · simpa [cut,Nat.mul_div_cancel_left _ hp.out.pos] using hbu
  · simpa [cut,Nat.mul_div_cancel_left _ hp.out.pos] using hcu

/-- Same three roots determine p mod ℓ regardless of the regular part. -/
theorem recover_numerator {p u m x y z : ℕ} (hm : 0 < m)
    (h : Regular ℓ ((p:ℚ)/(ℓ*m) - tail3 x y z))
    (h' : Regular ℓ ((u:ℚ)/(ℓ*m) - tail3 x y z)) : p ≡ u [MOD ℓ] := by
  apply numerator_mod hm
  simpa using h.sub h'

/-- The finite counting form of S. The input cap p < ℓ*B allows a composite
denominator ℓ*m and either admissible window (take B = 2*m). -/
theorem box_count {m X Y Z B : ℕ} (hℓ : ℓ % 4 = 3)
    (hm : ¬ ℓ ∣ m) (hY : Y < ℓ^2) (hZ : Z < ℓ^2)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p < ℓ*B ∧ ¬ ℓ ∣ p ∧ Box ℓ m X Y Z p) :
    P.card ≤ 2 * B * (X / ℓ^2 + 1) * (Y/ℓ) * (Z/ℓ) := by
  have get : ∀ p ∈ P, ∃ a b c : ℕ, Data ℓ m X Y Z p a b c :=
    fun p h => box_data hℓ (hP p h).2.1 hm hY hZ (hP p h).2.2
  choose! a b c hdata using get
  let S := Finset.range 2 ×ˢ Finset.range B ×ˢ Finset.range (X / ℓ^2 + 1) ×ˢ
    Finset.Icc 1 (Y/ℓ) ×ˢ Finset.Icc 1 (Z/ℓ)
  have hc : S.card = 2 * B * (X / ℓ^2 + 1) * (Y/ℓ) * (Z/ℓ) := by
    simp [S, Finset.card_product,Nat.card_Icc,mul_assoc]
  rw [← hc]
  apply Finset.card_le_card_of_injOn (fun p => (side ℓ (a p),p/ℓ,a p/ℓ,b p,c p))
  · intro p hpP
    have hd := hdata p hpP
    have ha : a p / ℓ ≤ X / ℓ^2 := by
      rw [pow_two,← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right hd.ha
    have hb : p / ℓ < B := (Nat.div_lt_iff_lt_mul hp.out.pos).mpr
      ((hP p hpP).1.trans_eq (mul_comm _ _))
    simp only [S,Finset.mem_coe,Finset.mem_product, Finset.mem_range]
    exact ⟨side_lt _ _,hb,Nat.lt_succ_of_le ha,hd.hb,hd.hc⟩
  intro p hpP u huP hsame
  simp only [Prod.mk.injEq] at hsame
  obtain ⟨hs,hd,hq,hb,hc⟩ := hsame
  have dp := hdata p hpP
  have du := hdata u huP
  rw [← hb, ← hc] at du
  have ha := recover_nat hq (resolve_side hs (cofactor_sign dp.hb' dp.hc' dp.eqn du.eqn))
  rw [← ha] at du
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at hm)
  exact recover_nat hd (recover_numerator hm0 dp.reg du.reg)

/-- Largest possible preceding root under the reverse growth inequality. -/
def prev (X : ℕ) := Nat.findGreatest (fun n => n^3 ≤ 4*X^2) (4*X^2)

theorem prev_cube (X : ℕ) : (prev X)^3 ≤ 4*X^2 :=
  Nat.findGreatest_spec (P:=fun n => n^3 ≤ 4*X^2) (Nat.zero_le _) (by simp)

theorem le_prev {y X : ℕ} (h : y^3 ≤ 4*X^2) : y ≤ prev X :=
  Nat.le_findGreatest ((Nat.le_self_pow (by decide : 3 ≠ 0) y).trans h) h

theorem prev_pos {X : ℕ} (h : 0 < X) : 0 < prev X := by
  apply le_prev (y:=1)
  have h1 : 0 < X^2 := by positivity
  omega

theorem prev_nine (X : ℕ) : (prev (prev X))^9 ≤ 4^5*X^4 := by
  calc
    _ = ((prev (prev X))^3)^3 := by ring
    _ ≤ (4*(prev X)^2)^3 := Nat.pow_le_pow_left (prev_cube _) _
    _ = 4^3*((prev X)^3)^2 := by ring
    _ ≤ 4^3*(4*X^2)^2 := by gcongr; exact prev_cube X
    _ = _ := by ring

theorem prev_twentyseven (X : ℕ) : (prev (prev (prev X)))^27 ≤ 4^19*X^8 := by
  calc
    _ = ((prev (prev (prev X)))^3)^9 := by ring
    _ ≤ (4*(prev (prev X))^2)^9 := Nat.pow_le_pow_left (prev_cube _) _
    _ = 4^9*((prev (prev X))^9)^2 := by ring
    _ ≤ 4^9*(4^5*X^4)^2 := by gcongr; exact prev_nine X
    _ = _ := by ring

omit hp in
theorem powers {X : ℕ} (hl : 64 ≤ ℓ) (hX : X^2 ≤ ℓ^5) :
    prev X < ℓ^2 ∧ prev (prev X) < ℓ^2 ∧ prev (prev (prev X)) < ℓ := by
  have h0 : 0 < ℓ := by omega
  refine ⟨?_,?_,?_⟩
  · suffices h : (prev X)^3 < (ℓ^2)^3 from
      lt_of_not_ge (fun h' => h.not_ge (Nat.pow_le_pow_left h' _))
    calc
      _ ≤ 4*X^2 := prev_cube X
      _ ≤ 4*ℓ^5 := by gcongr
      _ < ℓ*ℓ^5 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = _ := by ring
  · suffices h : (prev (prev X))^9 < (ℓ^2)^9 from
      lt_of_not_ge (fun h' => h.not_ge (Nat.pow_le_pow_left h' _))
    have hl' : 4^5 < ℓ^8 := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left hl _)
    calc
      _ ≤ 4^5*X^4 := prev_nine X
      _ = 4^5*(X^2)^2 := by ring
      _ ≤ 4^5*(ℓ^5)^2 := by gcongr
      _ < ℓ^8*(ℓ^5)^2 := Nat.mul_lt_mul_of_pos_right hl' (by positivity)
      _ = _ := by ring
  · suffices h : (prev (prev (prev X)))^27 < ℓ^27 from
      lt_of_not_ge (fun h' => h.not_ge (Nat.pow_le_pow_left h' _))
    have hl' : 4^19 < ℓ^7 := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left hl _)
    calc
      _ ≤ 4^19*X^8 := prev_twentyseven X
      _ = 4^19*(X^2)^4 := by ring
      _ ≤ 4^19*(ℓ^5)^4 := by gcongr
      _ < ℓ^7*(ℓ^5)^4 := Nat.mul_lt_mul_of_pos_right hl' (by positivity)
      _ = _ := by ring

def total (t : Finset ℕ) : ℚ := ∑ n ∈ t, 1/(n:ℚ)^2

/-- A finite word obeying ordinary greedy growth, in arbitrary order. -/
structure Word (t : Finset ℕ) (X : ℕ) : Prop where
  bounds : ∀ n ∈ t, 0 < n ∧ n ≤ X
  growth : ∀ i ∈ t, ∀ j ∈ t, i < j → i^3 ≤ 4*j^2

/-- Peel off the largest root. The empty word uses a harmless dummy root 1
with regular correction −1. -/
theorem peel {X : ℕ} {t : Finset ℕ} (hX : 0 < X) (ht : Word t X) :
    ∃ (x : ℕ) (u : Finset ℕ), 0 < x ∧ x ≤ X ∧ Word u (prev X) ∧
      Regular ℓ (total t - (1/(x:ℚ)^2 + total u)) := by
  rcases t.eq_empty_or_nonempty with h|h
  · subst t
    refine ⟨1,∅,by decide,hX,⟨by simp,by simp⟩,?_⟩
    simpa [total] using (regular_zero (ℓ:=ℓ)).sub (regular_term hp.out.not_dvd_one)
  let x := t.max' h
  have hmem : x ∈ t := t.max'_mem h
  obtain ⟨hx,hxX⟩ := ht.bounds _ hmem
  refine ⟨x,t.erase x,hx,hxX,⟨?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨hne,hit⟩ := Finset.mem_erase.mp hi
    have hil : i < x := lt_of_le_of_ne (t.le_max' i hit) hne
    refine ⟨(ht.bounds _ hit).1,le_prev ((ht.growth _ hit _ hmem hil).trans ?_)⟩
    gcongr
  · exact fun i hi j hj => ht.growth _ (Finset.mem_of_mem_erase hi) _
      (Finset.mem_of_mem_erase hj)
  · unfold total
    rw [Finset.add_sum_erase t (fun n : ℕ => 1/(n:ℚ)^2) hmem, sub_self]
    exact regular_zero

theorem word_box {m X p : ℕ} {t : Finset ℕ} (hX : 0 < X)
    (hprev : prev (prev (prev X)) < ℓ) (ht : Word t X)
    (h : (p:ℚ)/(ℓ*m) = total t) : Box ℓ m X (prev X) (prev (prev X)) p := by
  obtain ⟨x,u,hx,hxX,hu,h1⟩ := peel (ℓ:=ℓ) hX ht
  obtain ⟨y,v,hy,hyY,hv,h2⟩ := peel (ℓ:=ℓ) (prev_pos hX) hu
  obtain ⟨z,w,hz,hzZ,hw,h3⟩ := peel (ℓ:=ℓ) (prev_pos (prev_pos hX)) hv
  have h4 : Regular ℓ (total w) := regular_sum w (by
    intro n hn hd
    obtain ⟨hn0,hn'⟩ := hw.bounds _ hn
    exact (hn'.trans_lt hprev).not_ge (Nat.le_of_dvd hn0 hd))
  refine ⟨x,y,z,hx,hxX,hy,hyY,hz,hzZ,?_⟩
  rw [h]
  convert ((h1.add h2).add h3).add h4 using 1
  unfold tail3
  ring

/-- A short word cannot occur unless ℓ⁹ ≤ 4⁵ X⁴. -/
theorem lower_bound {m X p : ℕ} {t : Finset ℕ} (hℓ : ℓ % 4 = 3) (hl : 64 ≤ ℓ)
    (hm : ¬ ℓ ∣ m) (hp' : ¬ ℓ ∣ p) (hX : 0 < X) (hX' : X^2 ≤ ℓ^5)
    (ht : Word t X) (h : (p:ℚ)/(ℓ*m) = total t) : ℓ^9 ≤ 4^5*X^4 := by
  obtain ⟨hY,hZ,hW⟩ := powers hl hX'
  obtain ⟨a,b,c,hd⟩ := box_data hℓ hp' hm hY hZ (word_box hX hW ht h)
  obtain ⟨hc,hc'⟩ := Finset.mem_Icc.mp hd.hc
  have hle := (Nat.le_div_iff_mul_le hp.out.pos).mp (hc.trans hc')
  rw [one_mul] at hle
  exact (Nat.pow_le_pow_left hle 9).trans (prev_nine X)

/-- Counting S for all ordinary-growth words on a single denominator. -/
theorem word_count {m X B : ℕ} (hℓ : ℓ % 4 = 3) (hl : 64 ≤ ℓ) (hm : ¬ ℓ ∣ m)
    (hX : 0 < X) (hX' : X^2 ≤ ℓ^5) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p < ℓ*B ∧ ¬ ℓ ∣ p ∧
      ∃ t : Finset ℕ, Word t X ∧ (p:ℚ)/(ℓ*m) = total t) :
    P.card ≤ 2 * B * (X / ℓ^2 + 1) * (prev X/ℓ) * (prev (prev X)/ℓ) := by
  obtain ⟨hY,hZ,hW⟩ := powers hl hX'
  apply box_count hℓ hm hY hZ
  intro p hpP
  obtain ⟨h1,h2,t,ht,heq⟩ := hP p hpP
  exact ⟨h1,h2,word_box hX hW ht heq⟩

omit hp in
theorem count_power {X B C : ℕ} (hX : ℓ^2 ≤ X)
    (hn : C ≤ 2 * B * (X / ℓ^2 + 1) * (prev X/ℓ) * (prev (prev X)/ℓ)) :
    C^9 * ℓ^36 ≤ 4^17 * B^9 * X^19 := by
  have ha : (X/ℓ^2+1)*ℓ^2 ≤ 2*X := by
    rw [add_mul,one_mul]
    linarith only [hX,Nat.div_mul_le_self X (ℓ^2)]
  have hb := Nat.div_mul_le_self (prev X) ℓ
  have hc := Nat.div_mul_le_self (prev (prev X)) ℓ
  have h : C*ℓ^4 ≤ 4 * B * X * prev X * prev (prev X) := by
    calc
      _ ≤ (2*B*(X/ℓ^2+1)*(prev X/ℓ)*(prev (prev X)/ℓ))*ℓ^4 := by gcongr
      _ = 2*B*((X/ℓ^2+1)*ℓ^2)*(prev X/ℓ*ℓ)*(prev (prev X)/ℓ*ℓ) := by ring
      _ ≤ 2*B*(2*X)*(prev X)*(prev (prev X)) := by gcongr
      _ = _ := by ring
  calc
    _ = (C*ℓ^4)^9 := by ring
    _ ≤ (4 * B * X * prev X * prev (prev X))^9 := Nat.pow_le_pow_left h _
    _ = (4 * B * X)^9 * ((prev X)^3)^3 * (prev (prev X))^9 := by ring
    _ ≤ (4 * B * X)^9 * (4 * X^2)^3 * (4^5 * X^4) := by
      have h1 := prev_cube X
      have h2 := prev_nine X
      gcongr
    _ = _ := by ring

/-- Integer form of the finite S bound. For B fixed the exponent of X is 19/9
and the saving in ℓ is ℓ⁴. -/
theorem slice_power {m X B : ℕ} (hℓ : ℓ % 4 = 3) (hl : 64 ≤ ℓ) (hm : ¬ ℓ ∣ m)
    (hX : ℓ^2 ≤ X) (hX' : X^2 ≤ ℓ^5) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p < ℓ*B ∧ ¬ ℓ ∣ p ∧
      ∃ t : Finset ℕ, Word t X ∧ (p:ℚ)/(ℓ*m) = total t) :
    P.card^9 * ℓ^36 ≤ 4^17 * B^9 * X^19 := by
  have h0 : 0 < X := lt_of_lt_of_le (pow_pos hp.out.pos 2) hX
  exact count_power hX (word_count hℓ hl hm h0 hX' P hP)

/-- An ordinary finite greedy word of roots at least 4. -/
structure Ordinary (t : Finset ℕ) (X : ℕ) : Prop where
  bounds : ∀ n ∈ t, 4 ≤ n ∧ n ≤ X
  tail : ∀ n ∈ t, (∑ k ∈ t.filter (fun k => n ≤ k), 1/(k:ℚ)^2) < 1/((n:ℚ)-1)^2

theorem pair_growth {x y : ℚ} (hx : 4 ≤ x) (hy : 0 < y)
    (h : 1/x^2 + 1/y^2 < 1/(x-1)^2) : x^3 ≤ 4*y^2 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x-1 := by linarith
  field_simp at h
  have hh : x * (2*x-1) ≤ 4*(x-1)^2 := by nlinarith
  apply le_of_mul_le_mul_right _ (pow_pos hx1 2)
  calc
    _ ≤ x*(2*x-1)*y^2 := by linarith only [mul_lt_mul_of_pos_left h hx0]
    _ ≤ (4*(x-1)^2)*y^2 := by gcongr
    _ = _ := by ring

theorem Ordinary.word {X : ℕ} {t : Finset ℕ} (ht : Ordinary t X) : Word t X := by
  refine ⟨fun n hn => ⟨lt_of_lt_of_le (by decide) (ht.bounds n hn).1,(ht.bounds n hn).2⟩,?_⟩
  intro i hi j hj hij
  have hsub : ({i,j} : Finset ℕ) ⊆ t.filter (fun k => i ≤ k) := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨hi, le_rfl⟩
    · exact Finset.mem_filter.mpr ⟨hj, hij.le⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun k : ℕ => 1/(k:ℚ)^2) hsub (by intros; positivity)
  have hsum := lt_of_le_of_lt hle (ht.tail i hi)
  simp only [Finset.sum_insert (show i ∉ ({j} : Finset ℕ) by simpa using hij.ne),
    Finset.sum_singleton] at hsum
  have hi4 : 4 ≤ (i:ℚ) := by exact_mod_cast (ht.bounds i hi).1
  have hj0 : 0 < (j:ℚ) := by exact_mod_cast (Nat.zero_le i).trans_lt hij
  exact_mod_cast pair_growth hi4 hj0 hsum

/-- In particular the 7/3 cutoff leaves at most O(ℓ^(25/27)) numerators. -/
theorem ordinary_seven_thirds {X : ℕ} (hℓ : ℓ % 4 = 3) (hl : 64 ≤ ℓ)
    (hX : ℓ^2 ≤ X) (hX' : X^3 ≤ ℓ^7) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 0 < p ∧ p < ℓ ∧
      ∃ t : Finset ℕ, Ordinary t X ∧ (p:ℚ)/ℓ = total t) :
    P.card^27 ≤ 4^51 * ℓ^25 := by
  have hx2 : X^2 ≤ ℓ^5 := by
    by_contra! h
    have ht : (ℓ^5)^3 < (X^2)^3 := Nat.pow_lt_pow_left h (by decide)
    have ha : ℓ^14 ≤ ℓ^15 := Nat.pow_le_pow_right hp.out.pos (by decide)
    apply ht.not_ge
    calc
      _ = (X^3)^2 := by ring
      _ ≤ (ℓ^7)^2 := Nat.pow_le_pow_left hX' _
      _ = ℓ^14 := by ring
      _ ≤ ℓ^15 := ha
      _ = _ := by ring
  have h := slice_power (m:=1) (B:=1) hℓ hl hp.out.not_dvd_one hX hx2 P (by
    intro p hpP
    obtain ⟨hp0,hpl,t,ht,heq⟩ := hP p hpP
    refine ⟨by simpa using hpl, fun hd => hpl.not_ge (Nat.le_of_dvd hp0 hd),t,ht.word,?_⟩
    simpa using heq)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.out.pos 108)
  calc
    _ = (P.card^9 * ℓ^36)^3 := by ring
    _ ≤ (4^17 * 1^9 * X^19)^3 := Nat.pow_le_pow_left h _
    _ = 4^51 * (X^3)^19 := by ring
    _ ≤ 4^51 * (ℓ^7)^19 := by gcongr
    _ = _ := by ring

/-- If a regular rational times ℓ^k times an integer is an integer, the
resulting integer vanishes modulo ℓ^k. -/
theorem Regular.zero_residue {r : ℚ} {k : ℕ} {C D : ℤ} (hr : Regular ℓ r)
    (h : r*(ℓ:ℚ)^k*D = (C:ℚ)) : (C : ZMod (ℓ^k)) = 0 := by
  obtain ⟨A,B,hB,hr⟩ := hr
  have hu : IsUnit (B : ZMod (ℓ^k)) := by
    apply (ZMod.coe_int_isUnit_iff_isCoprime _ _).mpr
    rw [Nat.cast_pow]
    exact ((ZMod.coe_int_isUnit_iff_isCoprime _ _).mp (isUnit_iff_ne_zero.mpr hB)).pow_left
  have hi : C*B = A*(ℓ:ℤ)^k*D := by
    have hq : (C:ℚ)*B = A*(ℓ:ℚ)^k*D := by rw [← h,← hr]; ring
    exact_mod_cast hq
  have hz := congrArg (fun j : ℤ => (j : ZMod (ℓ^k))) hi
  push_cast at hz
  rw [← Nat.cast_pow, ZMod.natCast_self,mul_zero,zero_mul] at hz
  apply hu.mul_right_cancel
  rwa [zero_mul]

/-- Two candidate pivot roots d*a and d*b agree in square modulo ℓ^(2(e−t))
after stripping all common factors in d, whenever ℓ^e divides d and the
remaining difference has denominator valuation at most 2t. -/
theorem pivot_difference {d a b e t : ℕ} (ht : t ≤ e)
    (hd : ℓ^e ∣ d) (hd0 : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hr : Regular ℓ ((ℓ:ℚ)^(2*t)*(1/((d:ℚ)*a)^2 - 1/((d:ℚ)*b)^2))) :
    a^2 ≡ b^2 [MOD ℓ^(2*(e-t))] := by
  obtain ⟨v,hv⟩ := hd
  have hl0 := hp.out.pos
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv; omega)
  have hh := hr.zero_residue (k:=2*(e-t)) (C:=(b:ℤ)^2-(a:ℤ)^2)
    (D:=((v:ℤ)*a*b)^2) (by
      push_cast
      rw [hv]
      push_cast
      rw [mul_right_comm ((ℓ:ℚ)^(2*t)), ← pow_add,
        show 2*t+2*(e-t) = 2*e by omega, mul_comm 2 e, pow_mul]
      field_simp)
  push_cast at hh
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow]
  exact (sub_eq_zero.mp hh).symm

open Erdos282

/-- The upstream word has stopped by time t and its positive pre-step
remainders through that time are all at least 1/X². At termination the
smallest such remainder is exactly the last reciprocal square. -/
def Stops (A : Set ℕ) (x : ℚ) (X t : ℕ) : Prop :=
  greedyUnitFractionRem A x t = 0 ∧ (x = 0 ∨ 1/(X:ℚ)^2 ≤ x) ∧
  ∀ i < t, greedyUnitFractionRem A x i = 0 ∨ 1/(X:ℚ)^2 ≤ greedyUnitFractionRem A x i

/-- A state in which the ordinary interval rule can be used. -/
structure State (A : Set ℕ) (x : ℚ) (k : ℕ) : Prop where
  large : 3 ≤ k
  sq : A ⊆ {n | IsSquare n}
  avail : ∀ j : ℕ, k < j → j^2 ∈ A
  nonneg : 0 ≤ x
  small : x < 1/(k:ℚ)^2

/-- The least eligible root exists and leaves another ordinary state.
The minimum argument follows the upstream recursion and OMA.step. -/
theorem next_root {A : Set ℕ} {x : ℚ} {k X : ℕ} (h : State A x k)
    (hx : 0 < x) (hX : 0 < X) (hb : 1/(X:ℚ)^2 ≤ x) :
    ∃ n : ℕ, k < n ∧ n ≤ X ∧
      sInf {d : ℕ | d ∈ A ∧ 1/x ≤ (d:ℚ)} = n^2 ∧
      x < 1/((n:ℚ)-1)^2 ∧ State (A \ {n^2}) (x-1/(n:ℚ)^2) n := by
  have hk := h.large
  have hk0 : 0 < (k:ℚ) := by exact_mod_cast (show 0 < k by omega)
  have htest : ∀ j : ℕ, 0 < j → (1/x ≤ (j:ℚ)^2 ↔ 1/(j:ℚ)^2 ≤ x) := by
    intro j hj
    rw [div_le_iff₀ hx, mul_comm, div_le_iff₀ (by positivity)]
  have hkX : k < X := by
    by_contra! h'
    have h1 : 1/(k:ℚ)^2 ≤ 1/(X:ℚ)^2 := by gcongr
    exact h.small.not_ge (h1.trans hb)
  let T : Set ℕ := {d : ℕ | d ∈ A ∧ 1/x ≤ (d:ℚ)}
  have hmem : X^2 ∈ T := ⟨h.avail X hkX, by rw [Nat.cast_pow]; exact (htest _ hX).mpr hb⟩
  obtain ⟨hd,hd'⟩ := show sInf T ∈ T from Nat.sInf_mem ⟨_,hmem⟩
  obtain ⟨n,hn⟩ := h.sq hd
  rw [← pow_two] at hn
  rw [hn,Nat.cast_pow] at hd'
  have hkn : k < n := by
    by_contra! h'
    have hs : (n:ℚ)^2 ≤ (k:ℚ)^2 := by gcongr
    exact h.small.not_ge ((htest k (by omega)).mp (hd'.trans hs))
  have hnX : n ≤ X := by
    have h1 : sInf T ≤ X^2 := Nat.sInf_le hmem
    rw [hn] at h1
    exact le_of_not_gt (fun h2 => h1.not_gt (Nat.pow_lt_pow_left h2 (by decide)))
  have hprev : x < 1/((n:ℚ)-1)^2 := by
    by_contra! h'
    have h1 : k < n-1 := by
      by_contra! hh
      have he : n = k+1 := by omega
      rw [he,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at h'
      exact h.small.not_ge h'
    have h2 : sInf T ≤ (n-1)^2 := by
      apply Nat.sInf_le
      refine ⟨h.avail _ h1,?_⟩
      rw [Nat.cast_pow, htest _ (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      exact h'
    rw [hn] at h2
    exact h2.not_gt (Nat.pow_lt_pow_left (by omega) (by decide))
  refine ⟨n,hkn,hnX,hn,hprev,by omega,fun i hi => h.sq hi.1,?_,?_,?_⟩
  · intro i hi
    exact ⟨h.avail _ (hkn.trans hi), (Nat.pow_lt_pow_left hi (by decide : 2 ≠ 0)).ne'⟩
  · exact sub_nonneg.mpr ((htest n (by omega)).mp hd')
  · have hn4 : 4 ≤ (n:ℚ) := by exact_mod_cast (show 4 ≤ n by omega)
    have hn0 : 0 < (n:ℚ) := by linarith
    have hn1 : 0 < (n:ℚ)-1 := by linarith
    have h2 : 1/((n:ℚ)-1)^2 < 2/(n:ℚ)^2 := by field_simp; nlinarith
    rw [show (2:ℚ)/(n:ℚ)^2 = 1/(n:ℚ)^2 + 1/(n:ℚ)^2 by ring] at h2
    linarith only [h2,hprev]

def Represents (x : ℚ) (k X : ℕ) : Prop :=
  ∃ s : Finset ℕ, Ordinary s X ∧ (∀ i ∈ s, k < i) ∧ x = total s

theorem represents_zero (k X : ℕ) : Represents 0 k X :=
  ⟨∅,⟨by simp,by simp⟩,by simp,by simp [total]⟩

theorem prepend {n k X : ℕ} {x : ℚ} (hk : 3 ≤ k) (hkn : k < n) (hnX : n ≤ X)
    (hx : x < 1/((n:ℚ)-1)^2) (h : Represents (x-1/(n:ℚ)^2) n X) :
    Represents x k X := by
  obtain ⟨s,hs,hg,heq⟩ := h
  have hn : n ∉ s := fun h => (hg n h).false
  have hsum : x = total (insert n s) := by
    unfold total at *
    rw [Finset.sum_insert hn,← heq]
    ring
  refine ⟨insert n s,⟨?_,?_⟩,?_,hsum⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨by omega,hnX⟩
    · exact hs.bounds i hi
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · have hall : ∀ j ∈ insert i s, i ≤ j := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact le_rfl
        · exact (hg j hj).le
      rw [Finset.filter_true_of_mem hall]
      rw [hsum] at hx
      exact hx
    · rw [Finset.filter_insert,if_neg (hg i hi).not_ge]
      exact hs.tail _ hi
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hkn
    · exact hkn.trans (hg _ hi)

/-- Every upstream stop in an ordinary state yields a finite ordinary word. -/
theorem stopped_word {x : ℚ} {A : Set ℕ} {k X t : ℕ} (hs : State A x k)
    (hX : 0 < X) (ht : Stops A x X t) : Represents x k X := by
  induction t generalizing A x k with
  | _ =>
    by_cases hz : x = 0
    · rw [hz]; exact represents_zero _ _
    have hx := lt_of_le_of_ne hs.nonneg (Ne.symm hz)
    obtain ⟨n,hkn,hnX,hmin,hprev,hnext⟩ := next_root hs hx hX (ht.2.1.resolve_left hz)
    apply prepend hs.large hkn hnX hprev
    obtain ⟨hend,_hzero,hbound⟩ := ht
    rw [greedyUnitFractionRem,if_neg hx.not_ge] at hend
    simp only [hmin,Nat.cast_pow] at hend
    first
    | rw [hend]; exact represents_zero _ _
    | rename_i t ih
      apply ih hnext
      refine ⟨hend,?_,?_⟩
      · have h0 := hbound 0 (Nat.zero_lt_succ t)
        simpa only [greedyUnitFractionRem,if_neg hx.not_ge,hmin,Nat.cast_pow] using h0
      · intro i hi
        have hi' := hbound (i+1) (Nat.succ_lt_succ hi)
        have hstep : greedyUnitFractionRem A x (i+1) =
            greedyUnitFractionRem (A \ {n^2}) (x-1/(n:ℚ)^2) i := by
          rw [greedyUnitFractionRem,if_neg hx.not_ge]
          simp only [hmin,Nat.cast_pow]
        rwa [hstep] at hi'

/-- Specialization of the upstream stop to the initial interval below 1/9. -/
theorem initial_word {x : ℚ} {X t : ℕ} (hx : 0 ≤ x) (hx' : x < 1/9)
    (hX : 0 < X) (ht : Stops {n | IsSquare n} x X t) :
    ∃ s : Finset ℕ, Ordinary s X ∧ x = total s := by
  have hs : State {n | IsSquare n} x 3 :=
    ⟨le_rfl,Set.Subset.rfl,fun i _ => ⟨i,pow_two _⟩,hx,by norm_num; exact hx'⟩
  obtain ⟨s,hw,_,he⟩ := stopped_word hs hX ht
  exact ⟨s,hw,he⟩

/-- Explicit S count with the upstream recursion. It covers the whole
interval [1/20,1/12] and allows denominators ℓ*m in this interval. -/
theorem upstream_count {m X : ℕ} (hℓ : ℓ % 4 = 3) (hl : 64 ≤ ℓ) (hm : ¬ ℓ ∣ m)
    (hX : ℓ^2 ≤ X) (hX' : X^2 ≤ ℓ^5) (P : Finset ℕ)
    (hP : ∀ p ∈ P, ¬ ℓ ∣ p ∧ (p:ℚ)/(ℓ*m) < 1/9 ∧
      ∃ t, Stops {n | IsSquare n} ((p:ℚ)/(ℓ*m)) X t) :
    P.card^9 * ℓ^36 ≤ 4^17 * m^9 * X^19 := by
  have hx0 := lt_of_lt_of_le (pow_pos hp.out.pos 2) hX
  have hℓ0 := hp.out.pos
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at hm)
  apply slice_power hℓ hl hm hX hX'
  intro p hpP
  obtain ⟨h1,h2,t,ht⟩ := hP p hpP
  obtain ⟨s,hs,he⟩ := initial_word (by positivity) h2 hx0 ht
  refine ⟨?_,h1,s,hs.word,he⟩
  have h3 : (p:ℚ)/(ℓ*m) < 1 := h2.trans (by norm_num)
  rw [div_lt_iff₀ (by positivity),one_mul] at h3
  exact_mod_cast h3

/-- For p/ℓ in the target interval and X³ ≤ ℓ⁷, the finite count has
the exponent 25/27. The hypothesis on the input keeps only the upper endpoint. -/
theorem upstream_seven_thirds {X : ℕ} (hℓ : ℓ % 4 = 3) (hl : 64 ≤ ℓ)
    (hX : ℓ^2 ≤ X) (hX' : X^3 ≤ ℓ^7) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 0 < p ∧ (p:ℚ)/ℓ ≤ 1/12 ∧
      ∃ t, Stops {n | IsSquare n} ((p:ℚ)/ℓ) X t) :
    P.card^27 ≤ 4^51 * ℓ^25 := by
  have hx0 := lt_of_lt_of_le (pow_pos hp.out.pos 2) hX
  have hℓ0 := hp.out.pos
  apply ordinary_seven_thirds hℓ hl hX hX'
  intro p hpP
  obtain ⟨h1,h2,t,ht⟩ := hP p hpP
  obtain ⟨s,hs,he⟩ := initial_word (by positivity) (h2.trans_lt (by norm_num)) hx0 ht
  refine ⟨h1,?_,s,hs,he⟩
  have h3 : (p:ℚ)/ℓ < 1 := h2.trans_lt (by norm_num)
  rw [div_lt_iff₀ (by positivity),one_mul] at h3
  exact_mod_cast h3

end OMA.PrimeSlice
