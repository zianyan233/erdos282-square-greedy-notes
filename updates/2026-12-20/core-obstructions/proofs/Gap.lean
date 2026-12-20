import Height

/-!
# The constant-gap obstruction over the rationals

Two consecutive equal gaps force their common value to be a rational square.
This uses the denominator of z + 1/z - 1 at z = n²/k. After clearing the
fixed denominators, the resulting difference of integer squares cannot
stay constant as the roots grow.
-/

open SqHeight
namespace SqGap

def gap (n : ℕ) (r : ℚ) : ℚ := (n:ℚ)^2 - 1/r

theorem denom {z w : ℚ} (p : 0 < z) (h : w^2 = z + 1/z - 1) :
    ((w.den:ℤ)^2) = z.num * z.den := by
  let a := z.num
  let b := (z.den : ℤ)
  have ap : 0 < a := Rat.num_pos.mpr p
  have bp : 0 < b := by unfold b; exact_mod_cast z.den_pos
  have co : IsCoprime a b := z.isCoprime_num_den
  have c : IsCoprime (a^2+b^2) (a*b) := by
    rw [sq,sq]
    apply IsCoprime.mul_right
    · rw [add_comm]; exact (co.symm.mul_left co.symm).add_mul_left_left _
    · exact (co.mul_left co).add_mul_left_left _
  have cop : IsCoprime (a^2+b^2-a*b) (a*b) := by
    simpa only [mul_neg_one,sub_eq_add_neg] using c.add_mul_left_left (-1)
  have eq : w^2 = (((a^2+b^2-a*b:ℤ):ℚ)/((a*b:ℤ):ℚ)) := by
    have e : z = (a:ℚ)/b := by unfold a b; rw [Int.cast_natCast,z.num_div_den]
    rw [h,e]; push_cast; field_simp
  have j := Rat.den_div_eq_of_coprime (mul_pos ap bp) (Int.isCoprime_iff_nat_coprime.mp cop)
  rw [← eq, Rat.den_pow, Nat.cast_pow] at j
  exact j

theorem commonSquare {k n m : ℚ} (hk : 0 < k) (hn : 0 < n)
    (eq : k*m^2 = n^4-k*n^2+k^2) : ∃ s : ℚ, 0 < s ∧ s^2 = k := by
  let z := n^2/k
  let w := m/n
  have h : w^2 = z + 1/z - 1 := by
    unfold w z
    field_simp
    linarith
  have pos : 0 < z := by unfold z; positivity
  have d : (w.den:ℚ)^2 = (z.num:ℚ)*z.den := by exact_mod_cast denom pos h
  have a := z.den_pos
  have b := w.den_pos
  refine ⟨n*z.den/w.den,by positivity,?_⟩
  rw [div_pow,d,← z.mul_den_eq_num]
  unfold z
  field_simp

theorem constantImpossible {n : ℕ → ℕ} {k : ℚ} (hk : 0 < k) (np : 0 < n 0)
    (inc : StrictMono n)
    (h : ∀ i, k*(n (i+1):ℚ)^2 = (n i:ℚ)^4-k*(n i:ℚ)^2+k^2) : False := by
  obtain ⟨s,sp,sq⟩ := commonSquare hk (by exact_mod_cast np : (0:ℚ) < n 0) (h 0)
  let a := s.num
  let b := (s.den:ℤ)
  have ap : 0 < a := Rat.num_pos.mpr sp
  have bp : 0 < b := by unfold b; exact_mod_cast s.den_pos
  have kq : k * (b:ℚ)^2 = (a:ℚ)^2 := by
    unfold a b
    rw [← sq, Int.cast_natCast, ← mul_pow, Rat.mul_den_eq_num]
  obtain ⟨i,hi⟩ := exists_nat_gt (3*a^4+a^2 : ℤ)
  let X : ℤ := 2*a*b*(n (i+1):ℤ)
  let Y : ℤ := 2*b^2*(n i:ℤ)^2-a^2
  have id : X^2-Y^2 = 3*a^4 := by
    apply Int.cast_injective (α := ℚ)
    unfold X Y
    push_cast
    linear_combination 4 * (b:ℚ)^4 * h i +
      (-4*(b:ℚ)^2*(n i:ℚ)^2 + 4*(b:ℚ)^2*k + 4*(a:ℚ)^2 -
        4*(b:ℚ)^2*(n (i+1):ℚ)^2) * kq
  have xp : 0 ≤ X := by unfold X; positivity
  have yl : 3*a^4 < Y := by
    have ni : (i:ℤ) ≤ n i := by exact_mod_cast (show i ≤ n i from inc.id_le i)
    have nb : (n i:ℤ) ≤ b*n i := by nlinarith
    unfold Y; nlinarith [show (n i:ℤ) ≤ (b*n i)^2 by nlinarith]
  have yp : 0 < Y := lt_trans (by positivity) yl
  have l : Y < X := by nlinarith [show (0:ℤ) < 3*a^4 by positivity]
  nlinarith

theorem subHeight {n : ℕ} (hn : 0 < n) (x : ℚ) :
    ht (x - 1/(n:ℚ)^2) ≤ 2 * ht x * n^2 := by
  let u : ℤ := x.num * n^2 - x.den
  let v : ℤ := x.den * (n:ℤ)^2
  have xd := x.den_pos
  have eq : (u:ℚ) = (x - 1/(n:ℚ)^2)*v := by
    unfold u v; push_cast
    rw [← x.mul_den_eq_num]; field_simp
  apply (pairLe eq (by unfold v; positivity)).trans
  have ns : (1:ℚ) ≤ (n:ℚ)^2 := one_le_pow₀ (by exact_mod_cast hn)
  have a := mul_le_mul_of_nonneg_right (numLe x) (sq_nonneg (n:ℚ))
  have b := mul_le_mul_of_nonneg_right (denLe x) (sq_nonneg (n:ℚ))
  have c := mul_le_mul_of_nonneg_left ns (htPos x).le
  unfold u v; push_cast
  apply max_le
  · apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg (n:ℚ)),
      abs_of_nonneg (Nat.cast_nonneg x.den : (0:ℚ) ≤ x.den)]
    linarith [denLe x]
  · rw [abs_of_nonneg (by positivity : (0:ℚ) ≤ x.den * (n:ℚ)^2)]
    linarith [htPos x]

/-- A small tail with quadratic growth in height has only bounded-height gaps. -/
theorem gapBound {n m : ℕ} {x y C D : ℚ} (np : 0 < n)
    (px : 0 < x) (py : 0 < y) (eq : x - 1/(n:ℚ)^2 = y)
    (sm : x*n^2 ≤ 4) (sm' : y*m^2 ≤ 4)
    (c : 0 < C) (d : 0 < D)
    (g : ht x ^ 2 ≤ C * ht y) (u : (n:ℚ)^2 ≤ D*m) :
    0 < gap n x ∧ ht (gap n x) ≤ (4*D^2+1)*(8*C) := by
  have xp := htPos x
  have h : ht x ≤ 2*C*n^2 := by
    apply le_of_mul_le_mul_left _ xp
    have z := subHeight np x
    rw [eq] at z
    linarith [mul_le_mul_of_nonneg_left z c.le]
  have rn : (x.num:ℚ) ≤ 8*C := by
    rw [← x.mul_den_eq_num]
    linarith [mul_le_mul_of_nonneg_left ((denLe x).trans h) px.le,
      mul_le_mul_of_nonneg_left sm c.le]
  have gp : gap n x * x = (n:ℚ)^2*y := by
    unfold gap; rw [← eq]; field_simp
  have pos : 0 < gap n x := pos_of_mul_pos_left (by rw [gp]; positivity) px.le
  have bd : gap n x ≤ 4*D^2 := by
    have yn : y*(n:ℚ)^4 ≤ 4*D^2 := by
      have t := pow_le_pow_left₀ (sq_nonneg _) u 2
      rw [mul_pow,← pow_mul, show (2:ℕ)*2 = 4 by decide] at t
      linarith [mul_le_mul_of_nonneg_left t py.le,
        mul_le_mul_of_nonneg_left sm' (sq_nonneg D)]
    have xn : (1:ℚ) ≤ x*n^2 :=
      (div_le_iff₀ (by positivity : (0:ℚ) < (n:ℚ)^2)).mp (by linarith)
    calc
      gap n x ≤ gap n x * (x*n^2) := le_mul_of_one_le_right pos.le xn
      _ = y * (n:ℚ)^4 := by rw [← mul_assoc,gp]; ring
      _ ≤ _ := yn
  refine ⟨pos,?_⟩
  have pn := Rat.num_pos.mpr px
  have qn : (0:ℚ) < (x.num:ℚ) := by exact_mod_cast pn
  have link : (((n:ℤ)^2*x.num-x.den:ℤ):ℚ) = gap n x*x.num := by
    unfold gap; push_cast
    rw [← x.mul_den_eq_num]; field_simp
  apply (pairLe link pn.ne').trans
  rw [link,abs_of_pos (mul_pos pos qn),abs_of_pos qn]
  exact max_le (mul_le_mul (by linarith) rn qn.le (by positivity))
    (by nlinarith [mul_nonneg (sq_nonneg D) c.le])

/-- Elementary finiteness of bounded-height rationals. -/
theorem repeated {K : ℚ} {z : ℕ → ℚ} (h : ∀ i, ht (z i) ≤ K) :
    ∃ k : ℚ, Set.Infinite {i | z i = k} := by
  obtain ⟨N,hN⟩ := exists_nat_gt K
  let S := Set.Icc (-(N:ℤ)) (N:ℤ)
  let T := Set.Iic N
  have _ : Finite S := (Set.finite_Icc _ _).to_subtype
  have _ : Finite T := (Set.finite_Iic _).to_subtype
  have hn (i : ℕ) : (z i).num ∈ S := by
    have l := abs_le.mp ((numLe _).trans ((h i).trans hN.le))
    exact ⟨by exact_mod_cast l.1,by exact_mod_cast l.2⟩
  have hd (i : ℕ) : (z i).den ∈ T := by
    have l := (denLe _).trans ((h i).trans hN.le)
    exact_mod_cast l
  let f : ℕ → S × T := fun i => (⟨_, hn i⟩,⟨_,hd i⟩)
  obtain ⟨p,hp⟩ := Finite.exists_infinite_fiber f
  refine ⟨(p.1.val:ℚ)/p.2.val,(Set.infinite_coe_iff.mp hp).mono ?_⟩
  intro i hi
  change f i = p at hi
  rw [← hi]
  exact (z i).num_div_den.symm

end SqGap
#print axioms SqGap.denom
#print axioms SqGap.commonSquare
#print axioms SqGap.constantImpossible
#print axioms SqGap.subHeight
#print axioms SqGap.gapBound
#print axioms SqGap.repeated
