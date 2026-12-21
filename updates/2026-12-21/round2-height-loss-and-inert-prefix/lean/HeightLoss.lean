import BoundaryLaw

/-! Quantifying the cost of changing rational descriptions from one window to the next. -/
namespace SqLoss
open Polynomial SqHeight SqGap SqOrbit SqProjective SqFour SqBlocks Filter
noncomputable section

variable {n : ℕ → ℕ} {r x y z : ℕ → ℚ} {j : ℕ → ℕ} {A B R S : Poly}

/-- Exact integer formulation of the exponent 8 - 1/D over three steps. -/
def Loss (r : ℕ → ℚ) (D i : ℕ) : Prop :=
  ht (r (i+3))^D * ht (r i) ≤ ht (r i)^(8*D)

theorem root (g : Run n r) (i : ℕ) : (n i:ℚ)^2 ≤ 4*ht (r i) := by
  have a : (1:ℚ) ≤ (r i).num := by exact_mod_cast Rat.num_pos.mpr (g.rp i)
  rw [← Rat.mul_den_eq_num] at a
  linarith [mul_le_mul_of_nonneg_right (g.size i) (Nat.cast_nonneg (r i).den),
    mul_le_mul_of_nonneg_right a (sq_nonneg (n i:ℚ)),denLe (r i)]

theorem sqStep (g : Run n r) (i : ℕ) : ht (r (i+1)) ≤ 8*ht (r i)^2 := by
  have h := subHeight (g.np i) (r i)
  rw [g.step] at h
  linarith [mul_le_mul_of_nonneg_left (root g i) (htPos (r i)).le]

theorem compareEnd (inj : Function.Injective x)
    (f : Represents A B x y) (t : Represents R S x z) {D : ℕ} (hd : deg A B < D) :
    (∀ᶠ i in atTop, ht (z i)^D*ht (y i) ≤ ht (y i)^(8*D)) ∨
    (∃ c : ℚ, 0 < c ∧ ∀ i, ht (y i)^8 ≤ c*ht (z i)) := by
  obtain ⟨u,v,up,vp,h⟩ := bounds f
  obtain ⟨w,b,wp,bp,k⟩ := bounds t
  by_cases d : 8*deg A B ≤ deg R S
  · right
    refine ⟨u^8*b,by positivity,fun i => ?_⟩
    apply (pow_le_pow_left₀ (htPos _).le (h i).1 8).trans
    rw [mul_pow,← pow_mul,Nat.mul_comm _ 8,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ (htOne _) d).trans (k i).2)
      (by positivity)
  left
  let c := w^D*u*v^(8*D)
  have cp : 0 < c := by unfold c; positivity
  have ev : ∀ᶠ i in atTop, c ≤ ht (x i) := by
    by_contra ne
    have fr : ∃ᶠ i in atTop, ht (x i) < c := by
      simpa only [not_le] using not_eventually.mp ne
    obtain ⟨s,sm,bnd⟩ := extraction_of_frequently_atTop fr
    exact Set.infinite_range_of_injective (inj.comp sm.injective)
      (SqHeights.finiteHeights (z := x ∘ s) (fun i => (bnd i).le))
  filter_upwards [ev] with i xi
  have p := htPos (x i)
  have yp := htPos (y i)
  have zp := htPos (z i)
  have de : deg R S * D + deg A B + 1 ≤ deg A B * (8*D) := by
    have l := Nat.mul_le_mul_right D (show deg R S + 1 ≤ 8*deg A B by omega)
    rw [Nat.add_mul,one_mul] at l
    rw [← Nat.mul_assoc, Nat.mul_comm _ 8]
    omega
  apply le_of_mul_le_mul_right _ (pow_pos vp (8*D))
  calc
    _ ≤ (w*ht (x i)^deg R S)^D*(u*ht (x i)^deg A B)*v^(8*D) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ zp.le (k i).1 _) (h i).1 yp.le (by positivity))
        (by positivity)
    _ = ht (x i)^(deg R S * D+deg A B)*c := by
      unfold c; rw [pow_add,pow_mul]; ring
    _ ≤ ht (x i)^(deg R S * D+deg A B)*ht (x i) :=
      mul_le_mul_of_nonneg_left xi (by positivity)
    _ ≤ ht (x i)^(deg A B*(8*D)) := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (htOne _) de
    _ ≤ _ := by
      rw [pow_mul,← mul_pow,mul_comm (ht (y i))]
      exact pow_le_pow_left₀ (by positivity) (h i).2 _

theorem nextCheap (g : Run n r) (i : ℕ) {c : ℚ} (cp : 0 < c)
    (sat : ht (r i)^2 ≤ c*ht (r (i+1))) :
    ht (r i) ≤ 2*c*(n i:ℚ)^2 := by
  have h := subHeight (g.np i) (r i)
  rw [g.step] at h
  apply le_of_mul_le_mul_left _ (htPos (r i))
  linarith [mul_le_mul_of_nonneg_left h cp.le]

theorem constantGap (g : Run n r) (ji : StrictMono j)
    (out : Form x (fun i => (n (j i):ℚ))) (tail : Form x (fun i => r (j i)))
    {c : ℚ} (cp : 0 < c)
    (s : ∀ i, ht (r (j i))^2 ≤ c*ht (r (j i+1)))
    (t : ∀ i, ht (r (j i+1))^2 ≤ c*ht (r (j i+2))) :
    ∃ k : ℚ, 0 < k ∧ ∀ i, gap (n (j i)) (r (j i)) = k := by
  have bd (i : ℕ) : (n (j i):ℚ)^2 ≤ 8*c*n (j i+1) := by
    have u := pow_le_pow_left₀ (sq_nonneg _) (root g (j i)) 2
    have v := mul_le_mul_of_nonneg_left (nextCheap g _ cp (t i)) cp.le
    apply le_of_sq_le_sq _ (by positivity)
    linarith [s i,show 0 ≤ c^2*(n (j i+1):ℚ)^2 by positivity]
  have b (i : ℕ) := gapBound (g.np (j i)) (g.rp _) (g.rp _) (g.step _) (g.size _)
    (g.size _) cp (by positivity : 0 < 8*c) (s i) (bd i)
  obtain ⟨k,inf⟩ := repeated (z := fun i => gap (n (j i)) (r (j i))) (fun i => (b i).2)
  obtain ⟨A,B,o⟩ := out
  obtain ⟨R,S,f⟩ := tail
  have all := propagate (n := n ∘ j) f o (g.inc.comp ji) (fun i => g.rp _) inf
  exact ⟨k,(b 0).1.trans_eq (all 0),all⟩

theorem strongSteps (g : Run n r) {c : ℚ} (cp : 0 < c)
    (sat : ∀ i, ht (r (j i))^8 ≤ c*ht (r (j i+3))) :
    ∃ d : ℚ, 0 < d ∧ ∀ i, ∀ k < 3,
      ht (r (j i+k))^2 ≤ d*ht (r (j i+k+1)) := by
  let u (i : ℕ) := 8*ht (r i)
  have up (i : ℕ) : 0 < u i := mul_pos (by norm_num) (htPos _)
  have sq (i : ℕ) : u (i+1) ≤ u i^2 := by unfold u; linarith [sqStep g i]
  refine ⟨8^8*c,by positivity,fun i k hk => ?_⟩
  have a := (SqHeights.chain up sq (j i) 3).2 k hk
  have b : u (j i)^(2^3) ≤ 8^8*c*u (j i+3) := by
    unfold u
    norm_num [mul_pow]
    linarith [sat i,mul_pos cp (htPos (r (j i+3)))]
  have v : u (j i+k)^2 ≤ 8^8*c*u (j i+k+1) := by
    apply le_of_mul_le_mul_right _ (up (j i+3))
    exact a.trans ((mul_le_mul_of_nonneg_left b (up _).le).trans_eq (by ring))
  unfold u at v
  linarith [sq_nonneg (ht (r (j i+k)))]

theorem subUnit (f : Form x y) (o : Form x z) (nz : ∀ i, z i ≠ 0) :
    Form x (fun i => y i-1/(z i)^2) := by
  obtain ⟨A,B,ab⟩ := f
  obtain ⟨P,Q,pq⟩ := o
  apply reduce (A := A*P^2-B*Q^2) (B := B*P^2)
  · intro i
    rw [eval_mul,eval_pow,pq.2]
    exact mul_ne_zero (regular ab i) (pow_ne_zero _ (mul_ne_zero (nz _) (regular pq _)))
  intro i
  rw [eval_sub,eval_mul,eval_mul,eval_pow,eval_pow,eval_mul,eval_pow,pq.2,ab.2]
  field_simp [nz i]

theorem advance (g : Run n r) (t : Form x (fun i => r (j i)))
    (o : ∀ k < 4, Form x (fun i => (n (j i+k):ℚ))) (k : ℕ) (hk : k ≤ 4) :
    Form x (fun i => r (j i+k)) := by
  induction k with
  | zero => exact t
  | succ k ih =>
    have f := subUnit (ih (by omega)) (o k hk) (fun i => Nat.cast_ne_zero.mpr (g.np _).ne')
    simp only [g.step] at f
    exact f

end
end SqLoss
