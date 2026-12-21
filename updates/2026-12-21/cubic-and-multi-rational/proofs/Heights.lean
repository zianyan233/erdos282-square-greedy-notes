import Orbit

/-! Saturation of height growth forces a finite set of positive gaps. -/
namespace SqHeights
open SqHeight SqGap SqOrbit
noncomputable section

structure Greedy (n : ℕ → ℕ) (r : ℕ → ℚ) : Prop where
  np : ∀ i, 2 ≤ n i
  inc : StrictMono n
  rp : ∀ i, 0 < r i
  cut : ∀ i, r i * ((n i:ℚ)-1)^2 < 1
  step : ∀ i, r i - 1/(n i:ℚ)^2 = r (i+1)

variable {n : ℕ → ℕ} {r : ℕ → ℚ} {h : ℕ}

theorem Greedy.pos (g : Greedy n r) (i : ℕ) : 0 < n i := by have := g.np i; omega

theorem Greedy.root (g : Greedy n r) (i : ℕ) :
    (n i:ℚ)^2 ≤ 4 * ht (r i) := by
  have a := (spacing g.np g.rp g.cut g.step i).1
  have b : (1:ℚ) ≤ (r i).num := by exact_mod_cast Rat.num_pos.mpr (g.rp i)
  rw [← Rat.mul_den_eq_num] at b
  have d := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (r i).den)
  linarith [mul_le_mul_of_nonneg_right b (sq_nonneg (n i:ℚ)),denLe (r i)]

theorem Greedy.growth (g : Greedy n r) (i : ℕ) :
    8*ht (r (i+1)) ≤ (8*ht (r i))^2 := by
  have t := subHeight (g.pos i) (r i)
  rw [g.step] at t
  linarith [mul_le_mul_of_nonneg_left (g.root i) (htPos (r i)).le]

/-- The loss at any individual step is bounded by the loss across its block. -/
theorem chain {a : ℕ → ℚ} (pos : ∀ i, 0 < a i) (sq : ∀ i, a (i+1) ≤ a i^2)
    (s m : ℕ) :
    a (s+m) ≤ a s ^ (2^m) ∧
    ∀ j < m, a (s+j)^2 * a (s+m) ≤ a (s+j+1)*a s^(2^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step : a (s+m+1) ≤ a (s+m)^2 := sq _
    rw [pow_succ, pow_mul]
    refine ⟨step.trans (pow_le_pow_left₀ (pos _).le ih.1 _),fun j hj => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · calc
        _ ≤ a (s+j)^2 * a (s+m)^2 :=
          mul_le_mul_of_nonneg_left step (sq_nonneg _)
        _ = (a (s+j)^2 * a (s+m)) * a (s+m) := by ring
        _ ≤ (a (s+j+1)*a s^(2^m)) * a s^(2^m) :=
          mul_le_mul (ih.2 j lt) ih.1 (pos _).le (mul_pos (pos _) (pow_pos (pos _) _)).le
        _ = _ := by ring
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos _).le ih.1 2) (pos _).le

theorem saturate (g : Greedy n r) (hp : 0 < h) {C : ℚ} (cp : 0 < C)
    (blocks : ∀ i, ht (r (h*i))^(2^h) ≤ C*ht (r (h*(i+1)))) :
    ∃ D : ℚ, 0 < D ∧ ∀ j, ht (r j)^2 ≤ D * ht (r (j+1)) := by
  let a (i : ℕ) := 8*ht (r i)
  have ap (i : ℕ) : 0 < a i := mul_pos (by norm_num) (htPos _)
  let D := 8^(2^h)*C
  have dp : 0 < D := by unfold D; positivity
  refine ⟨D,dp,fun j => ?_⟩
  let s := h*(j/h)
  have l : s + j%h = j := Nat.div_add_mod j h
  have t := (chain ap g.growth s h).2 (j%h) (Nat.mod_lt _ hp)
  rw [l] at t
  have b : a s ^ (2^h) ≤ D * a (s+h) := by
    have k := blocks (j/h)
    rw [Nat.mul_add,Nat.mul_one] at k
    change ht (r s)^(2^h) ≤ C*ht (r (s+h)) at k
    unfold a D
    rw [mul_pow]
    have ht := htPos (r (s+h))
    linarith [mul_le_mul_of_nonneg_left k (show (0:ℚ) ≤ 8^(2^h) by positivity),
      show (0:ℚ) < 8^(2^h)*C*SqHeight.ht (r (s+h)) by positivity]
  have u : a j ^ 2 ≤ D * a (j+1) := by
    apply le_of_mul_le_mul_right _ (ap (s+h))
    exact t.trans ((mul_le_mul_of_nonneg_left b (ap _).le).trans_eq (by ring))
  unfold a at u
  linarith [sq_nonneg (ht (r j))]

theorem finiteHeights {z : ℕ → ℚ} {K : ℚ} (bd : ∀ i, ht (z i) ≤ K) :
    (Set.range z).Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt K
  have h := ((Set.finite_Icc (-(N:ℤ)) (N:ℤ)).prod (Set.finite_Iic N)).image
    (fun p => (p.1:ℚ)/p.2)
  apply h.subset
  rintro _ ⟨i,rfl⟩
  have a := abs_le.mp ((numLe _).trans ((bd i).trans hN.le))
  have b := (denLe _).trans ((bd i).trans hN.le)
  exact ⟨((z i).num,(z i).den),
    ⟨⟨by exact_mod_cast a.1, by exact_mod_cast a.2⟩,by exact_mod_cast b⟩,(z i).num_div_den⟩

theorem gaps (g : Greedy n r) {C : ℚ} (cp : 0 < C)
    (bound : ∀ j, ht (r j)^2 ≤ C * ht (r (j+1))) :
    (∀ i, 0 < gap (n i) (r i)) ∧ (Set.range fun i => gap (n i) (r i)).Finite := by
  have htN (i : ℕ) : ht (r i) ≤ 2*C*(n i:ℚ)^2 := by
    have h := subHeight (g.pos i) (r i)
    rw [g.step] at h
    apply le_of_mul_le_mul_left _ (htPos (r i))
    linarith [bound i,mul_le_mul_of_nonneg_left h cp.le]
  have big (i : ℕ) : (n i:ℚ)^2 ≤ (8*C)*n (i+1) := by
    have h := pow_le_pow_left₀ (sq_nonneg _) (g.root i) 2
    have t := mul_le_mul_of_nonneg_left (htN (i+1)) cp.le
    have d : ((n i:ℚ)^2)^2 ≤ (8*C*(n (i+1):ℚ))^2 := by
      linarith [bound i,show (0:ℚ) ≤ C^2*(n (i+1):ℚ)^2 by positivity]
    exact le_of_sq_le_sq d (by positivity)
  have size := spacing g.np g.rp g.cut g.step
  have data (i : ℕ) := gapBound (g.pos i) (g.rp i) (g.rp (i+1)) (g.step i)
    (size i).1 (size (i+1)).1 cp (by positivity : 0 < 8*C) (bound i) (big i)
  exact ⟨fun i => (data i).1,finiteHeights (fun i => (data i).2)⟩

/-- A positive finite alphabet has a recurring nondecreasing pair, even
after requiring its first index to lie in a single phase. -/
theorem recurring {t : ℕ → ℚ} (hp : 0 < h) (fin : (Set.range t).Finite) :
    ∃ j < h, ∃ k l : ℚ, k ≤ l ∧ Set.Infinite {i | t (h*i+j) = k ∧ t (h*i+j+1) = l} := by
  classical
  let T := {k : ℚ | Set.Infinite {i | t i = k}}
  have tf : T.Finite := fin.subset (by
    intro k h
    obtain ⟨i,hi⟩ := (show Set.Infinite {i | t i = k} from h).nonempty
    exact ⟨i,hi⟩)
  have _ : Finite (Set.range t) := fin.to_subtype
  have tn : T.Nonempty := by
    obtain ⟨u,hu⟩ := Finite.exists_infinite_fiber (fun i => (⟨t i,i,rfl⟩ : Set.range t))
    exact ⟨u.val,(Set.infinite_coe_iff.mp hu).mono (fun i hi => congrArg Subtype.val
      (show (⟨t i,i,rfl⟩ : Set.range t) = u from hi))⟩
  obtain ⟨k,hk,minimal⟩ := Set.exists_min_image T id tf tn
  let S := {i | t i = k}
  have _ : Infinite S := Set.infinite_coe_iff.mpr hk
  let f (i : S) : Fin h × Set.range t :=
    (⟨i.val%h,Nat.mod_lt _ hp⟩,⟨t (i.val+1),i.val+1,rfl⟩)
  obtain ⟨u,hu⟩ := Finite.exists_infinite_fiber f
  let W := f ⁻¹' {u}
  have wi : Set.Infinite W := Set.infinite_coe_iff.mp hu
  have info (i : S) (hi : i ∈ W) : h*(i.val/h)+u.1.val = i.val ∧ t (i.val+1) = u.2.val := by
    change f i = u at hi
    rw [← hi]
    exact ⟨Nat.div_add_mod _ _,rfl⟩
  have ok : u.2.val ∈ T := by
    apply (wi.image (f := fun i : S => i.val+1) (by
      intro i _ j _ e
      exact Subtype.ext (Nat.succ.inj e))).mono
    rintro _ ⟨i,hi,rfl⟩
    exact (info i hi).2
  refine ⟨u.1.val,u.1.isLt,k,u.2.val,minimal _ ok,?_⟩
  apply (wi.image (f := fun i : S => i.val/h) (by
    intro i hi j hj e
    apply Subtype.ext
    rw [← (info i hi).1,← (info j hj).1]
    exact congrArg (fun m => h*m+u.1.val) e)).mono
  rintro _ ⟨i,hi,rfl⟩
  rw [Set.mem_ofPred,(info i hi).1]
  exact ⟨i.property,(info i hi).2⟩

end
end SqHeights
#print axioms SqHeights.Greedy.pos
#print axioms SqHeights.Greedy.root
#print axioms SqHeights.Greedy.growth
#print axioms SqHeights.chain
#print axioms SqHeights.saturate
#print axioms SqHeights.finiteHeights
#print axioms SqHeights.gaps
#print axioms SqHeights.recurring
