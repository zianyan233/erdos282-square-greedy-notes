import Checkpoint

/-!
# A growing number of greedy square choices on translated rational grids

The bound is simultaneous for all k, all denominators b ≥ 2 and all shifts
of polynomial denominator. In the induction the scale y controls both
the saving in the numerator count and the allowed common denominator B.
-/

open Finset Erdos282

namespace OMA.Checkpoint

/-- The input to the induction consists of a base case and a rule for
peeling off a first root. The first root is bounded by T + L unless the
point is within 1/T² of the lower endpoint. -/
def Peels (H : ℕ → ℕ → ℚ → Prop) : Prop :=
  ∀ {k L b B T a : ℕ} {P : ℚ}, 0 < B → 0 < T →
    Represents b B P a ∧ H (k+1) L ((a:ℚ)/b - P) →
    (Represents b B P a ∧ UnitValue ((a:ℚ)/b - P)) ∨
    (0 < (a:ℚ)/b - P ∧ (a:ℚ)/b - P < 1/(T:ℚ)^2) ∨
    ∃ n ∈ Icc 1 (T+L),
      Represents b (B*n^2) (P + 1/(n:ℚ)^2) a ∧
      H k (L+1) ((a:ℚ)/b - (P + 1/(n:ℚ)^2))

private theorem balance {b C c l R Y T A : ℝ}
    (hb : 1 ≤ b) (hC : 8192 ≤ C) (hc : 4*c ≤ C) (hl : 1 ≤ l)
    (hY : 0 < Y) (hy : Y^2 ≤ b)
    (hT : Y/32 ≤ T) (hA : A ≤ Y/16) (hR : R ≤ c * (b / Y^2)) :
    R + (b / T^2 + 1 + A * (C*(l+1)^2 * (b / Y^3))) ≤
        C * l^2 * (b / Y^2) := by
  have hbp : 0 < b := by linarith
  have hCp : 0 < C := by linarith
  have hT' : b / T^2 ≤ 1024 * (b / Y^2) := by
    calc
      _ ≤ b / (Y/32)^2 := div_le_div_of_nonneg_left hbp.le (by positivity)
          (pow_le_pow_left₀ (by positivity) hT _)
      _ = _ := by field_simp; ring
  have hrec : A * (C*(l+1)^2 * (b / Y^3)) ≤ (C*l^2/4) * (b / Y^2) := by
    calc
      _ ≤ (Y/16) * (C*(l+1)^2 * (b / Y^3)) :=
        mul_le_mul_of_nonneg_right hA (by positivity)
      _ = C*((l+1)^2/16) * (b / Y^2) := by field_simp
      _ ≤ (C*(l^2/4)) * (b / Y^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hCp.le
        nlinarith
      _ = _ := by ring
  have hmain : 1 ≤ b/Y^2 := (one_le_div (by positivity)).mpr hy
  have hcl : C ≤ C*l^2 := le_mul_of_one_le_right hCp.le (by nlinarith)
  have htotal := mul_le_mul_of_nonneg_right
    (show c + 1025 + C*l^2/4 ≤ C*l^2 by linarith)
    (show 0 ≤ b/Y^2 by positivity)
  linarith only [hR,hT',hrec,hmain,htotal]

private theorem small_scale {b C l Y : ℝ} (hb : 1 ≤ b) (hC : 8192 ≤ C)
    (hY : 0 < Y) (h : Y ≤ 32*l) :
    b + 1 ≤ C*l^2*(b/Y^2) := by
  have hbp : 0 < b := by linarith
  have hle : 2*Y^2 ≤ C*l^2 := by
    have h₁ := pow_le_pow_left₀ hY.le h 2
    have h₂ := mul_le_mul_of_nonneg_right hC (sq_nonneg l)
    nlinarith
  calc
    _ ≤ 2*Y^2 * (b/Y^2) := by
      rw [show 2*Y^2 * (b/Y^2) = 2*b by field_simp]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (by positivity)

private noncomputable def scale (b : ℕ) (θ : ℝ) (k : ℕ) := (b:ℝ)^(θ*saving k)

private theorem scale_bounds {b : ℕ} {θ : ℝ} (hb : 2 ≤ b)
    (ht : 0 < θ) (ht' : θ ≤ 1) (k : ℕ) :
    1 ≤ scale b θ k ∧ scale b θ k ≤ (b:ℝ)^θ ∧ (b:ℝ)^θ ≤ b := by
  have h1 : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  exact ⟨Real.one_le_rpow h1 (mul_pos ht (saving_pos k)).le,
    Real.rpow_le_rpow_of_exponent_le h1 (mul_le_of_le_one_right ht.le (saving_le k)),
    Real.rpow_le_self_of_one_le h1 ht'⟩

private theorem scale_step {b : ℕ} {θ : ℝ} (hb : 2 ≤ b) (k : ℕ) :
    ∃ Y : ℝ, 0 < Y ∧ scale b θ (k+1) = Y^2 ∧ scale b θ k = Y^3 := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  refine ⟨(b:ℝ)^(θ*saving k / 3),by positivity,?_,?_⟩ <;>
    unfold scale saving <;> rw [← Real.rpow_mul_natCast hb'.le] <;>
    congr 1 <;> norm_num [pow_succ]; ring

private theorem enlarged {b B n : ℕ} {s : ℕ} {Y : ℝ}
    (h : (B:ℝ) ≤ (b:ℝ)^s * (Y^2)^2) (hn : (n:ℝ) ≤ Y) :
    ((B*n^2:ℕ):ℝ) ≤ (b:ℝ)^s * (Y^3)^2 := by
  push_cast
  calc
    _ ≤ ((b:ℝ)^s * (Y^2)^2) * Y^2 :=
      mul_le_mul h (pow_le_pow_left₀ (by positivity) hn 2) (by positivity) (by positivity)
    _ = _ := by ring


/-- A bound for a common denominator of size at most b to the given power.
The hypotheses use just the starting event and positive units. -/
def BaseCount (H : ℕ → ℕ → ℚ → Prop) (s : ℕ) (θ c : ℝ) : Prop :=
  ∀ b B L : ℕ, 2 ≤ b → 0 < B → B ≤ b^s → ∀ (P : ℚ) (S : Finset ℕ),
    (∀ a ∈ S, a ≤ b ∧ Represents b B P a ∧
      (UnitValue ((a:ℚ)/b - P) ∨ H 0 L ((a:ℚ)/b - P))) →
    (S.card:ℝ) ≤ c * (b:ℝ)^(1-θ)

private theorem growing_aux (H : ℕ → ℕ → ℚ → Prop) (hH : Peels H)
    {θ c C : ℝ} {s : ℕ} (ht : 0 < θ) (ht' : θ ≤ 1)
    (hc : 0 < c) (hC : 8192 ≤ C) (hCc : 4*c ≤ C)
    (hbase : BaseCount H (s+2) θ c)
    {b : ℕ} (hb : 2 ≤ b) (k L B : ℕ) (P : ℚ) (S : Finset ℕ)
    (hB : 0 < B) (hB' : (B:ℝ) ≤ (b:ℝ)^s * (scale b θ k)^2)
    (hS : ∀ a ∈ S, a ≤ b ∧ Represents b B P a ∧ H k L ((a:ℚ)/b - P)) :
    (S.card:ℝ) ≤ C*((L:ℝ)+1)^2 * ((b:ℝ)/scale b θ k) := by
  have hb1 : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have hb0 : 0 < (b:ℝ) := by linarith
  have hstart (k B L : ℕ) (P : ℚ) (S : Finset ℕ)
      (hB : 0 < B) (hB' : (B:ℝ) ≤ (b:ℝ)^s * (scale b θ k)^2)
      (h : ∀ a ∈ S, a ≤ b ∧ Represents b B P a ∧
        (UnitValue ((a:ℚ)/b - P) ∨ H 0 L ((a:ℚ)/b - P))) :
      (S.card:ℝ) ≤ c * ((b:ℝ)/scale b θ k) := by
    obtain ⟨h1,h2,h3⟩ := scale_bounds hb ht ht' k
    have hcap : B ≤ b^(s+2) := by
      rw [pow_add]
      exact_mod_cast hB'.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (h2.trans h3) 2) (by positivity))
    refine (hbase b B L hb hB hcap P S h).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    rw [Real.rpow_sub hb0,Real.rpow_one]
    exact div_le_div_of_nonneg_left hb0.le (by linarith) h2
  induction k generalizing B L P S with
  | zero =>
    apply (hstart 0 B L P S hB hB' (fun a ha =>
      ⟨(hS a ha).1,(hS a ha).2.1,Or.inr (hS a ha).2.2⟩)).trans
    have hpos : 0 < scale b θ 0 := lt_of_lt_of_le zero_lt_one (scale_bounds hb ht ht' 0).1
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : 1 ≤ ((L:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) L]
    linarith [le_mul_of_one_le_right (show 0 ≤ C by linarith) this]
  | succ k ih =>
    obtain ⟨Y,hY,hys,hy0⟩ := scale_step (θ := θ) hb k
    have hy := (scale_bounds hb ht ht' (k+1)).2
    have hyb := hy.1.trans hy.2
    rw [hys] at hyb ⊢
    by_cases hlarge : Y ≤ 32*((L:ℝ)+1)
    · have hsub : S ⊆ range (b+1) := fun a ha => mem_range.mpr (by have := (hS a ha).1; omega)
      have hcard := card_le_card hsub
      rw [card_range] at hcard
      exact le_trans (by exact_mod_cast hcard) (small_scale hb1 hC hY hlarge)
    let T : ℕ := ⌈Y/32⌉₊
    have hT : Y/32 ≤ (T:ℝ) := Nat.le_ceil _
    have hT0 : 0 < T := by exact_mod_cast (show 0 < (T:ℝ) by linarith)
    have hT' : (T:ℝ) < Y/32 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hA : ((T+L:ℕ):ℝ) ≤ Y/16 := by push_cast; linarith
    have hpart (a : ℕ) (ha : a ∈ S) :
        (a ≤ b ∧ Represents b B P a ∧ UnitValue ((a:ℚ)/b - P)) ∨
        (0 < (a:ℚ)/b - P ∧ (a:ℚ)/b - P < 1/(T:ℚ)^2) ∨
        ∃ n ∈ Icc 1 (T+L), a ≤ b ∧
          Represents b (B*n^2) (P + 1/(n:ℚ)^2) a ∧
          H k (L+1) ((a:ℚ)/b - (P + 1/(n:ℚ)^2)) := by
      obtain ⟨ha',hs⟩ := hS a ha
      rcases hH hB hT0 hs with u | v | ⟨n,hn,hn'⟩
      · exact Or.inl ⟨ha',u⟩
      · exact Or.inr (Or.inl v)
      · exact Or.inr (Or.inr ⟨n,hn,ha',hn'⟩)
    refine le_trans ?_ (balance hb1 hC hCc (show 1 ≤ (L:ℝ)+1 by simp)
      hY hyb hT hA le_rfl)
    apply card_split hpart
    · intro A ha
      rw [← hys]
      exact hstart (k+1) B L P A hB hB'
        (fun a h => ⟨(ha a h).1,(ha a h).2.1,Or.inl (ha a h).2.2⟩)
    intro A ha
    apply card_split ha
    · intro D hd
      exact tiny_card (by omega) hT0 hd
    intro D hd
    rw [← show ((Icc 1 (T+L)).card:ℝ) = ((T+L:ℕ):ℝ) by rw [Nat.card_Icc, Nat.add_sub_cancel]]
    apply card_cover hd
    intro n hn U hu
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
    have hn' : (n:ℝ) ≤ Y := (Nat.cast_le.mpr hn2).trans (by linarith)
    have hnext : ((B*n^2:ℕ):ℝ) ≤ (b:ℝ)^s * (scale b θ k)^2 := by
      rw [hy0]
      rw [hys] at hB'
      exact enlarged hB' hn'
    have hn0 : 0 < n := hn1
    have h := ih (L+1) (B*n^2) (P + 1/(n:ℚ)^2) U (by positivity) hnext hu
    rw [hy0, Nat.cast_add,Nat.cast_one] at h
    exact h

/-- A uniform power saving for any family of events with the indicated
base count and peeling rule. There is no dependence on k or L in C. -/
theorem propagate (H : ℕ → ℕ → ℚ → Prop) (hH : Peels H)
    (s : ℕ) {θ c : ℝ} (ht : 0 < θ) (ht' : θ ≤ 1) (hc : 0 < c)
    (hbase : BaseCount H (s+1+2) θ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, 2 ≤ b → ∀ k L : ℕ,
      ∀ P : ℚ, P.den ≤ b^s → ∀ S : Finset ℕ,
      (∀ a ∈ S, a ≤ b ∧ 0 < (a:ℚ)/b - P ∧ H k L ((a:ℚ)/b - P)) →
      (S.card:ℝ) ≤ C*((L:ℝ)+1)^2 * (b:ℝ)^(1-θ*(2/3:ℝ)^k) := by
  let C := max 8192 (4*c)
  have hC : 8192 ≤ C := le_max_left _ _
  refine ⟨C,by linarith,?_⟩
  intro b hb k L P hP S hS
  have hbp : 0 < b := by omega
  have hden : 0 < b*P.den := Nat.mul_pos hbp P.den_pos
  have hcap : (↑(b*P.den:ℕ):ℝ) ≤ (b:ℝ)^(s+1) * (scale b θ k)^2 := by
    have h : b*P.den ≤ b^(s+1) := by rw [pow_succ']; exact Nat.mul_le_mul_left b hP
    have hs := (scale_bounds hb ht ht' k).1
    exact le_trans (by exact_mod_cast h) (le_mul_of_one_le_right (by positivity) (by nlinarith))
  rw [Real.rpow_sub (by positivity : 0 < (b:ℝ)), Real.rpow_one]
  exact growing_aux H hH ht ht' hc hC (le_max_right _ _) hbase hb k L _ P S hden hcap
    (fun a ha => ⟨(hS a ha).1,represents_initial hbp (hS a ha).2.1,(hS a ha).2.2⟩)

/-- All integer denominators. The hit allows a positive unit on entry or
by subtraction k+1 and a terminal zero by subtraction k+2. The common
translation may vary with b and the forbidden set may vary with a. -/
theorem growing_sparsity (s : ℕ) {θ : ℝ} (ht : 0 < θ) (ht' : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, 2 ≤ b → ∀ k L : ℕ,
      ∀ P : ℚ, P.den ≤ b^s → ∀ S : Finset ℕ,
      (∀ a ∈ S, a ≤ b ∧ 0 < (a:ℚ)/b - P ∧
        ∃ F : Finset ℕ, F.card ≤ L ∧
          (UnitValue ((a:ℚ)/b - P) ∨ ShortHit F ((a:ℚ)/b - P) 0 k)) →
      (S.card:ℝ) ≤ C*((L:ℝ)+1)^2 * (b:ℝ)^(1-θ*(2/3:ℝ)^k) := by
  obtain ⟨c,hc,h⟩ := start_bound (s+1+2) (sub_pos.mpr ht')
  have hbase : BaseCount Success (s+1+2) θ c := by
    intro b B L hb hB hB' P S hS
    apply h b B hb hB hB' P S
    intro a ha
    obtain ⟨_,hrep,hu | ⟨F,_,hu | ⟨t,ht₀,hu⟩⟩⟩ := hS a ha
    · exact ⟨hrep,Or.inl hu⟩
    · exact ⟨hrep,Or.inl hu⟩
    · have : t = 0 := by omega
      subst t
      exact ⟨hrep,Or.inr ⟨F,hu⟩⟩
  obtain ⟨C,hC,hprop⟩ := propagate Success (by intro k L b B T a P hB hT; exact split_hits hB hT) s ht ht'.le hc hbase
  refine ⟨C,hC,?_⟩
  intro b hb k L P hp S hS
  apply hprop b hb k L P hp S
  intro a ha
  obtain ⟨ha',hx,F,hF,hu⟩ := hS a ha
  refine ⟨ha',hx,F,hF,?_⟩
  simp only [ShortHit,zero_add] at hu
  rcases hu with hu | hu | ⟨t,ht₀,hz⟩
  · exact Or.inl hu
  · exact Or.inr hu
  rcases unit_before_stop hx hz with hu | ⟨i,hi,hu⟩
  · exact Or.inl hu
  exact Or.inr ⟨i,by omega,hu⟩

/-- Uniform bound after a prescribed actual prefix, in the original time
coordinates of the upstream recursion. -/
theorem growing_prefix (s : ℕ) {θ : ℝ} (ht : 0 < θ) (ht' : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, 2 ≤ b → ∀ k L : ℕ,
      ∀ w : List ℕ, (prefixSum w).den ≤ b^s → ∀ S : Finset ℕ,
      (∀ a ∈ S, a ≤ b ∧ ∃ F : Finset ℕ, F.card ≤ L ∧
        Follows F ((a:ℚ)/b) w ∧ ShortHit F ((a:ℚ)/b) w.length k) →
      (S.card:ℝ) ≤ C*((L:ℝ)+w.length+1)^2 * (b:ℝ)^(1-θ*(2/3:ℝ)^k) := by
  obtain ⟨C,hC,h⟩ := growing_sparsity s ht ht'
  refine ⟨C,hC,?_⟩
  intro b hb k L w hw S hS
  rw [← Nat.cast_add]
  apply h b hb k (L+w.length) _ hw S
  intro a ha
  obtain ⟨ha',F,hF,hfollow,hh⟩ := hS a ha
  obtain ⟨hx,G,hG,hrem⟩ := prefix_tail hfollow
  refine ⟨ha',hx,G,hG.trans (Nat.add_le_add_right hF _),Or.inr ?_⟩
  simp only [ShortHit, hrem, zero_add] at hh ⊢
  exact hh

end OMA.Checkpoint

#print axioms OMA.Checkpoint.propagate
#print axioms OMA.Checkpoint.growing_sparsity
#print axioms OMA.Checkpoint.growing_prefix
