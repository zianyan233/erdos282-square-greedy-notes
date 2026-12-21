import Runs

/-! A divisor estimate uniform in the height cutoff, and the loss on
projecting the arithmetic conditions from possible lcms to inputs. -/

open Finset SqSparse UniqueFactorizationMonoid
noncomputable section
namespace SqAmplify
open scoped Classical

variable {W Y d b m q T : ℕ}

def candidates (W Y : ℕ) :=
  (Icc 1 Y).filter (fun l => ∃ w : ℕ, W < w ∧ w^2 ∣ l)

theorem multiples (Y : ℕ) (hd : 0 < d) :
    ((Icc 1 Y).filter (fun l => d ∣ l)).card ≤ Y / d := by
  suffices h : ((Icc 1 Y).filter (fun l => d ∣ l)).card ≤ (Icc 1 (Y / d)).card by
    simpa [Nat.card_Icc] using h
  apply card_le_card_of_injOn (fun l => l/d)
  · intro l hl
    obtain ⟨hr,div⟩ := mem_filter.mp hl
    obtain ⟨lo,hi⟩ := mem_Icc.mp hr
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr (by
      rw [one_mul]; exact Nat.le_of_dvd lo div), Nat.div_le_div_right hi⟩
  · intro l hl n hn he
    have h := congrArg (fun a : ℕ => a*d) he
    change l/d*d = n/d*d at h
    rwa [Nat.div_mul_cancel (mem_filter.mp hl).2,Nat.div_mul_cancel (mem_filter.mp hn).2] at h

theorem tail_sum (hW : 0 < W) (Y n : ℕ) :
    (∑ i ∈ range n, Y/(W+i+1)^2) + Y/(W+n) ≤ Y/W := by
  induction n with
  | zero => simp
  | succ n ih =>
    let a := W+n
    have ha : 0 < a := by unfold a; omega
    have h : Y/(a+1)^2 * (a+1) ≤ Y/(a+1) := by
      rw [Nat.le_div_iff_mul_le (by omega),mul_assoc,← sq,mul_comm]
      exact Nat.mul_div_le _ _
    have step : Y/(a+1)^2 + Y/(a+1) ≤ Y/a := by
      rw [Nat.le_div_iff_mul_le ha]
      nlinarith only [h,Nat.mul_div_le Y (a+1),Nat.zero_le (Y/(a+1)^2)]
    rw [sum_range_succ,← add_assoc W n 1,add_assoc]
    exact le_trans (Nat.add_le_add_left step _) ih

theorem candidate_count (hW : 0 < W) (Y : ℕ) :
    (candidates W Y).card ≤ Y/W := by
  let F := fun i => (Icc 1 Y).filter (fun l => (W+i+1)^2 ∣ l)
  have sub : candidates W Y ⊆ (range Y).biUnion F := by
    intro l hl
    obtain ⟨hr,w,gt,dv⟩ := mem_filter.mp hl
    obtain ⟨lo,hi⟩ := mem_Icc.mp hr
    have bd := (Nat.le_of_dvd lo dv).trans hi
    have sm : w ≤ Y := (le_self_pow₀ (by omega : 1 ≤ w) (by decide : 2 ≠ 0)).trans bd
    refine mem_biUnion.mpr ⟨w-(W+1),mem_range.mpr (by omega),mem_filter.mpr ⟨hr,?_⟩⟩
    rwa [show W+(w-(W+1))+1 = w by omega]
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ i ∈ range Y, (F i).card := card_biUnion_le
    _ ≤ ∑ i ∈ range Y, Y/(W+i+1)^2 := sum_le_sum fun i _ => multiples _ (by positivity)
    _ ≤ _ := (Nat.le_add_right _ _).trans (tail_sum hW Y Y)

/-- The restriction retained by the divisor count. The integer B
replaces a sum of squares. No choice of roots is asserted here. -/
def arithmetic (q l : ℕ) : Prop :=
  0 < l ∧ ∃ B w u : ℕ, q*B = l^2 ∧ w^2 ∣ l ∧ w.Coprime q ∧
    4 ≤ u ∧ q < u^6 ∧ q^u < w^4

theorem project_spike (h : spike b m q) :
    ∃ s, compatible b m s ∧ arithmetic q (L s) := by
  obtain ⟨s,hs,hl,e,w,u,hw,hc,hu,hq,hg⟩ := h
  exact ⟨s,hs,hl,S s,w,u,e,hw,hc,hu,hq,hg⟩

theorem sparse_lcms (hT : 2 ≤ T) (Y : ℕ) :
    ((Icc 1 Y).filter (fun l => ∃ q : ℕ, T^6 ≤ q ∧ arithmetic q l)).card ≤ Y / T^T := by
  apply le_trans _ (candidate_count (by positivity : 0 < T^T) Y)
  apply card_le_card
  intro l hl
  obtain ⟨mem,q,low,_,B,w,u,_,dv,_,_,up,big⟩ := mem_filter.mp hl
  have lt : T < u := by
    by_contra! hu
    exact up.not_ge ((Nat.pow_le_pow_left hu _).trans low)
  have high : T^T < w := by
    by_contra! hw
    apply big.not_ge
    calc
      _ ≤ (T^T)^4 := Nat.pow_le_pow_left hw _
      _ = (T^4)^T := by rw [← pow_mul,mul_comm T,pow_mul]
      _ ≤ q^T := Nat.pow_le_pow_left
        ((Nat.pow_le_pow_right (by omega : 0 < T) (by decide : 4 ≤ 6)).trans low) _
      _ ≤ q^u := Nat.pow_le_pow_right (lt_of_lt_of_le (by positivity) low) lt.le
  exact mem_filter.mpr ⟨mem,w,high,dv⟩

/-- Despite sparsity in l, projection of this relaxation covers every
positive q, with l arbitrarily large. -/
theorem full_projection (hq : 0 < q) (H : ℕ) : ∃ l, H < l ∧ arithmetic q l := by
  let u := q+H+4
  let w := 1+q*q^u
  let l := q*w^2
  have hq' : q < u := by unfold u; omega
  have hw : 0 < w := by unfold w; positivity
  have hl : 0 < l := by unfold l; positivity
  let r := H+1
  let a := l*r
  have hA : H < a := by
    have hr : r ≤ a := Nat.le_mul_of_pos_left _ hl
    unfold r at hr
    omega
  refine ⟨a,hA,by omega,q*w^4*r^2,w,u,?_,?_,?_,by unfold u; omega,?_,?_⟩
  · unfold a l
    ring
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · unfold w
    rw [Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left _
  · exact hq'.trans_le (le_self_pow₀ (by omega) (by decide))
  · have hh : q^u ≤ q*q^u := Nat.le_mul_of_pos_left _ hq
    exact lt_of_lt_of_le (by unfold w; omega : q^u < w) (le_self_pow₀ hw (by decide))

end SqAmplify
