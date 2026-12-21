import Departure

/-! Full finite words reconstructed from the end of a quadratic block.
The square of the last tower value remains visible in the lcm. -/

open Finset Erdos282 Departure
namespace SqAmplify

def value (s : Finset ℕ) : ℚ := ∑ n ∈ s, 1/(n : ℚ)^2

def gaps (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ k ∈ s, i < k → i^3 < 4*k^2

def high (b : ℕ) (s : Finset ℕ) := s.filter (fun i => 2^(2*b) ∣ 2*i)

def packet (b j v : ℕ) (s : Finset ℕ) : Prop :=
  (∀ i ∈ s, 2^j*v ≤ i) ∧ gaps s ∧ value s = start j v ∧
  (tower j v)^2 ∈ s ∧ j ≤ 2*b + (high b s).card

variable {k n w v j t b : ℕ} {s : Finset ℕ} {A : Set ℕ}

theorem cons (h : Spaced n s) :
    (∀ i ∈ insert n s, n ≤ i) ∧ gaps (insert n s) ∧
      value (insert n s) = 1/(n : ℚ)^2 + value s := by
  have fresh : n ∉ s := fun hn => (h.1 n hn).1.false
  refine ⟨?_, ?_, sum_insert fresh⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact le_rfl
    exact (h.1 i hi).1.le
  · intro i hi a ha lt
    rcases mem_insert.mp ha with rfl|haS
    · rcases mem_insert.mp hi with eq|hi
      · omega
      exact False.elim ((h.1 i hi).1.asymm lt)
    rcases mem_insert.mp hi with rfl|hi
    · exact (h.1 a haS).2
    exact h.2 i hi a haS lt

theorem prepend (lb : ∀ i ∈ s, k ≤ i) (gap : gaps s)
    (lt : n < k) (size : n^3 < 4*k^2) : Spaced n s :=
  ⟨fun i hi => ⟨lt.trans_le (lb i hi),
    size.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (lb i hi) 2))⟩, gap⟩

/-- Expose both w and w², keeping the rest of the expansion arbitrary. -/
theorem square_tail (b : ℕ) (av : Available A k) (gt : k < w) (hw : 8 ≤ w)
    (hit : greedyUnitFractionRem A (start 0 w) t = 0) :
    ∃ s, packet b 0 w s := by
  have hwq : (8:ℚ) ≤ w := by exact_mod_cast hw
  have hpos : 0 < (w:ℚ)^2-1 := by nlinarith
  let y := 1/((w:ℚ)^2*((w:ℚ)^2-1))
  let r := 1/((w:ℚ)^4*((w:ℚ)^2-1))
  have hy : 0 < y := by unfold y; positivity
  have hr : 0 < r := by unfold r; positivity
  have eq₁ : start 0 w - 1/(w:ℚ)^2 = y := by
    simp only [start, pow_zero, one_pow, one_mul, y]
    field_simp
    ring
  have eq₂ : y - 1/((w^2:ℕ):ℚ)^2 = r := by
    unfold y r
    rw [Nat.cast_pow]
    field_simp
    ring
  have hi₁ : start 0 w * ((w:ℚ)-1)^2 < 1 := by
    simp only [start, pow_zero, one_pow, one_mul, one_div, inv_mul_lt_iff₀ hpos]
    nlinarith
  have hi₂ : y * (((w^2:ℕ):ℚ)-1)^2 < 1 := by
    unfold y
    rw [Nat.cast_pow,one_div,inv_mul_lt_iff₀ (by positivity)]
    nlinarith
  have lt : w < w^2 := by nlinarith
  obtain ⟨_,_,a₁,h₁⟩ := strip av gt hy eq₁ hi₁ hit
  obtain ⟨_,_,a₂,h₂⟩ := strip a₁ lt hr eq₂ hi₂ h₁
  have small : r * (((w^2:ℕ):ℚ))^3 < 4 := by
    unfold r
    rw [Nat.cast_pow,one_div,inv_mul_lt_iff₀ (by positivity)]
    have h : 1 < ((w:ℚ)^2-1)*4 / (w:ℚ)^2 := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith only [mul_lt_mul_of_pos_left h (show 0 < (w:ℚ)^4 by positivity)]
  obtain ⟨s,_,sp,_,sum⟩ := collect a₂ (by omega) hr.le small h₂
  obtain ⟨lb,g,e⟩ := cons sp
  have hgap : w^3 < 4*(w^2)^2 := by
    nlinarith only [Nat.mul_le_mul_right (w^3) hw, show 0 < w^3 by positivity]
  obtain ⟨lb',g',e'⟩ := cons (prepend lb g lt hgap)
  refine ⟨insert w (insert (w^2) s),by simpa using lb',g',?_,?_,Nat.zero_le _⟩
  · rw [e',e,show value s = r from sum.symm]
    linarith
  · simp [tower]

theorem add_level (h : packet b j (grow v) s) (hv : 8 ≤ v)
    (bound : 2^(j+1) ≤ v) : packet b (j+1) v (insert (2^(j+1)*v) s) := by
  obtain ⟨lb,g,e,hmem,hc⟩ := h
  let n := 2^(j+1)*v
  have hg : v^2 < grow v := by
    unfold grow
    have : 64 ≤ v^2 := by nlinarith
    omega
  have lt : n < 2^j * grow v := by
    unfold n
    rw [pow_succ, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
  have sz : n^3 < 4*(2^j * grow v)^2 := by
    calc
      n^3 = 4*(2^j)^2 * (2^(j+1)*v^3) := by unfold n; rw [pow_succ]; ring
      _ ≤ 4*(2^j)^2 * (v*v^3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ bound)
      _ = 4*(2^j * v^2)^2 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left hg (by positivity)) (by decide))
        (by decide)
  obtain ⟨lo,gi,eq⟩ := cons (prepend lb g lt sz)
  refine ⟨lo,gi,?_,mem_insert_of_mem hmem,?_⟩
  · rw [eq,e]
    have hvq : (8:ℚ) ≤ v := by exact_mod_cast hv
    have hp : 0 < (v:ℚ)^2-1 := by nlinarith
    unfold start n
    rw [growCast (by omega)]
    push_cast
    rw [pow_succ, show (2*(v:ℚ)^2-1)^2-1 = 4*v^2*((v:ℚ)^2-1) by ring]
    field_simp
    ring
  · by_cases hj : j+1 ≤ 2*b
    · omega
    have hd : 2^(2*b) ∣ 2*n := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : 2*b ≤ j+1)) v) 2
    have fresh : n ∉ high b s := by
      intro hm
      exact lt.not_ge (lb n (mem_filter.mp hm).1)
    change j+1 ≤ 2*b + (high b (insert n s)).card
    unfold high at *
    rw [filter_insert,if_pos hd,card_insert_of_notMem fresh]
    omega

theorem restore (hv : 8 ≤ v) (bound : 2^j ≤ v)
    (h : packet b 0 (tower j v) s) : ∃ r, packet b j v r := by
  induction j generalizing v with
  | zero => exact ⟨s,h⟩
  | succ j ih =>
    have hg : v ≤ grow v := by
      unfold grow
      have : v+1 ≤ 2*v^2 := by nlinarith
      omega
    have hp : 2^j ≤ grow v :=
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_succ j)).trans (bound.trans hg)
    obtain ⟨r,hr⟩ := ih (hv.trans hg) hp h
    exact ⟨_,add_level hr hv bound⟩

theorem from_hit (b : ℕ) (hv : 8 ≤ v) (bound : 2^j ≤ v)
    (hit : greedyUnitFractionRem {d | IsSquare d} (start j v) t = 0) :
    ∃ s, packet b j v s := by
  have av : Available {d | IsSquare d} 0 :=
    ⟨Set.Subset.rfl, fun i _ => ⟨i, pow_two i⟩⟩
  obtain ⟨_,_,_,_,a,gt,h⟩ := peel j v av (by omega) bound (by positivity) hit
  have hw : 8 ≤ tower j v :=
    hv.trans ((le_self_pow₀ (by omega : 1 ≤ v) (by positivity : 2^j ≠ 0)).trans
      (towerSize j (by omega)))
  obtain ⟨s,hs⟩ := square_tail b a gt hw h
  exact restore hv bound hs

end SqAmplify
