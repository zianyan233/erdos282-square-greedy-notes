import Progression

/-! A finite squarefree sieve for the two linear factors.
All estimates, including the endpoints of the sieve, are integral. -/

open Finset
namespace SqAmplify

variable {N D B d i k : ℕ}

theorem bucket (hd : 0 < d) (lt : i < k) (h : d ∣ k-i) : i/d < k/d := by
  have a := Nat.le_of_dvd (by omega : 0 < k-i) h
  apply Nat.lt_of_succ_le
  rw [Nat.le_div_iff_mul_le hd, Nat.succ_mul, mul_comm (i/d)]
  have := Nat.mul_div_le i d
  omega

/-- Values divisible by d occupy distinct buckets of d consecutive indices. -/
theorem linear_count (f : ℕ → ℕ) (a : ℕ) (ha : ∀ i, a.Coprime (f i))
    (lin : ∀ i k, i ≤ k → f k = f i + a*(k-i)) (N d : ℕ) (hd : 0 < d) :
    ((range N).filter (fun i => d ∣ f i)).card ≤ N/d+1 := by
  have step (i k : ℕ) (hi : d ∣ f i) (hk : d ∣ f k) (lt : i < k) : i/d < k/d := by
    rw [lin i k lt.le, Nat.dvd_add_right hi] at hk
    exact bucket hd lt ((ha i).symm.of_dvd_left hi |>.dvd_of_dvd_mul_left hk)
  rw [← card_range (N/d+1)]
  apply card_le_card_of_injOn (fun i => i/d)
  · intro i hi
    have h := mem_range.mp (mem_filter.mp hi).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h.le))
  · intro i hi k hk eq
    obtain ⟨_,u⟩ := mem_filter.mp hi
    obtain ⟨_,v⟩ := mem_filter.mp hk
    rcases lt_trichotomy i k with lt|e|gt
    · exact False.elim ((step i k u v lt).ne eq)
    · exact e
    exact False.elim ((step k i v u gt).ne eq.symm)

theorem telescoping (N i : ℕ) :
    N/(i+4)^2 + N/(i+4) ≤ N/(i+3) := by
  have h : N/(i+4)^2 * (i+4) ≤ N/(i+4) := by
    rw [Nat.le_div_iff_mul_le (by omega), mul_assoc, ← sq, mul_comm]
    exact Nat.mul_div_le _ _
  rw [Nat.le_div_iff_mul_le (by omega)]
  nlinarith only [h,Nat.mul_div_le N (i+4), Nat.zero_le (N/(i+4)^2)]

theorem square_sum (N B : ℕ) :
    9*(∑ i ∈ range B, (N/(i+3)^2 + 1)) ≤ 4*N + 9*B := by
  cases B with
  | zero => simp
  | succ B =>
    suffices h : (∑ i ∈ range (B+1), (N/(i+3)^2 + 1)) + N/(B+3) ≤
        N/9 + N/3 + (B+1) by have := Nat.zero_le (N/(B+3)); omega
    induction B with
    | zero => simp; omega
    | succ B ih =>
      rw [sum_range_succ]
      have h := telescoping N B
      rw [show B+1+3 = B+4 by omega]
      omega

def bad (N : ℕ) (f : ℕ → ℕ) := (range N).filter (fun i => ¬ Squarefree (f i))

theorem bad_count (N B : ℕ) (f : ℕ → ℕ) (a : ℕ)
    (ha : ∀ i, a.Coprime (f i)) (even : 2 ∣ a)
    (lin : ∀ i k, i ≤ k → f k = f i + a*(k-i))
    (limit : ∀ i < N, 0 < f i ∧ f i ≤ B) :
    9*(bad N f).card ≤ 4*N + 9*B.sqrt := by
  let F := fun k : ℕ => (range N).filter (fun i => (k+3)^2 ∣ f i)
  have sub : bad N f ⊆ (range B.sqrt).biUnion F := by
    intro i hi
    obtain ⟨hu,hns⟩ := mem_filter.mp hi
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p,hp,hp2⟩ := hns
    have hp' : p ≠ 2 := by
      rintro rfl
      have d2 : 2 ∣ f i := (dvd_mul_right 2 2).trans hp2
      have hh := ((ha i).of_dvd_left even).of_dvd_right d2
      exact (by decide : ¬ Nat.Coprime 2 2) hh
    have p3 : 3 ≤ p := by have := hp.two_le; omega
    obtain ⟨hp0,hp1⟩ := limit i (mem_range.mp hu)
    have small : p ≤ B.sqrt := Nat.le_sqrt.mpr ((Nat.le_of_dvd hp0 hp2).trans hp1)
    apply mem_biUnion.mpr
    refine ⟨p-3,mem_range.mpr (by omega),mem_filter.mpr ⟨hu,?_⟩⟩
    rw [Nat.sub_add_cancel p3, sq]
    exact hp2
  apply le_trans _ (square_sum N B.sqrt)
  apply Nat.mul_le_mul_left
  apply (card_le_card sub).trans
  exact card_biUnion_le.trans (sum_le_sum fun i _ => linear_count f a ha lin N _ (by positivity))

def leftFactor (D i : ℕ) := 1 + D*i
def rightFactor (D i : ℕ) := 1 + D/2 * leftFactor D i
def kernel (D i : ℕ) := leftFactor D i * rightFactor D i
def sifted (D N : ℕ) := (range N).filter (fun i => Squarefree (kernel D (N+i)))

theorem point_bounds (hD : 4 ≤ D) (hi : i < N) :
    D^2*N < point D (N+i) ∧ point D (N+i) ≤ 2*(D^2*N) := by
  unfold point
  constructor
  · nlinarith only [Nat.zero_le D, Nat.zero_le (D^2*i)]
  · nlinarith [Nat.mul_le_mul_left (D^2) (show i+1 ≤ N by omega)]

theorem half (hD : 4 ∣ D) : 2*(D/2) = D ∧ 2 ∣ D/2 := by omega

theorem coprime_factors (D i : ℕ) :
    (leftFactor D i).Coprime (rightFactor D i) := by
  rw [rightFactor, Nat.coprime_add_mul_right_right]
  exact Nat.coprime_one_right _

theorem coprime_mod (hD : 4 ∣ D) (i : ℕ) :
    D.Coprime (leftFactor D i) ∧ D.Coprime (rightFactor D i) := by
  have g : (D/2).Coprime (rightFactor D i) := by
    rw [rightFactor, Nat.coprime_add_mul_left_right]
    exact Nat.coprime_one_right _
  have h := (g.of_dvd_left (half hD).2).mul_left g
  rw [(half hD).1] at h
  rw [leftFactor, Nat.coprime_add_mul_left_right]
  exact ⟨Nat.coprime_one_right _,h⟩

theorem denom_kernel (hD : 4 ∣ D) (j i : ℕ) :
    denom j (point D i) = (2^j)^2 * (2*D) * kernel D i := by
  have eq : point D i + 1 = 2*rightFactor D i := by
    unfold point rightFactor leftFactor
    rw [mul_add 2 1,← mul_assoc 2 (D/2),(half hD).1]
    ring
  have id : (point D i)^2-1 = D * leftFactor D i * (point D i + 1) := by
    unfold point leftFactor
    exact Nat.sub_eq_of_eq_add (by ring)
  unfold denom kernel
  rw [id,eq]
  ring

/-- At least one eighteenth of the progression survives, uniformly
in the size and factorization of D, once N is above the stated bound. -/
theorem sieve (h4 : 4 ∣ D) (hD : 4 ≤ D) (hN : 2592*D^2 ≤ N) :
    N ≤ 18*(sifted D N).card := by
  let f := fun i => leftFactor D (N+i)
  let g := fun i => rightFactor D (N+i)
  let B := 2*(D^2*N)
  have ef : 2 ∣ D := by omega
  have fl (i k : ℕ) (h : i ≤ k) : f k = f i + D*(k-i) := by
    unfold f leftFactor
    rw [Nat.mul_sub_left_distrib]
    have := Nat.mul_le_mul_left D h
    rw [mul_add,mul_add]
    omega
  have gl (i k : ℕ) (h : i ≤ k) : g k = g i + D/2*D*(k-i) := by
    change 1 + D/2 * f k = 1 + D/2 * f i + _
    rw [fl i k h]
    ring
  have gp (i : ℕ) : (D/2*D).Coprime (g i) :=
    ((coprime_mod h4 (N+i)).2.of_dvd_left (by exact ⟨2,by omega⟩ : D/2 ∣ D)).mul_left
      (coprime_mod h4 (N+i)).2
  have bounds (i : ℕ) (hi : i < N) : (0 < f i ∧ f i ≤ B) ∧ (0 < g i ∧ g i ≤ B) := by
    have h : 1 + D * f i ≤ B := (point_bounds hD hi).2
    have le : D/2*f i ≤ D*f i := Nat.mul_le_mul_right _ (by omega)
    have ge : f i ≤ D*f i := Nat.le_mul_of_pos_left _ (by omega)
    have hg : g i = 1 + D/2*f i := rfl
    exact ⟨⟨by unfold f leftFactor; omega,by omega⟩,by omega⟩
  have h1 := bad_count N B f D (fun i => (coprime_mod h4 _).1)
    ef fl (fun i hi => (bounds i hi).1)
  have h2 := bad_count N B g (D/2*D) gp (dvd_mul_of_dvd_right ef _) gl
    (fun i hi => (bounds i hi).2)
  have cov : range N ⊆ sifted D N ∪ (bad N f ∪ bad N g) := by
    intro i hi
    by_cases hf : Squarefree (f i)
    · by_cases hg : Squarefree (g i)
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,(Nat.squarefree_mul
          (coprime_factors D (N+i))).mpr ⟨hf,hg⟩⟩)
      exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hi,hg⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi,hf⟩))
  have total := (card_le_card cov).trans (card_union_le _ _)
  rw [card_range] at total
  have h3 := card_union_le (bad N f) (bad N g)
  have hsq : 36*B.sqrt ≤ N := by
    have hh : B.sqrt*B.sqrt ≤ 2*(D^2*N) := Nat.le_sqrt.mp (le_refl B.sqrt)
    nlinarith only [hh,Nat.mul_le_mul_right N hN,Nat.zero_le N,Nat.zero_le B.sqrt]
  omega

end SqAmplify
