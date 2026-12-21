import Runs

/-! Distinct denominators in a single square class. The two parameters
are an odd Pell power and an independent dyadic exponent. -/

open Finset Erdos282 Filter SqSparse
noncomputable section
namespace SqAmplify
open scoped Classical

def orbit (x d : ℕ) : ℕ → ℕ × ℕ
  | 0 => (x,1)
  | k+1 =>
    let (v,t) := orbit x d k
    ((1+2*d)*v + 2*x*d*t, 2*x*v + (1+2*d)*t)

variable {x d A b m n : ℕ}

theorem orbit_bounds (hx : 8 ≤ x) (hd : x^2 = 1+d) (k : ℕ) :
    let (v,t) := orbit x d k
    v^2 = 1 + d*t^2 ∧ Odd t ∧ 0 < t ∧ x ≤ v ∧
    4^k ≤ v ∧ v ≤ (x + (1+2*d) + 2*x*d)^(k+1) := by
  have hd' : 4 ≤ d := by nlinarith
  induction k with
  | zero =>
    simp only [orbit,pow_zero,Nat.zero_add,pow_one,one_pow,mul_one]
    exact ⟨hd,⟨0,rfl⟩,by decide,le_rfl,by omega,by omega⟩
  | succ k ih =>
    let v := (orbit x d k).1
    let t := (orbit x d k).2
    let C := x + (1+2*d) + 2*x*d
    obtain ⟨he,ho,ht,hv,low,up⟩ := ih
    change v^2 = 1 + d*t^2 at he
    change Odd t at ho
    change 0 < t at ht
    change x ≤ v at hv
    change 4^k ≤ v at low
    change v ≤ C^(k+1) at up
    have tv : t ≤ v := by
      by_contra! gt
      nlinarith [Nat.mul_le_mul_right (t^2) hd', Nat.pow_lt_pow_left gt (by decide : 2 ≠ 0)]
    have rise : 4*v ≤ (1+2*d)*v + 2*x*d*t :=
      (Nat.mul_le_mul_right _ (by omega : 4 ≤ 1+2*d)).trans (Nat.le_add_right _ _)
    simp only [orbit]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · change ((1+2*d)*v+2*x*d*t)^2 = 1+d*(2*x*v+(1+2*d)*t)^2
      have h1 := congrArg (fun a : ℕ => 4*d*v^2*a) hd
      have h2 := congrArg (fun a : ℕ => 4*d^2*t^2*a) hd
      nlinarith only [h1,h2,he]
    · change Odd (2*x*v+(1+2*d)*t)
      obtain ⟨a,ha⟩ := ho
      exact ⟨x*v+a+d*t,by rw [ha]; ring⟩
    · change 0 < 2*x*v+(1+2*d)*t
      positivity
    · change x ≤ (1+2*d)*v + 2*x*d*t
      omega
    · rw [pow_succ']
      exact (Nat.mul_le_mul_left 4 low).trans rise
    · change (1+2*d)*v + 2*x*d*t ≤ C^(k+1+1)
      rw [pow_succ']
      apply le_trans _ (Nat.mul_le_mul_left C up)
      unfold C
      nlinarith only [Nat.mul_le_mul_left (2*x*d) tv,Nat.zero_le (x*v)]

theorem index_unique (hx : 8 ≤ x) (hd : x^2 = 1+d) :
    StrictMono (fun k => (orbit x d k).2) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h := (orbit_bounds hx hd k).2.2.2.1
  simp only [orbit]
  nlinarith only [Nat.mul_le_mul_right (orbit x d k).1 hx,h,hx,
    Nat.zero_le (d*(orbit x d k).2)]

theorem no_shift {i j a c : ℕ} (ha : Odd a) (lt : i < j) (eq : 2^i*a = 2^j*c) :
    False := by
  have de : 2^i*a = 2^i*(2^(j-i)*c) := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le lt.le,eq]
  apply ha.not_two_dvd_nat
  rw [Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^i) de]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : j-i ≠ 0)) _

def level (x d n : ℕ) (z : ℕ × ℕ) := Nat.log 4 (orbit x d (n+z.1)).1 + 1 + z.2
def indexValue (x d n : ℕ) (z : ℕ × ℕ) :=
  d * (2^(level x d n z) * (orbit x d (n+z.1)).2)^2

theorem distinct_denoms (hx : 8 ≤ x) (hd : x^2 = 1+d) (n : ℕ) :
    Function.Injective (indexValue x d n) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ eq
  have hd' : 0 < d := by nlinarith
  unfold indexValue at eq
  have e := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (Nat.eq_of_mul_eq_mul_left hd' eq)
  have hj : level x d n (i,j) = level x d n (k,l) := by
    rcases lt_trichotomy (level x d n (i,j)) (level x d n (k,l)) with lt|h|gt
    · exact False.elim (no_shift (orbit_bounds hx hd (n+i)).2.1 lt e)
    · exact h
    exact False.elim (no_shift (orbit_bounds hx hd (n+k)).2.1 gt e.symm)
  rw [hj] at e
  have hk : i = k := Nat.add_left_cancel ((index_unique hx hd).injective
    (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^level x d n (k,l)) e))
  subst k
  simp only [level,Nat.add_right_inj] at hj
  rw [hj]

def classCount (b m A C n : ℕ) :=
  ((Icc (4^n) (C^n)).filter (fun q : ℕ => (∃ h : ℕ, q = A*h^2) ∧ spike b m q)).card

/-- The finite family exists without any assumption on termination. -/
theorem rectangle (hb : 3 ≤ b) (hm : Odd m) (hc : allowed b m A) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ n : ℕ, 2*b+4 ≤ n → ∃ F : Finset ℕ, F.card = n^2 ∧
      ∀ q ∈ F, q ∈ Icc (4^n) (C^n) ∧ (∃ h : ℕ, q = A*h^2) ∧
        (unit q : ℝ) ∈ Set.Ico 0 (Real.pi^2/6-1) ∧ (stops q → spike b m q) := by
  obtain ⟨x,y,hx,_,hy,hd⟩ := pell_large hc.1 hc.2.1 (Departure.exitRoot (Z b m)^3+8)
  let d := A*y^2
  let B := x + (1+2*d) + 2*x*d
  have hx8 : 8 ≤ x := by omega
  have hd' : x^2 = 1+d := hd
  have hB : 2 ≤ B := by unfold B; omega
  refine ⟨B^8,hB.trans (le_self_pow₀ (by omega : 1 ≤ B) (by decide)),?_⟩
  intro n hn
  refine ⟨((range n) ×ˢ (range n)).image (indexValue x d n),?_,?_⟩
  · rw [card_image_of_injective _ (distinct_denoms hx8 hd' _),card_product,card_range,sq]
  intro q hq
  obtain ⟨⟨i,l⟩,hz,rfl⟩ := mem_image.mp hq
  rw [mem_product,mem_range,mem_range] at hz
  let v := (orbit x d (n+i)).1
  let t := (orbit x d (n+i)).2
  let j := level x d n (i,l)
  obtain ⟨he,_,ht,hv,hk,hu⟩ := orbit_bounds hx8 hd' (n+i)
  change v^2 = 1+d*t^2 at he
  change 0 < t at ht
  change x ≤ v at hv
  change 4^(n+i) ≤ v at hk
  change v ≤ B^(n+i+1) at hu
  have nv := Nat.le_log_of_pow_le (by decide : 1 < (4:ℕ)) hk
  have je : j = Nat.log 4 v + 1 + l := rfl
  have jl : n ≤ j := by omega
  have lo : 2^j ≤ v := by
    apply (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show j ≤ 2*Nat.log 4 v by omega)).trans
    rw [pow_mul]
    exact Nat.pow_log_le_self 4 (by omega)
  have up : v < (2^j)^2 := by
    rw [← pow_mul,mul_comm j,pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < (4:ℕ)) v).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have pell : v^2 = 1+A*(y*t)^2 := by rw [he]; unfold d; ring
  have eq : indexValue x d n (i,l) = denom j v := by
    change d*(2^j*t)^2 = (2^j)^2*(v^2-1)
    rw [he,Nat.add_sub_cancel_left]
    ring
  rw [eq]
  refine ⟨mem_Icc.mpr ⟨?_,?_⟩,⟨2^j*(y*t),?_⟩,unit_admissible _ (hx8.trans hv),
    spike_of_stop hc (modulus_size hb hm).1 (by positivity) pell (hx8.trans hv)
      (by omega) (hn.trans jl) lo up⟩
  · have hh : 0 < v^2-1 := by
      have : 64 ≤ v^2 := by nlinarith
      omega
    apply le_trans _ (Nat.le_mul_of_pos_right ((2^j)^2) hh)
    rw [← pow_mul,mul_comm j,pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < (4:ℕ)) jl
  · calc
      _ ≤ v^2 * v^2 := Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.sub_le _ _)
      _ = v^4 := by ring
      _ ≤ (B^(2*n))^4 := Nat.pow_le_pow_left
        (hu.trans (Nat.pow_le_pow_right (by omega) (by omega))) _
      _ = (B^8)^n := by rw [← pow_mul,← pow_mul,show 2*n*4=8*n by ring]
  · unfold denom
    rw [pell,Nat.add_sub_cancel_left]
    ring

def ClassDeficit : Prop :=
  ∃ b m A : ℕ, 3 ≤ b ∧ Odd m ∧ allowed b m A ∧
    ∀ C : ℕ, 2 ≤ C → ∃ n : ℕ, 2*b+4 ≤ n ∧ classCount b m A C n < n^2

theorem disproof_of_class (h : ClassDeficit) :
    ¬ (type_of% @Erdos282.erdos_282.variants.sq) := by
  obtain ⟨_,_,_,hb,hm,hc,deficit⟩ := h
  obtain ⟨C,hC,fam⟩ := rectangle hb hm hc
  obtain ⟨n,hn,lt⟩ := deficit C hC
  obtain ⟨F,card,cert⟩ := fam n hn
  intro sq
  rw [← card] at lt
  apply lt.not_ge
  apply card_le_card
  intro q hq
  obtain ⟨mem,cl,hx,imp⟩ := cert q hq
  obtain ⟨t,ht⟩ := eventually_atTop.mp (sq _ (Or.inl hx))
  exact mem_filter.mpr ⟨mem,cl,imp ⟨t,ht t le_rfl⟩⟩

theorem prior_implies_class (h : SparseRadical) : ClassDeficit := by
  obtain ⟨b,m,K,hb,hm,bound⟩ := prior_ceiling h
  obtain ⟨A,ha⟩ := allowed_example hb hm
  obtain ⟨H,hH⟩ := exists_nat_gt (Real.exp K)
  refine ⟨b,m,A,hb,hm,ha,?_⟩
  intro C _
  let n := H + 2*b + 4
  have hn : 0 < n := by unfold n; omega
  refine ⟨n,by unfold n; omega,?_⟩
  have zero : classCount b m A C n = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨mem,_,sp⟩ := mem_filter.mp hq
    have large : H < q :=
      ((show H < n by unfold n; omega).trans
        (Nat.lt_pow_self (by decide : 1 < (4:ℕ)))).trans_le (mem_Icc.mp mem).1
    have pos : 0 < q := by omega
    obtain ⟨s,hc,lt⟩ := spike_large pos sp
    have hr : 0 < R s := Nat.radical_pos _
    have hg := Real.log_lt_log (by positivity) (show (q:ℝ)*R s^2 < S s by exact_mod_cast lt)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hg
    norm_num only [Nat.cast_ofNat] at hg
    have big := (Real.lt_log_iff_exp_lt (by positivity : 0 < (q:ℝ))).mpr
      (hH.trans (Nat.cast_lt.mpr large))
    linarith [bound s hc]
  rw [zero]
  positivity

end SqAmplify
