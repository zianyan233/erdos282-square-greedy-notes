import FormalConjectures.ErdosProblems.«282»

/-!
# Forced large dyadic multiples after the Pell prefix

Time zero in the imported recursion is the first subtraction. We work with
the remaining set of available squares throughout. The square descent is
adapted from OMA.OrbitTail.no_three in the supplied synthesis references.
-/

open Erdos282 Finset
namespace Departure

def Seven (e : ℕ) (x : ℚ) : Prop :=
  ∃ a b : ℕ, (a : ZMod 8) = 7 ∧ ¬ 2 ∣ b ∧ x * ((2:ℚ)^e * b)^2 = a

variable {e n k t : ℕ} {x : ℚ} {A : Set ℕ} {s : Finset ℕ}

theorem oddSq (h : ¬ 2 ∣ n) : (n : ZMod 8)^2 = 1 := by
  rw [show n = 2 * (n / 2) + 1 by omega]
  push_cast
  exact (by decide : ∀ z : ZMod 8, (2*z+1)^2 = 1) _

theorem noThree {a b : ℕ} (ha : (a : ZMod 8) = 7)
    (hb : b ≠ 0) (u v w : ℕ) : u^2 + v^2 + w^2 ≠ a * b^2 := by
  induction b using Nat.strong_induction_on generalizing u v w with
  | h b ih =>
    intro he
    by_cases even : 2 ∣ b
    · obtain ⟨j, hj⟩ := even
      have h := congrArg (Nat.cast : ℕ → ZMod 4) he
      rw [hj] at h
      push_cast at h
      have z : ∀ x y z : ZMod 4, x^2 + y^2 + z^2 = 0 → 2*x=0 ∧ 2*y=0 ∧ 2*z=0 := by decide
      rw [mul_pow, show (2:ZMod 4)^2 = 0 by decide, zero_mul, mul_zero] at h
      have div (m : ℕ) (hm : 2 * (m:ZMod 4) = 0) : 2 ∣ m := by
        have : 4 ∣ 2 * m := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hm)
        omega
      obtain ⟨p,q,r⟩ := z _ _ _ h
      obtain ⟨u', rfl⟩ := div u p
      obtain ⟨v', rfl⟩ := div v q
      obtain ⟨w', rfl⟩ := div w r
      rw [hj] at he
      exact ih j (by omega) (by omega) u' v' w' (by linarith)
    · have h := congrArg (Nat.cast : ℕ → ZMod 8) he
      push_cast at h
      rw [ha, oddSq even, mul_one] at h
      exact (by decide : ∀ u v w : ZMod 8, u^2 + v^2 + w^2 ≠ 7) _ _ _ h

/-- Removing a root below the top two required levels preserves the test,
even when the remainder and the clearing factors are not reduced. -/
theorem removeLow (h : Seven e x) (pn : 0 < n) (low : ¬ 2^e ∣ 2*n)
    (pos : 0 ≤ x - 1/(n:ℚ)^2) : Seven e (x - 1/(n:ℚ)^2) := by
  obtain ⟨a,b,ha,hb,eq⟩ := h
  let r := n.factorization 2
  let v := ordCompl[2] n
  have hv : ¬ 2 ∣ v := Nat.not_dvd_ordCompl Nat.prime_two pn.ne'
  have nv : 2^r * v = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have rl : r + 2 ≤ e := by
    by_contra! hh
    apply low
    rw [← nv, ← mul_assoc, ← pow_succ']
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (by omega : e ≤ r + 1)) _
  obtain ⟨d, hd⟩ := Nat.pow_dvd_pow 2 rl
  have id : 2^e * v = 4 * d * n := by rw [hd, ← nv, pow_add]; ring
  have idq : (2:ℚ)^e * v = 4 * d * n := by exact_mod_cast id
  have eq' : (x - 1/(n:ℚ)^2) * ((2:ℚ)^e * (b*v : ℕ))^2 + (4 * d * (b:ℚ))^2 =
      (a:ℚ) * v^2 := by
    rw [Nat.cast_mul, sub_mul, show (2:ℚ)^e * ((b:ℚ)*v) = 2^e * b * v by ring,
      mul_pow, ← mul_assoc x, eq]
    have y : (2:ℚ)^e * b * v = 4 * d * b * n := by linear_combination (b:ℚ) * idq
    rw [← mul_pow, y]
    field_simp
    ring
  have le : (4*d*b)^2 ≤ a*v^2 := by
    have z := le_add_of_nonneg_left (mul_nonneg pos
      (sq_nonneg ((2:ℚ)^e * (b*v : ℕ))))
      (a := (4 * d * (b:ℚ))^2)
    rw [eq'] at z
    exact_mod_cast z
  let l := a*v^2 - (4*d*b)^2
  have lh : l + (4*d*b)^2 = a*v^2 := Nat.sub_add_cancel le
  refine ⟨l, b*v, ?_, Nat.prime_two.not_dvd_mul hb hv, ?_⟩
  · have h8 := congrArg (Nat.cast : ℕ → ZMod 8) lh
    push_cast at h8
    rw [mul_pow, mul_pow, show (4:ZMod 8)^2 = 0 by decide, zero_mul, zero_mul, add_zero,
      ha, oddSq hv, mul_one] at h8
    exact h8
  · have hq : (l:ℚ) + (4*d*(b:ℚ))^2 = (a:ℚ)*v^2 := by exact_mod_cast lh
    linarith only [eq', hq]

/-- Every finite expansion of a tail of this class has at least four
roots divisible by 2^(e-1) when e is positive. -/
theorem fourHigh (h : Seven e (∑ i ∈ s, 1/(i:ℚ)^2)) (pos : ∀ i ∈ s, 0 < i) :
    4 ≤ (s.filter (fun i => 2^e ∣ 2*i)).card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases low : ∃ n ∈ s, ¬ 2^e ∣ 2*n
    · obtain ⟨m,hm,ml⟩ := low
      have sum : (∑ i ∈ s, 1/(i:ℚ)^2) - 1/(m:ℚ)^2 =
          ∑ i ∈ s.erase m, 1/(i:ℚ)^2 := by
        rw [sub_eq_iff_eq_add]; exact (sum_erase_add _ _ hm).symm
      have hs : 0 ≤ (∑ i ∈ s, 1/(i:ℚ)^2) - 1/(m:ℚ)^2 := by rw [sum]; positivity
      have hl := removeLow h (pos m hm) ml hs
      rw [sum] at hl
      exact (ih _ (erase_ssubset hm) hl (fun j hj => pos j (mem_of_mem_erase hj))).trans
        (card_le_card (filter_subset_filter _ (erase_subset _ _)))
    push Not at low
    rw [filter_true_of_mem low]
    obtain ⟨a,b,ha,hb,eq⟩ := h
    let L := ∏ i ∈ s, i
    have lp : L ≠ 0 := prod_ne_zero_iff.mpr (fun i hi => (pos i hi).ne')
    let f := fun i => 2^e*b*(L/i)
    have he : (∑ i ∈ s, f i ^ 2) = a * L^2 := by
      have hq : (∑ i ∈ s, (f i : ℚ)^2) = (a:ℚ)*L^2 := by
        rw [← eq, mul_assoc, sum_mul]
        apply sum_congr rfl
        intro i hi
        have pi := pos i hi
        have lt : ((L/i : ℕ):ℚ)*i = L := by
          exact_mod_cast Nat.div_mul_cancel (show i ∣ L from dvd_prod_of_mem id hi)
        unfold f
        push_cast
        field_simp
        rw [← lt]
        ring
      exact_mod_cast hq
    by_contra! small
    have rep (w : Finset ℕ) :
        (w.card ≤ 1 → ∃ x, (∑ i ∈ w, f i^2) = x^2) ∧
        (w.card ≤ 2 → ∃ x y, (∑ i ∈ w, f i^2) = x^2 + y^2) ∧
        (w.card ≤ 3 → ∃ x y z, (∑ i ∈ w, f i^2) = x^2 + y^2 + z^2) := by
      induction w using Finset.induction_on with
      | empty =>
        exact ⟨fun _ => ⟨0, by simp⟩, fun _ => ⟨0,0,by simp⟩, fun _ => ⟨0,0,0,by simp⟩⟩
      | @insert i w hw ih' =>
        rw [card_insert_of_notMem hw, sum_insert hw]
        refine ⟨fun hh => ⟨f i, ?_⟩, fun hh => ?_, fun hh => ?_⟩
        · have : w = ∅ := card_eq_zero.mp (by omega)
          simp [this]
        · obtain ⟨y, hy⟩ := ih'.1 (by omega)
          exact ⟨f i, y, by rw [hy]⟩
        · obtain ⟨y, z, hy⟩ := ih'.2.1 (by omega)
          exact ⟨f i, y, z, by rw [hy, add_assoc]⟩
    obtain ⟨u,v,w,r⟩ := (rep s).2.2 (by omega)
    exact noThree ha lp u v w (r.symm.trans he)


/-- Availability after deleting some smaller squares. -/
def Available (A : Set ℕ) (k : ℕ) : Prop :=
  A ⊆ {d | IsSquare d} ∧ ∀ j : ℕ, k < j → j^2 ∈ A

/-- Exact record of the remaining choices up to the first zero. -/
inductive Trace : Set ℕ → ℚ → Finset ℕ → Prop where
  | done (A : Set ℕ) : Trace A 0 ∅
  | step {A : Set ℕ} {x : ℚ} {n : ℕ} {s : Finset ℕ} (p : 0 < x)
      (pick : sInf {d : ℕ | d ∈ A ∧ 1/x ≤ (d:ℚ)} = n^2)
      (fresh : n ∉ s) (tail : Trace (A \ {n^2}) (x - 1/(n:ℚ)^2) s) :
      Trace A x (insert n s)

def Spaced (k : ℕ) (s : Finset ℕ) : Prop :=
  (∀ i ∈ s, k < i ∧ k^3 < 4*i^2) ∧ ∀ i ∈ s, ∀ j ∈ s, i < j → i^3 < 4*j^2

theorem afterPick (a : Available A k) (gt : k < n) : Available (A \ {n^2}) n :=
  ⟨fun _ hd => a.1 hd.1, fun j hj =>
    ⟨a.2 j (gt.trans hj), (Nat.pow_lt_pow_left hj (by decide : 2 ≠ 0)).ne'⟩⟩

/-- Recover a finite suffix in the strict range without a bound on its height. -/
theorem collect (a : Available A k) (h : 5 ≤ k) (p : 0 ≤ x)
    (sm : x * (k:ℚ)^3 < 4) (hit : greedyUnitFractionRem A x t = 0) :
    ∃ s, Trace A x s ∧ Spaced k s ∧ s.card ≤ t+1 ∧ x = ∑ i ∈ s, 1/(i:ℚ)^2 := by
  induction t generalizing k x A
  all_goals
    rcases p.eq_or_lt with he | pos
    · subst x
      exact ⟨∅, .done A, by simp [Spaced], by simp, by simp⟩
    let T := {d : ℕ | d ∈ A ∧ 1/x ≤ (d:ℚ)}
    obtain ⟨j,hj⟩ := exists_nat_gt (1/x)
    have hn : T.Nonempty := by
      refine ⟨(j+k+1)^2,a.2 _ (by omega),hj.le.trans ?_⟩
      exact_mod_cast (show j ≤ (j+k+1)^2 by nlinarith)
    obtain ⟨ha, ht⟩ := show sInf T ∈ T from Nat.sInf_mem hn
    obtain ⟨m,hm⟩ := a.1 ha
    rw [← pow_two] at hm
    rw [hm, Nat.cast_pow, div_le_iff₀ pos] at ht
    have grow : k^3 < 4*m^2 := by
      have eq : (k:ℚ)^3 < 4*(m:ℚ)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (k:ℚ)^3 by positivity),
          mul_lt_mul_of_pos_right sm (show 0 < (m:ℚ)^2 by
            by_contra! hn'; nlinarith [sq_nonneg (m:ℚ)])]
      exact_mod_cast eq
    have large : k < m := by
      by_contra! le
      nlinarith [Nat.pow_le_pow_left le 2, Nat.mul_le_mul_right (k^2) h]
    have mp : 0 < m := by omega
    have y : 0 ≤ x - 1/(m:ℚ)^2 := by
      rw [sub_nonneg, div_le_iff₀ (by positivity), mul_comm]; exact ht
    have hi : x * ((m:ℚ)-1)^2 < 1 := by
      by_cases eq : m = k+1
      · rw [eq, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        have hk : (5:ℚ) ≤ k := by exact_mod_cast h
        nlinarith only [sm,mul_le_mul_of_nonneg_left hk
          (show 0 ≤ x * (k:ℚ)^2 by positivity)]
      by_contra! le
      have mem : (m-1)^2 ∈ T := by
        refine ⟨a.2 _ (by omega), ?_⟩
        rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, div_le_iff₀ pos, mul_comm]
        exact le
      have bad := Nat.sInf_le mem
      rw [hm] at bad
      exact (Nat.pow_lt_pow_left (by omega : m-1 < m) (by decide : 2 ≠ 0)).not_ge bad
    have next : (x - 1/(m:ℚ)^2) * (m:ℚ)^3 < 4 := by
      have mq : (5:ℚ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
      have red : (x - 1/(m:ℚ)^2) * (m:ℚ)^3 = x*m^3 - m := by field_simp
      rw [red]
      apply lt_of_mul_lt_mul_right _ (sq_nonneg ((m:ℚ)-1))
      nlinarith [mul_lt_mul_of_pos_right hi (show 0 < (m:ℚ)^3 by positivity)]
    rw [greedyUnitFractionRem, if_neg pos.not_ge] at hit
    dsimp only at hit
    change sInf {d : ℕ | d ∈ A ∧ 1/x ≤ (d:ℚ)} = m^2 at hm
    rw [hm, Nat.cast_pow] at hit
  case zero =>
    refine ⟨{m}, ?_, by simp [Spaced, large, grow], by simp, ?_⟩
    · exact Trace.step pos hm (notMem_empty m) (by rw [hit]; exact .done _)
    · rw [sum_singleton]; exact sub_eq_zero.mp hit
  case succ t ih =>
    obtain ⟨s, tr, sp, card, sum⟩ := ih (afterPick a large) (by omega) y next hit
    have nm : m ∉ s := fun hh => (lt_irrefl _ (sp.1 m hh).1)
    refine ⟨insert m s, .step pos hm nm tr, ?_, ?_, ?_⟩
    · constructor
      · intro i hi'
        rcases mem_insert.mp hi' with h' | h'
        · subst i; exact ⟨large,grow⟩
        · have lt := (sp.1 i h').1
          exact ⟨large.trans lt, grow.trans_le (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left lt.le 2))⟩
      · intro i hi' j hj' ij
        have js : j ∈ s := by
          rcases mem_insert.mp hj' with h' | h'
          · subst j
            rcases mem_insert.mp hi' with h'' | h''
            · omega
            · exact ((sp.1 i h'').1.not_ge ij.le).elim
          · exact h'
        rcases mem_insert.mp hi' with h' | h'
        · subst i; exact (sp.1 j js).2
        · exact sp.2 i h' j js ij
    · rw [card_insert_of_notMem nm]; omega
    · rw [sum_insert nm, ← sum]; ring

/-- Strip a prescribed strict digit, including its deletion from A. -/
theorem strip {y : ℚ} (a : Available A k) (gt : k < n)
    (pos : 0 < y) (eq : x - 1/(n:ℚ)^2 = y)
    (high : x * ((n:ℚ)-1)^2 < 1)
    (hit : greedyUnitFractionRem A x t = 0) :
    ∃ j, t = j+1 ∧ Available (A \ {n^2}) n ∧ greedyUnitFractionRem (A \ {n^2}) y j = 0 := by
  have pn : 0 < n := by omega
  have px : 0 < x := by linarith [show 0 < 1/(n:ℚ)^2 by positivity]
  have pick : sInf {d : ℕ | d ∈ A ∧ 1/x ≤ (d:ℚ)} = n^2 := by
    refine IsLeast.csInf_eq ⟨⟨a.2 n gt, ?_⟩, ?_⟩
    · rw [div_le_iff₀ px, Nat.cast_pow, mul_comm]
      exact (div_le_iff₀ (by positivity : 0 < (n:ℚ)^2)).mp (by linarith)
    · intro i hi
      obtain ⟨j,hj⟩ := a.1 hi.1
      rw [← pow_two] at hj
      have lb := hi.2
      rw [hj, Nat.cast_pow, div_le_iff₀ px, mul_comm] at lb
      rw [hj]
      by_contra! lt
      have jl : (j:ℚ) ≤ n - 1 := by
        rw [le_sub_iff_add_le]
        exact_mod_cast (show j+1 ≤ n by nlinarith)
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (Nat.cast_nonneg j) jl 2) px.le]
  rw [greedyUnitFractionRem, if_neg px.not_ge] at hit
  cases t with
  | zero =>
    simp only [pick,Nat.cast_pow,eq] at hit
    exact (pos.ne' hit).elim
  | succ j =>
    refine ⟨j,rfl,afterPick a gt,?_⟩
    simpa only [pick,Nat.cast_pow,eq] using hit


def grow (z : ℕ) := 2*z^2 - 1

def tower : ℕ → ℕ → ℕ
  | 0, z => z
  | j+1, z => tower j (grow z)

def start (j z : ℕ) : ℚ := 1 / (((2:ℚ)^j)^2 * ((z:ℚ)^2-1))

theorem growCast {z : ℕ} (h : 2 ≤ z) :
    (grow z : ℚ) = 2 * (z:ℚ)^2 - 1 := by
  unfold grow
  rw [Nat.cast_sub (by nlinarith : 1 ≤ 2*z^2)]
  push_cast
  rfl

theorem towerSize (j : ℕ) {z : ℕ} (h : 2 ≤ z) :
    z^(2^j) ≤ tower j z := by
  induction j generalizing z with
  | zero => simp [tower]
  | succ j ih =>
    have hz : z^2 ≤ grow z := by
      unfold grow
      have : 1 ≤ z^2 := by nlinarith
      omega
    rw [tower, pow_succ', pow_mul]
    exact (Nat.pow_le_pow_left hz _).trans (ih (by nlinarith))

theorem towerOdd (j : ℕ) {z : ℕ} (h : 2 ≤ z) (o : z % 2 = 1) :
    (tower j z) % 4 = 1 ∨ (j = 0 ∧ z % 4 = 3) := by
  induction j generalizing z with
  | zero => simp [tower]; rw [← Nat.mod_mod_of_dvd z (by decide : 2 ∣ 4)] at o; omega
  | succ j ih =>
    have a : 2 ≤ grow z := by
      unfold grow
      have : 4 ≤ z^2 := by nlinarith
      omega
    have q : grow z % 4 = 1 := by
      unfold grow
      obtain ⟨v,hv⟩ := Nat.odd_iff.mpr o
      rw [hv, show 2 * (2*v+1)^2 = 4*(2*v^2+2*v)+2 by ring]
      omega
    rw [tower]
    exact Or.inl ((ih a (by omega)).resolve_right (by omega))

/-- The exact quadratic block in the ordinary recursion. -/
theorem peel (j z : ℕ) (a : Available A k) (large : 3 ≤ z) (bound : 2^j ≤ z)
    (gt : k < 2^j * z)
    (hit : greedyUnitFractionRem A (start j z) t = 0) :
    ∃ r B i, t = r+j ∧ Available B i ∧ i < tower j z ∧
      greedyUnitFractionRem B (start 0 (tower j z)) r = 0 := by
  induction j generalizing z k A t with
  | zero =>
    rw [tower]
    exact ⟨t,A,k,rfl,a,by simpa using gt,hit⟩
  | succ j ih =>
    have growing : 2*z < grow z := by
      unfold grow
      have : 2*z+2 ≤ 2*z^2 := by nlinarith
      omega
    have next : 2^(j+1) * z < 2^j * grow z := by
      rw [pow_succ, mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left growing (by positivity)
    have zq : (3:ℚ) ≤ z := by exact_mod_cast large
    have gq : (3:ℚ) ≤ grow z := by exact_mod_cast (show 3 ≤ grow z by omega)
    have pos : 0 < start j (grow z) := by
      have : 0 < (grow z:ℚ)^2-1 := by nlinarith
      unfold start; positivity
    have sq : 0 < (z:ℚ)^2-1 := by nlinarith
    have eq : start (j+1) z - 1/((2^(j+1)*z:ℕ):ℚ)^2 = start j (grow z) := by
      unfold start
      rw [growCast (by omega)]
      push_cast
      rw [pow_succ, show (2*(z:ℚ)^2-1)^2-1 = 4*z^2*((z:ℚ)^2-1) by ring]
      field_simp
      all_goals ring
    have hi : start (j+1) z * (((2^(j+1)*z:ℕ):ℚ)-1)^2 < 1 := by
      unfold start
      push_cast
      have le : (2:ℚ)^(j+1) ≤ z := by exact_mod_cast bound
      have lo : (2:ℚ) ≤ 2^(j+1) := le_self_pow₀ (by norm_num) (by omega)
      rw [one_div, inv_mul_lt_iff₀ (by positivity)]
      nlinarith
    obtain ⟨l,hl,a',hit'⟩ := strip a gt pos eq hi hit
    obtain ⟨r,B,i,hr,aa,lt,h⟩ := ih _ a' (by omega) (by rw [pow_succ] at bound; omega) next hit'
    exact ⟨r,B,i,by omega,aa,lt,h⟩

/-- The dyadic scale increases with every doubling, even though the
multiplier in the root loses a factor of two. -/
theorem advanceSeven (j : ℕ) {z : ℕ} (h : 3 ≤ z) (o : z % 2 = 1)
    (seven : Seven e (start 0 z)) : Seven (e+j) (start 0 (tower j z)) := by
  induction j generalizing z e with
  | zero => exact seven
  | succ j ih =>
    have a : 3 ≤ grow z := by
      unfold grow
      have : 4 ≤ z^2 := by nlinarith
      omega
    have q : grow z % 2 = 1 := by
      unfold grow
      have : 1 ≤ z^2 := by nlinarith
      omega
    rw [tower, show e+(j+1) = e+1+j by omega]
    apply ih a q
    obtain ⟨v,w,hv,hw,hw'⟩ := seven
    refine ⟨v,w*z,hv,Nat.prime_two.not_dvd_mul hw (by omega),?_⟩
    rw [← hw']
    simp only [start, pow_zero, one_pow, one_mul, growCast (show 2 ≤ z by omega)]
    have zq : (3:ℚ) ≤ z := by exact_mod_cast h
    have sq : 0 < (z:ℚ)^2-1 := by nlinarith
    push_cast
    rw [pow_succ (2:ℚ) e, show (2*(z:ℚ)^2-1)^2-1 = 4*z^2*((z:ℚ)^2-1) by ring]
    field_simp
    all_goals ring


def exitRoot (z : ℕ) := z^3 - (z-1)/2

def rest (z : ℕ) : ℚ :=
  1/((z:ℚ)^4*((z:ℚ)^2-1)) - 1/(exitRoot z:ℚ)^2

/-- The three ordinary digits at and after the last scale-one state are
z, z² and z³ - (z-1)/2. All three preserve the post-block dyadic obstruction. -/
theorem exitBlock {z : ℕ} (a : Available A k) (gt : k < z)
    (h : 8 ≤ z) (odd : z % 4 = 1) (ee : 2 ≤ e) (sev : Seven e (start 0 z))
    (hit : greedyUnitFractionRem A (start 0 z) t = 0) :
    ∃ B s, Available B (exitRoot z) ∧ Trace B (rest z) s ∧ Spaced (exitRoot z) s ∧
      s.card + 3 ≤ t+1 ∧ 4 ≤ (s.filter (fun i => 2^e ∣ 2*i)).card := by
  have zq : (8:ℚ) ≤ z := by exact_mod_cast h
  have sq : 0 < (z:ℚ)^2 - 1 := by nlinarith
  have c3 : z ≤ z^3 := le_self_pow₀ (by omega) (by decide)
  have mcast : (exitRoot z : ℚ) = (z:ℚ)^3 - ((z:ℚ)-1)/2 := by
    have r : 2 * exitRoot z + z = 2 * z^3 + 1 := by unfold exitRoot; omega
    have c : 2 * (exitRoot z : ℚ) + z = 2 * (z:ℚ)^3 + 1 := by exact_mod_cast r
    linarith
  have mo : exitRoot z % 2 = 1 := by
    have : z^3 % 2 = 1 := by rw [Nat.pow_mod, show z % 2 = 1 by omega]
    unfold exitRoot
    omega
  have z3 : (z:ℚ)^2 < exitRoot z := by rw [mcast]; nlinarith
  have gt₁ : z < z^2 := by nlinarith
  have gt₂ : z^2 < exitRoot z := by exact_mod_cast z3
  have mp : 0 < exitRoot z := by omega
  let y := 1 / ((z:ℚ)^2 * ((z:ℚ)^2-1))
  let w := 1 / ((z:ℚ)^4 * ((z:ℚ)^2-1))
  have yq : 0 < y := by unfold y; positivity
  have wq : 0 < w := by unfold w; positivity
  have eq₁ : start 0 z - 1/(z:ℚ)^2 = y := by
    unfold start y
    rw [pow_zero, one_pow, one_mul]
    field_simp
    all_goals ring
  have eq₂ : y - 1/((z^2:ℕ):ℚ)^2 = w := by
    unfold y w
    rw [Nat.cast_pow]
    field_simp
    all_goals ring
  have hi₁ : start 0 z * ((z:ℚ)-1)^2 < 1 := by
    unfold start
    rw [pow_zero,one_pow,one_mul,one_div,inv_mul_lt_iff₀ sq]
    nlinarith
  have hi₂ : y * (((z^2:ℕ):ℚ)-1)^2 < 1 := by
    unfold y
    rw [Nat.cast_pow,one_div,inv_mul_lt_iff₀ (by positivity)]
    nlinarith
  have hi₃ : w * ((exitRoot z:ℚ)-1)^2 < 1 := by
    unfold w
    rw [one_div,inv_mul_lt_iff₀ (by positivity),mcast]
    nlinarith [show (z:ℚ)^2 * 8 ≤ (z:ℚ)^3 by nlinarith]
  have rq : 0 < rest z := by
    unfold rest
    rw [sub_pos, one_div_lt_one_div (by positivity) (by positivity),mcast]
    nlinarith [sq_nonneg ((z:ℚ)-1),show (0:ℚ) < (z:ℚ)^3 by positivity]
  obtain ⟨t₁,r₁,a₁,h₁⟩ := strip a gt yq eq₁ hi₁ hit
  obtain ⟨t₂,r₂,a₂,h₂⟩ := strip a₁ gt₁ wq eq₂ hi₂ h₁
  obtain ⟨t₃,r₃,a₃,h₃⟩ := strip a₂ gt₂ rq rfl hi₃ h₂
  have sm : rest z * (exitRoot z:ℚ)^3 < 4 := by
    let m := (exitRoot z:ℚ)
    have mq : 5 ≤ m := by unfold m; exact_mod_cast (show 5 ≤ exitRoot z by omega)
    have sub : rest z * m^3 = w*m^3 - m := by
      unfold rest w m
      field_simp
    change rest z * m^3 < 4
    rw [sub]
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (m-1))
    change w * (m-1)^2 < 1 at hi₃
    nlinarith [mul_lt_mul_of_pos_right hi₃ (show 0 < m^3 by positivity)]
  obtain ⟨s,tr,sp,card,sum⟩ := collect a₃ (by omega) rq.le sm h₃
  have low {i : ℕ} (o : i % 2 = 1) : ¬ 2^e ∣ 2*i := by
    intro d
    have : 4 ∣ 2*i := (Nat.pow_dvd_pow 2 ee).trans d
    omega
  have h' := removeLow sev (by omega : 0 < z) (low (by omega)) (eq₁.symm ▸ yq.le)
  rw [eq₁] at h'
  have o₂ : z^2 % 2 = 1 := by rw [Nat.pow_mod, show z % 2 = 1 by omega]
  have h'' := removeLow h' (by omega : 0 < z^2) (low o₂) (eq₂.symm ▸ wq.le)
  rw [eq₂] at h''
  have rs : Seven e (rest z) := removeLow h'' mp (low mo) rq.le
  rw [sum] at rs
  exact ⟨_,s,a₃,tr,sp,by omega,fourHigh rs (fun i hi => by have := (sp.1 i hi).1; omega)⟩


/-- Four mandatory multiples come with four successive greedy growth costs.
The last one alone has this height, independently of the intervening roots. -/
theorem fourthHeight (sp : Spaced k s) (cnt : 4 ≤ (s.filter (fun i => 2^e ∣ 2*i)).card) :
    ∃ w ∈ s, 2^e ∣ 2*w ∧ k^81 < 4^65*w^16 := by
  let W := s.filter (fun i => 2^e ∣ 2*i)
  obtain ⟨D, sub, size⟩ := Finset.exists_subset_card_eq (show 4 ≤ W.card from cnt)
  let F := D.orderEmbOfFin size
  have mem (i : Fin 4) := mem_filter.mp (sub (D.orderEmbOfFin_mem size i))
  have pair {i j : Fin 4} (lt : i < j) : F i ^ 3 < 4 * F j ^ 2 :=
    sp.2 _ (mem i).1 _ (mem j).1 (F.strictMono lt)
  have g₀ : k ^ 3 < 4 * F 0 ^ 2 := (sp.1 _ (mem 0).1).2
  have g₁ := pair (show (0:Fin 4) < 1 by decide)
  have g₂ := pair (show (1:Fin 4) < 2 by decide)
  have g₃ := pair (show (2:Fin 4) < 3 by decide)
  refine ⟨F 3, (mem 3).1, (mem 3).2, ?_⟩
  calc
    k^81 = (k^3)^27 := by ring
    _ < (4 * F 0 ^ 2)^27 := Nat.pow_lt_pow_left g₀ (by decide)
    _ = 4^27 * (F 0 ^ 3)^18 := by ring
    _ ≤ 4^27 * (4 * F 1 ^ 2)^18 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g₁.le _)
    _ = 4^45 * (F 1 ^ 3)^12 := by ring
    _ ≤ 4^45 * (4 * F 2 ^ 2)^12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g₂.le _)
    _ = 4^57 * (F 2 ^ 3)^8 := by ring
    _ ≤ 4^57 * (4 * F 3 ^ 2)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g₃.le _)
    _ = 4^65 * F 3 ^ 16 := by ring

def seed (b m : ℕ) : ℚ :=
  1/16 + 1/((2:ℚ)^b)^2 + start b (2^b*m)

/-- The sparse set lies in the fixed interior interval, independently of b and m. -/
theorem admissible {b m : ℕ} (hb : 3 ≤ b) (hm : 0 < m) :
    seed b m ∈ Set.Icc (1/20) (1/12) ∧
    (seed b m : ℝ) ∈ Set.Ico 0 (Real.pi^2/6-1) := by
  have u : 8 ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hb
  have a : (8:ℚ) ≤ (2:ℚ)^b := by exact_mod_cast u
  have l : 8 ≤ 2^b*m := by nlinarith
  have z : (8:ℚ) ≤ ((2^b*m:ℕ):ℚ) := by exact_mod_cast l
  have c : (64:ℚ) ≤ ((2:ℚ)^b)^2 := by nlinarith
  have d : (63:ℚ) ≤ ((2^b*m:ℕ):ℚ)^2-1 := by nlinarith
  have upper : seed b m ≤ 1/12 := by
    unfold seed start
    have p := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 64) c
    have q := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 64*63)
      (mul_le_mul c d (by norm_num) (by positivity))
    linarith
  have lower : 1/20 ≤ seed b m := by
    unfold seed start
    have : (0:ℚ) ≤ ((2^b*m:ℕ):ℚ)^2-1 := by linarith
    linarith [show (0:ℚ) ≤ 1/((2:ℚ)^b)^2 by positivity,
      show (0:ℚ) ≤ 1/(((2:ℚ)^b)^2 * (((2^b*m:ℕ):ℚ)^2-1)) by positivity]
  have high : (seed b m:ℝ) ≤ 1/12 := by
    have h : (seed b m:ℝ) ≤ ((1/12:ℚ):ℝ) := by exact_mod_cast upper
    norm_num at h
    exact h
  refine ⟨⟨lower,upper⟩, ?_, ?_⟩
  · exact_mod_cast (show 0 ≤ seed b m by linarith)
  · nlinarith [Real.pi_gt_three]

/-- The Pell tail can be reached after any smaller prescribed prefix. -/
theorem forcedTail {b m : ℕ} (init : Available A k) (ltu : k < 2^b) (hb : 3 ≤ b) (hm : Odd m)
    (hit : greedyUnitFractionRem A (1/((2:ℚ)^b)^2 + start b (2^b*m)) t = 0) :
    let z := tower b (2^b*m)
    (2^b*m)^(2^b) ≤ z ∧ b+8 ≤ t+1 ∧
    ∃ B s, Available B (exitRoot z) ∧ Trace B (rest z) s ∧ Spaced (exitRoot z) s ∧
      s.card + b + 4 ≤ t+1 ∧ 4 ≤ (s.filter (fun i => 2^(2*b) ∣ 2*i)).card ∧
      ∃ w ∈ s, 2^(2*b) ∣ 2*w ∧ exitRoot z ^ 81 < 4^65*w^16 := by
  let u := 2^b
  let T := u*m
  have mp : 0 < m := by obtain ⟨i, hi⟩ := hm; omega
  have u8 : 8 ≤ u := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hb
  have lt : u ≤ T := by unfold T; nlinarith
  have uq : (8:ℚ) ≤ u := by exact_mod_cast u8
  have tq : (u:ℚ) ≤ T := by exact_mod_cast lt
  have tcp : (0:ℚ) < (T:ℚ)^2-1 := by nlinarith
  have up : (u:ℚ) = 2^b := by simp [u]
  have st : 0 < start b T := by unfold start; positivity
  let y := 1/(u:ℚ)^2 + start b T
  have hy : y * ((u:ℚ)-1)^2 < 1 := by
    have he : y = (T:ℚ)^2 / ((u:ℚ)^2 * ((T:ℚ)^2-1)) := by
      unfold y start
      rw [← up]; field_simp; ring
    rw [he, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg (show (0:ℚ) ≤ (T:ℚ)^2 - u^2 by nlinarith)
      (show (0:ℚ) ≤ 2*(u:ℚ)-1 by linarith)]
  have first : greedyUnitFractionRem A y t = 0 := by
    unfold y
    rw [up]
    exact hit
  obtain ⟨t₁,r₁,a₁,h₁⟩ := strip init (show k < u from ltu) st (by unfold y; ring) hy first
  obtain ⟨r,B,i,rr,aa,gt,hh⟩ := peel b T a₁ (by omega) lt
    (show u < u*T by nlinarith) h₁
  have tall := towerSize b (show 2 ≤ T by omega)
  have zz : 8 ≤ tower b T := (u8.trans lt).trans
    ((le_self_pow₀ (by omega : 1 ≤ T) (by positivity : 2^b ≠ 0)).trans tall)
  have step : tower b T = tower (b-1) (grow T) := by
    conv_lhs => rw [show b = b-1+1 by omega, tower]
  have gt3 : 3 ≤ grow T := by
    unfold grow
    have : 4 ≤ T^2 := by nlinarith
    omega
  have odd : grow T % 2 = 1 := by
    have : 1 ≤ T^2 := by nlinarith
    unfold grow; omega
  have zo : tower b T % 4 = 1 := by
    rw [step]; exact (towerOdd _ (by omega : 2 ≤ grow T) odd).resolve_right (by omega)
  have sev : Seven (2*b) (start 0 (tower b T)) := by
    have eight : 8 ∣ T := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hb) m
    have mod : T^2 - 1 = 8 * ((T^2-1)/8) + 7 := by
      have : 8 ∣ T^2 := dvd_pow eight (by decide : 2 ≠ 0)
      have : 1 ≤ T^2 := by nlinarith
      omega
    let q := T^2-1
    have qa : (q : ZMod 8) = 7 := by
      unfold q; rw [mod]; push_cast
      simp [show (8:ZMod 8) = 0 by decide]
    have qb : ¬ 2 ∣ q := by unfold q; omega
    have qc : (q:ℚ) = (T:ℚ)^2 - 1 := by
      unfold q; rw [Nat.cast_sub (by nlinarith : 1 ≤ T^2)]; push_cast; rfl
    have first : Seven (b+1) (start 0 (grow T)) := by
      refine ⟨q,q*m,qa,Nat.prime_two.not_dvd_mul qb (by obtain ⟨i,hi⟩ := hm; omega),?_⟩
      simp only [start, pow_zero, one_pow, one_mul, growCast (show 2 ≤ T by omega)]
      push_cast
      rw [qc, pow_succ (2:ℚ) b, show (2*(T:ℚ)^2-1)^2-1 = 4*T^2*((T:ℚ)^2-1) by ring]
      have tm : (2:ℚ)^b * m = T := by unfold T u; push_cast; rfl
      rw [show (2:ℚ)^b * 2 * (((T:ℚ)^2-1) * m) = 2 * ((T:ℚ)^2-1) * T by
        linear_combination 2 * ((T:ℚ)^2-1) * tm]
      have pp : (T:ℚ) ≠ 0 := by linarith
      field_simp
      all_goals ring
    rw [step, show 2*b = b+1+(b-1) by omega]
    exact advanceSeven _ gt3 odd first
  obtain ⟨C,s,av,tr,sp,sz,cnt⟩ := exitBlock aa gt zz zo (by omega : 2 ≤ 2*b) sev hh
  have len := cnt.trans (card_filter_le _ _)
  exact ⟨tall,by omega,C,s,av,tr,sp,by omega,cnt,fourthHeight sp cnt⟩

/-- Uniform all-height obstruction in the upstream recursion. The suffix
starts after 4, 2^b, b Pell digits and the three exit digits. -/
theorem forcedSuffix {b m : ℕ} (hb : 3 ≤ b) (hm : Odd m)
    (hit : greedyUnitFractionRem {d | IsSquare d} (seed b m) t = 0) :
    let z := tower b (2^b*m)
    (2^b*m)^(2^b) ≤ z ∧ b+9 ≤ t+1 ∧
    ∃ B s, Available B (exitRoot z) ∧ Trace B (rest z) s ∧ Spaced (exitRoot z) s ∧
      s.card + b + 5 ≤ t+1 ∧ 4 ≤ (s.filter (fun i => 2^(2*b) ∣ 2*i)).card ∧
      ∃ w ∈ s, 2^(2*b) ∣ 2*w ∧ exitRoot z ^ 81 < 4^65*w^16 := by
  have mp : 0 < m := by obtain ⟨i,hi⟩ := hm; omega
  have u8 : 8 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hb
  let y := 1/((2:ℚ)^b)^2 + start b (2^b*m)
  have py : 0 < y := by
    have z : (8:ℚ) ≤ ((2^b*m:ℕ):ℚ) := by exact_mod_cast (by nlinarith : 8 ≤ 2^b*m)
    have : 0 < ((2^b*m:ℕ):ℚ)^2-1 := by nlinarith
    unfold y start
    positivity
  have h4 : seed b m * (((4:ℕ):ℚ)-1)^2 < 1 := by
    have bound := (admissible hb mp).1.2
    norm_num; linarith
  have init : Available {d | IsSquare d} 0 :=
    ⟨Set.Subset.rfl,fun i _ => ⟨i, pow_two i⟩⟩
  obtain ⟨t₀,r₀,a₀,h₀⟩ := strip init (show 0 < 4 by decide) py
    (by unfold y seed; push_cast; ring) h4 hit
  obtain ⟨sz,lo,B,s,av,tr,sp,len,cnt,ht⟩ := forcedTail a₀ (by omega : 4 < 2^b) hb hm h₀
  exact ⟨sz,by omega,B,s,av,tr,sp,by omega,cnt,ht⟩

end Departure

#print axioms Departure.oddSq
#print axioms Departure.noThree
#print axioms Departure.removeLow
#print axioms Departure.fourHigh
#print axioms Departure.afterPick
#print axioms Departure.collect
#print axioms Departure.strip
#print axioms Departure.growCast
#print axioms Departure.towerSize
#print axioms Departure.towerOdd
#print axioms Departure.peel
#print axioms Departure.advanceSeven
#print axioms Departure.exitBlock
#print axioms Departure.fourthHeight
#print axioms Departure.admissible
#print axioms Departure.forcedTail
#print axioms Departure.forcedSuffix
