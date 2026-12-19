import FormalConjectures.ErdosProblems.«282»

/-!
# Denominators of degrees in a tower

This file treats the algebra after a limiting degree has been constructed.
It explains why going backwards by quadratic adjunctions cannot absorb
arbitrarily large odd denominators.
-/

namespace OMA.ValueGroup

variable {L : Type} [Field L]

structure Degree (L : Type) [Field L] where
  d : L → ℝ
  mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → d (x*y) = d x + d y
  neg : ∀ x, d (-x) = d x
  add : ∀ {x y}, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → d (x+y) ≤ max (d x) (d y)

variable (v : Degree L)

theorem dpow {x : L} (hx : x ≠ 0) (n : ℕ) : v.d (x^n) = n*v.d x := by
  induction n with
  | zero =>
    have h := v.mul one_ne_zero one_ne_zero
    rw [one_mul] at h
    rw [pow_zero,Nat.cast_zero,zero_mul]
    linarith
  | succ n ih =>
    rw [pow_succ,v.mul (pow_ne_zero _ hx) hx,ih,Nat.cast_succ]
    ring

theorem sum_small {I : Type} (s : Finset I) (f : I → L) (b : ℝ)
    (h : ∀ i ∈ s, f i ≠ 0 → v.d (f i) < b)
    (hne : ∑ i ∈ s, f i ≠ 0) : v.d (∑ i ∈ s, f i) < b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hne ⊢
    have hs := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    by_cases hf : f a = 0
    · rw [hf,zero_add] at hne ⊢
      exact hs hne
    have hb := h a (Finset.mem_insert_self _ _) hf
    by_cases hz : ∑ i ∈ s, f i = 0
    · rwa [hz,add_zero]
    exact lt_of_le_of_lt (v.add hf hz hne) (max_lt hb (hs hz))

variable (K : Type) [Field K] [Algebra K L]

theorem independent {I : Type} [Fintype I] (x : I → L) (hx : ∀ i, x i ≠ 0)
    (hd : ∀ i j, i ≠ j → ∀ a b : K, a ≠ 0 → b ≠ 0 →
       v.d (algebraMap K L a) + v.d (x i) ≠ v.d (algebraMap K L b) + v.d (x j)) :
    LinearIndependent K x := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  let f := fun j => c j • x j
  let S := Finset.univ.filter (fun j => c j ≠ 0)
  obtain ⟨k,hk,hm⟩ := Finset.exists_max_image S (fun j => v.d (f j))
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hck := (Finset.mem_filter.mp hk).2
  have hfk : f k ≠ 0 := smul_ne_zero hck (hx k)
  have heq : ∑ j ∈ Finset.univ.erase k, f j = -f k := by
    apply eq_neg_of_add_eq_zero_left
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    exact hc
  have hlt : v.d (∑ j ∈ Finset.univ.erase k, f j) < v.d (f k) := by
    apply sum_small v _ f _ _ (by rw [heq]; exact neg_ne_zero.mpr hfk)
    intro j hj hj'
    have hcj : c j ≠ 0 := fun e => hj' (by simp [f,e])
    apply lt_of_le_of_ne (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcj⟩))
    simp only [f,Algebra.smul_def]
    rw [v.mul (show algebraMap K L (c j) ≠ 0 by simpa using hcj) (hx j),
      v.mul (show algebraMap K L (c k) ≠ 0 by simpa using hck) (hx k)]
    exact hd j k (Finset.mem_erase.mp hj).1 _ _ hcj hck
  rw [heq,v.neg] at hlt
  exact lt_irrefl _ hlt

variable [FiniteDimensional K L]

theorem collision {x : L} (hx : x ≠ 0) {n : ℕ} (hn : Module.finrank K L < n) :
    ∃ i j : Fin n, i.val < j.val ∧ ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧
      v.d (algebraMap K L a) - v.d (algebraMap K L b) = (j.val-i.val : ℝ)*v.d x := by
  by_contra! h
  have hi : LinearIndependent K (fun i : Fin n => x^i.val) := by
    apply independent v K _ (fun i => pow_ne_zero _ hx)
    intro i j hij a b ha hb he
    rw [dpow v hx,dpow v hx] at he
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h i j hlt a b ha hb (by linarith)
    · exact h j i hgt b a hb ha (by linarith)
  have hh := hi.fintype_card_le_finrank
  rw [Fintype.card_fin] at hh
  exact hn.not_ge hh

theorem twice (h : Module.finrank K L ≤ 2) {x : L} (hx : x ≠ 0) :
    ∃ y : K, y ≠ 0 ∧ v.d (algebraMap K L y) = 2*v.d x := by
  obtain ⟨i,j,hij,a,b,ha,hb,he⟩ := collision v K hx (n := 3) (by omega)
  have hb' : algebraMap K L b ≠ 0 := by simpa using hb
  have hy : algebraMap K L (a/b) ≠ 0 := by simp [ha,hb]
  have heq : v.d (algebraMap K L (a/b)) = (j.val-i.val : ℝ)*v.d x := by
    have H := v.mul hy hb'
    rw [← map_mul,div_mul_cancel₀ _ hb] at H
    linarith
  have hcases : (j.val-i.val : ℝ) = 1 ∨ (j.val-i.val : ℝ) = 2 := by
    have h' : j.val = i.val+1 ∨ j.val = i.val+2 := by omega
    rcases h' with h'|h' <;> rw [h'] <;> push_cast <;> [left;right] <;> ring
  rcases hcases with h1|h2
  · refine ⟨(a/b)^2,by simp [ha,hb],?_⟩
    rw [map_pow,dpow v hy,heq,h1]
    norm_num
  · exact ⟨a/b,div_ne_zero ha hb,by rw [heq,h2]⟩

theorem denominator_bound (h : ∀ a : K, a ≠ 0 → ∃ m : ℤ, v.d (algebraMap K L a) = m)
    {x : L} (hx : x ≠ 0) {p n : ℕ} (hc : n.Coprime p)
    (he : n * v.d x = p) : n ≤ Module.finrank K L := by
  by_contra! hlt
  obtain ⟨i,j,hij,a,b,ha,hb,heq⟩ := collision v K hx hlt
  obtain ⟨m,hm⟩ := h a ha
  obtain ⟨k,hk⟩ := h b hb
  rw [hm,hk] at heq
  have hd : n ∣ (j.val-i.val)*p := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨m-k,?_⟩
    have hr : ((j.val:ℝ)-i.val)*p = n*((m:ℝ)-k) := by rw [heq,← he]; ring
    rw [Nat.cast_mul, Nat.cast_sub hij.le]
    exact_mod_cast hr
  have h' := Nat.le_of_dvd (by omega : 0 < j.val-i.val) (hc.dvd_of_dvd_mul_right hd)
  omega

/-- In a fixed finite extension, multiplication by a power of two
cannot hide the unbounded odd part of a denominator. -/
theorem backward_contradiction
    (h : ∀ a : K, a ≠ 0 → ∃ m : ℤ, v.d (algebraMap K L a) = m)
    (hback : ∀ r : ℕ, ∃ n e : ℕ, 3^r ≤ n ∧ n.Coprime 2 ∧
      ∃ x : L, x ≠ 0 ∧ n*v.d x = (2:ℝ)^e) : False := by
  let r := Module.finrank K L
  obtain ⟨n,e,hle,hc,x,hx,he⟩ := hback r
  have hb := denominator_bound v K h hx (hc.pow_right e) (by push_cast; exact he)
  exact (show r < 3^r from Nat.lt_pow_self (by decide)).not_ge (hle.trans hb)

end OMA.ValueGroup
