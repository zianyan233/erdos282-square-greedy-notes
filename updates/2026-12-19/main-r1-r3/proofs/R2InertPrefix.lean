import FormalConjectures.ErdosProblems.«282»

/-!
The five-root mass estimate for a prescribed inert-prime prefix.
Each layer has nonnegative weight. If it meets root 1 it also meets
another root, the only repeated-maximum hypothesis needed here.
-/

namespace OMA.R2InertPrefix
open scoped Classical

noncomputable def mass {α : Type*} (S : Finset α) (w : α → ℝ) (p : α → Prop) : ℝ :=
  ∑ t ∈ S, if p t then w t else 0

noncomputable def size {α : Type*} (S : Finset α) (w : α → ℝ)
    (m : α → Fin 5 → Prop) (j : Fin 5) : ℝ :=
  mass S w (fun t => m t j)

theorem prefix_layers {α : Type*} (S : Finset α) (w : α → ℝ)
    (m : α → Fin 5 → Prop) (hw : ∀ t ∈ S, 0 ≤ w t)
    (hr : ∀ t ∈ S, m t 1 → m t 0 ∨ m t 2 ∨ m t 3 ∨ m t 4) :
    mass S w (fun t => m t 1 ∨ m t 2) ≤ size S w m 1 + size S w m 2 ∧
    mass S w (fun t => m t 0 ∨ m t 1 ∨ m t 2) -
      2 * mass S w (fun t => m t 0 ∧ ¬m t 3 ∧ ¬m t 4) ≤
        size S w m 3 + size S w m 4 + size S w m 2 := by
  unfold size mass
  constructor
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t ht
    by_cases a : m t 1 <;> by_cases b : m t 2 <;> simp [a,b,hw t ht]
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t ht
    have h := hw t ht
    have r := hr t ht
    by_cases a : m t 3
    · simp [a]
      split_ifs <;> linarith
    by_cases b : m t 4
    · simp [a,b]
      split_ifs <;> linarith
    by_cases c : m t 0
    · simp [a,b,c]
      split_ifs <;> linarith
    by_cases d : m t 2
    · simp [a,b,c,d]
    have e : ¬ m t 1 := by simpa [a,b,c,d] using r
    simp [a,b,c,d,e]

theorem prefix_cost {x L12 L012 H0 u1 u2 u3 u4 : ℝ}
    (hx : x < 27/10)
    (h1 : u1 ≤ 2*x/3-1) (h2 : u2 ≤ 4*x/9-1)
    (h3 : u3 ≤ 8*x/27) (h4 : u4 ≤ 16*x/81)
    (hl : L12 ≤ u1+u2) (hk : L012-2*H0 ≤ u3+u4+u2) :
    L12 ≤ 10*x/9-2 ∧ L012-2*H0 ≤ 40*x/81+4*x/9-1 ∧
      max L12 (L012-2*H0-1) < 1 := by
  refine ⟨by linarith, by linarith, max_lt ?_ ?_⟩ <;> linarith

/- The sharper five-root argument with controlled first two roots. -/

structure Marks where
  z : Bool
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def ind (b : Bool) : ℤ := if b then 1 else 0

def repeated (s : Marks) : Prop :=
  2 ≤ ind s.z + ind s.a + ind s.b + ind s.c + ind s.d

def k1 (s : Marks) : ℤ :=
  ind (s.z || s.a) - 2 * ind (s.z && !(s.b || s.c || s.d))

def k23 (s : Marks) : ℤ :=
  ind (s.z || s.b || s.c) - 2 * ind (s.z && !(s.a || s.d))

def k24 (s : Marks) : ℤ :=
  ind (s.z || s.b || s.d) - 2 * ind (s.z && !(s.a || s.c))

def cost12 (s : Marks) : ℤ :=
  ind (s.a || s.b) - 2 * ind (s.a && !(s.z || s.c || s.d))

theorem phase_layer (s : Marks) (hr : repeated s) :
    2*k1 s + k23 s + k24 s + 2*cost12 s ≤
      4*ind s.a + 2*ind s.b + 2*ind s.c + 2*ind s.d := by
  have h : ∀ z a b c d : Bool, let t : Marks := ⟨z,a,b,c,d⟩
    2 ≤ ind z + ind a + ind b + ind c + ind d →
      2*k1 t + k23 t + k24 t + 2*cost12 t ≤
        4*ind a + 2*ind b + 2*ind c + 2*ind d := by decide +kernel
  exact h s.z s.a s.b s.c s.d hr

noncomputable def total {α : Type*} (S : Finset α) (w : α → ℝ)
    (m : α → Marks) (c : Marks → ℤ) : ℝ :=
  ∑ t ∈ S, w t * (c (m t) : ℝ)

theorem phase_weights {α : Type*} (S : Finset α) (w : α → ℝ) (m : α → Marks)
    (hw : ∀ t ∈ S, 0 ≤ w t) (hr : ∀ t ∈ S, repeated (m t)) :
    2 * total S w m k1 + total S w m k23 + total S w m k24 +
      2 * total S w m cost12 ≤
    4 * total S w m (ind ∘ Marks.a) + 2 * total S w m (ind ∘ Marks.b) +
      2 * total S w m (ind ∘ Marks.c) + 2 * total S w m (ind ∘ Marks.d) := by
  simp only [total, Function.comp_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t ht
  have h := Int.cast_le (R := ℝ) |>.mpr (phase_layer (m t) (hr t ht))
  push_cast at h
  linarith [mul_le_mul_of_nonneg_left h (hw t ht)]

theorem phase_cost {x u1 u2 u3 u4 K1 K23 K24 C : ℝ}
    (hx : x < 729/256) (h1 : u1 ≤ 2*x/3-1) (h2 : u2 ≤ 4*x/9-1)
    (h3 : u3 ≤ 9/16) (h4 : u4 ≤ 3/8)
    (h : 2*K1 + K23 + K24 + 2*C ≤ 4*u1 + 2*u2 + 2*u3 + 2*u4) :
    (32/243 : ℝ) * x < 3/8 ∧ u3+u4 < 1 ∧ u1 < 1 ∧ u2 < 1 ∧
      u2+u3 < 1 ∧ u2+u4 < 1 ∧ (K1 < 1 ∨ K23 < 1 ∨ K24 < 1 ∨ C < 1) := by
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, ?_⟩
  by_contra! hh
  linarith [hh.1,hh.2.1,hh.2.2.1,hh.2.2.2]


/- Omitting layers meeting exactly the first two special roots. -/

def omit01 (s : Marks) : ℤ :=
  ind (s.z || s.a || s.b) - ind (s.z && s.a && !s.b)

theorem joint_layer (s : Marks) (hr : repeated s) :
    k1 s + k23 s + k24 s + omit01 s ≤
      ind s.a + 3*ind s.b + 2*ind s.c + 2*ind s.d := by
  have h : ∀ z a b c d : Bool, let t : Marks := ⟨z,a,b,c,d⟩
    2 ≤ ind z + ind a + ind b + ind c + ind d →
      k1 t + k23 t + k24 t + omit01 t ≤
        ind a + 3*ind b + 2*ind c + 2*ind d := by decide +kernel
  exact h s.z s.a s.b s.c s.d hr

theorem joint_weights {α : Type*} (S : Finset α) (w : α → ℝ) (m : α → Marks)
    (hw : ∀ t ∈ S, 0 ≤ w t) (hr : ∀ t ∈ S, repeated (m t)) :
    total S w m k1 + total S w m k23 + total S w m k24 + total S w m omit01 ≤
    total S w m (ind ∘ Marks.a) + 3 * total S w m (ind ∘ Marks.b) +
      2 * total S w m (ind ∘ Marks.c) + 2 * total S w m (ind ∘ Marks.d) := by
  simp only [total, Function.comp_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t ht
  have h := Int.cast_le (R := ℝ) |>.mpr (joint_layer (m t) (hr t ht))
  push_cast at h
  linarith [mul_le_mul_of_nonneg_left h (hw t ht)]

theorem joint_cost {x u1 u2 u3 u4 K1 K23 K24 C : ℝ}
    (hx : x < 3) (h1 : u1 ≤ 2*x/3-1) (h2 : u2 ≤ 4*x/9-1)
    (h3 : u3 ≤ 0.595) (h4 : u4 ≤ 0.3966)
    (h : K1 + K23 + K24 + C ≤ u1 + 3*u2 + 2*u3 + 2*u4) :
    u1 < 1 ∧ u2+u3 < 1 ∧ u2+u4 < 1 ∧
    (K1 < 1 ∨ K23 < 1 ∨ K24 < 1 ∨ C < 1) := by
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  by_contra! hh
  linarith [hh.1,hh.2.1,hh.2.2.1,hh.2.2.2]

theorem pair_nonzero {K : Type*} [Field K] {a b : K}
    (hb : b ≠ 0) (hi : ∀ t : K, t^2 ≠ -1) : a^2 + b^2 ≠ 0 := by
  intro h
  apply hi (a/b)
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hb), neg_one_mul]
  exact eq_neg_of_add_eq_zero_left h

theorem joint_square {K : Type*} [Field K] {U V y z : K}
    (hv : V ≠ 0) (hy : U + V*y^2 = 0) (hz : U + V*z^2 = 0) :
    y^2 = z^2 := by
  exact mul_left_cancel₀ hv (add_left_cancel (hy.trans hz.symm))

end OMA.R2InertPrefix

#print axioms OMA.R2InertPrefix.prefix_layers
#print axioms OMA.R2InertPrefix.prefix_cost
#print axioms OMA.R2InertPrefix.phase_layer
#print axioms OMA.R2InertPrefix.phase_weights
#print axioms OMA.R2InertPrefix.phase_cost
#print axioms OMA.R2InertPrefix.joint_layer
#print axioms OMA.R2InertPrefix.joint_weights
#print axioms OMA.R2InertPrefix.joint_cost
#print axioms OMA.R2InertPrefix.pair_nonzero
#print axioms OMA.R2InertPrefix.joint_square
