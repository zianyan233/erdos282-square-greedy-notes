import FormalConjectures.ErdosProblems.«282»

/-!
A kernel-checkable certificate of incompatibility of linear inequalities.
Rows are lists of signed integers. Coordinate zero is the constant and
the remaining coordinates are nonnegative real variables. Rows have the
meaning eval x row ≤ 0. Short lists are padded on the right with zeros.
-/

namespace OMA.Linear

def next (x : ℕ → ℝ) : ℕ → ℝ := fun i => x (i+1)

noncomputable def eval (x : ℕ → ℝ) : List ℤ → ℝ
  | [] => 0
  | a :: u => a * x 0 + eval (next x) u

def axpy (m : ℕ) : List ℤ → List ℤ → List ℤ
  | [], v => v
  | a :: u, [] => m*a :: axpy m u []
  | a :: u, b :: v => (m*a+b) :: axpy m u v

def combine : List (ℕ × List ℤ) → List ℤ
  | [] => []
  | (m,u) :: t => axpy m u (combine t)

def positive : List ℤ → Bool
  | [] => false
  | a :: u => decide (0 < a) && u.all (fun b => decide (0 ≤ b))

inductive Holds (x : ℕ → ℝ) : List (ℕ × List ℤ) → Prop
  | nil : Holds x []
  | cons {m : ℕ} {u : List ℤ} {t : List (ℕ × List ℤ)} :
      eval x u ≤ 0 → Holds x t → Holds x ((m,u)::t)

private theorem eval_axpy (x : ℕ → ℝ) (m : ℕ) (u v : List ℤ) :
    eval x (axpy m u v) = m * eval x u + eval x v := by
  induction u generalizing x v with
  | nil => simp [eval,axpy]
  | cons a u ih =>
    cases v <;> simp only [axpy,eval,ih,Int.cast_mul,Int.cast_add,Int.cast_natCast] <;> ring

private theorem combine_nonpos {x : ℕ → ℝ} {t : List (ℕ × List ℤ)}
    (h : Holds x t) : eval x (combine t) ≤ 0 := by
  induction h with
  | nil => simp [combine, eval]
  | @cons m u t hu _ ih =>
    rw [combine, eval_axpy]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hu) ih

private theorem eval_nonneg {x : ℕ → ℝ} {u : List ℤ}
    (hx : ∀ i, 0 ≤ x i) (hu : ∀ b ∈ u, 0 ≤ b) : 0 ≤ eval x u := by
  induction u generalizing x with
  | nil => simp [eval]
  | cons a u ih =>
    rw [eval]
    exact add_nonneg (mul_nonneg (by exact_mod_cast hu a (by simp)) (hx _))
      (ih (x := next x) (fun i => hx (i+1)) (fun b hb => hu b (by simp [hb])))

/-- All multipliers are natural numbers. A strictly positive constant and
nonnegative variable coefficients in the combination are a contradiction. -/
theorem exclude {x : ℕ → ℝ} (hx0 : x 0 = 1) (hx : ∀ i, 0 ≤ x i)
    (t : List (ℕ × List ℤ)) (hs : positive (combine t) = true) (hh : Holds x t) :
    False := by
  have he := combine_nonpos hh
  cases h : combine t with
  | nil => simp [h, positive] at hs
  | cons a u =>
    rw [h,eval,hx0,mul_one] at he
    simp [h,positive] at hs
    have ha : (0:ℝ) < a := Int.cast_pos.mpr hs.1
    exact (not_lt_of_ge he) (add_pos_of_pos_of_nonneg ha
      (eval_nonneg (x := next x) (fun i => hx (i+1)) hs.2))

end OMA.Linear

#print axioms OMA.Linear.exclude
