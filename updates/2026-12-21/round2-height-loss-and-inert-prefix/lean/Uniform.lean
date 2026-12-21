import Menu

/-! A uniform exponent strictly less than two per step on covered paths. -/
namespace SqUniform
open SqHeight SqGap SqOrbit SqFour SqLoss SqMenu Filter SqInertStrictOrbit
noncomputable section

variable {n : ℕ → ℕ} {r : ℕ → ℚ} {L D : ℕ}

def H (r : ℕ → ℚ) (i : ℕ) : ℚ := 8*ht (r i)

theorem one (r : ℕ → ℚ) (i : ℕ) : 1 ≤ H r i := by
  unfold H; linarith [htOne (r i)]

theorem bound (g : Run n r) (i v : ℕ) : H r (i+v) ≤ H r i^(2^v) := by
  apply (SqHeights.chain (a := H r) (fun j => zero_lt_one.trans_le (one _ _)) _ i v).1
  intro j
  unfold H
  linarith [sqStep g j]

theorem firstLoss (dp : 0 < D) {i : ℕ} (l : Loss r D i) :
    H r (i+3)^D ≤ H r i^(8*D-1) := by
  have e : 8*D-1+1 = 8*D := by omega
  have scale : (8:ℚ)^D ≤ 8^(8*D-1) := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold H
  rw [mul_pow,mul_pow]
  apply mul_le_mul scale _ (pow_nonneg (htPos _).le _) (by positivity)
  apply le_of_mul_le_mul_right _ (htPos (r i))
  rw [← pow_succ,e]
  exact l

theorem propagate (g : Run n r) (dp : 0 < D) (i u v : ℕ) (l : Loss r D (i+u)) :
    H r (i+(u+3+v))^D ≤ H r i^(2^(u+3+v)*D-1) := by
  have p (w : ℕ) := zero_lt_one.trans_le (one r w)
  have ed : 2^u * (8*D-1)*2^v ≤ 2^(u+3+v)*D-1 := by
    rw [pow_add,pow_add,show (2:ℕ)^3 = 8 by decide]
    have le := Nat.mul_le_mul_right (2^v)
      (Nat.mul_le_mul_left (2^u) (show 8*D-1+1 ≤ 8*D by omega))
    rw [Nat.mul_add,Nat.mul_one,Nat.add_mul] at le
    have h : 0 < 2^u * 2^v := by positivity
    rw [show 2^u*8*2^v*D=2^u*(8*D)*2^v by ring]
    omega
  rw [← Nat.add_assoc,← Nat.add_assoc]
  calc
    _ ≤ (H r (i+u+3)^(2^v))^D :=
      pow_le_pow_left₀ (p _).le (bound g _ _) _
    _ = (H r (i+u+3)^D)^(2^v) := pow_right_comm _ _ _
    _ ≤ (H r (i+u)^(8*D-1))^(2^v) :=
      pow_le_pow_left₀ (pow_nonneg (p _).le _) (firstLoss dp l) _
    _ ≤ ((H r i^(2^u))^(8*D-1))^(2^v) := by
      exact pow_le_pow_left₀ (pow_nonneg (p _).le _)
        (pow_le_pow_left₀ (p _).le (bound g i u) _) _
    _ ≤ _ := by rw [← pow_mul,← pow_mul]; exact pow_le_pow_right₀ (one _ _) (by rw [← Nat.mul_assoc]; exact ed)

def base (L D : ℕ) := 2^(L+3)*D-1

theorem deficit (g : Run n r) (dp : 0 < D) (cover : Cover n L D) :
    ∀ᶠ i in atTop, H r (i+(L+3))^D ≤ H r i^base L D := by
  filter_upwards [boundedWait g cover] with i hi
  obtain ⟨u,hu,l⟩ := hi
  simpa only [show u+3+(L-u) = L+3 by omega,base] using propagate g dp i u (L-u) l

/-- The same starting threshold works for every future length. -/
theorem iterate (g : Run n r) (dp : 0 < D) (cover : Cover n L D) :
    ∀ᶠ i in atTop, ∀ k : ℕ,
      H r (i+(L+3)*k)^(D^k) ≤ H r i^(base L D ^ k) := by
  obtain ⟨b,h⟩ := eventually_atTop.mp (deficit g dp cover)
  filter_upwards [eventually_ge_atTop b] with i hi
  intro k
  have p (w : ℕ) := zero_lt_one.trans_le (one r w)
  induction k with
  | zero => simp
  | succ k ih =>
    let s := i+(L+3)*k
    have v := h s (hi.trans (Nat.le_add_right _ _))
    rw [Nat.mul_succ,← Nat.add_assoc,pow_succ D,pow_succ (base L D),
        pow_mul,pow_mul,pow_right_comm _ (D^k)]
    apply (pow_le_pow_left₀ (pow_nonneg (p _).le _) v (D^k)).trans
    rw [pow_right_comm]
    exact pow_le_pow_left₀ (pow_nonneg (p _).le _) ih _

/-- Any family of covered strict continuations has the same exponent loss
for given L and D. The threshold may depend on the orbit and its cover. -/
theorem strictBound {a m : ℕ} (ap : 0 < a) (mp : 0 < m) (start : 6 ≤ orbN a m 0)
    (dp : 0 < D) (cover : Cover (orbN a m) L D) :
    ∀ᶠ i in atTop, ∀ k : ℕ, ((orbN a m (i+(L+3)*k):ℚ)^2)^(D^k)
      ≤ (8 * ht (orbR a m i))^(base L D ^ k) := by
  have g := strict ap mp start
  filter_upwards [iterate g dp cover] with i h
  intro k
  exact (pow_le_pow_left₀ (sq_nonneg _) ((root g _).trans
    (show 4*ht _ ≤ H (orbR a m) (i+(L+3)*k) by
      unfold H; linarith [htPos (orbR a m (i+(L+3)*k))])) _).trans (h k)

end
end SqUniform
