import Recovery

/-! Four-root recovery with no assumed transition. Strict continuation
through a boundary and the ordinary positive greedy algorithm both qualify. -/
namespace SqFour
open Polynomial SqHeight SqOrbit SqProjective SqPade SqRecover Filter SqInertStrictOrbit
noncomputable section

structure Run (n : ℕ → ℕ) (r : ℕ → ℚ) : Prop where
  inc : StrictMono n
  np : ∀ i, 0 < n i
  rp : ∀ i, 0 < r i
  step : ∀ i, r i - 1/(n i:ℚ)^2 = r (i+1)
  size : ∀ i, r i * (n i:ℚ)^2 ≤ 4
  grow : ∀ i, (n i:ℚ)^3 ≤ 8*(n (i+1):ℚ)^2

variable {n : ℕ → ℕ} {r x : ℕ → ℚ} {j : ℕ → ℕ} {A B : Poly}

theorem ordinary (g : SqHeights.Greedy n r) : Run n r :=
  ⟨g.inc,g.pos,g.rp,g.step,fun i => (spacing g.np g.rp g.cut g.step i).1,
    fun i => (spacing g.np g.rp g.cut g.step i).2.le⟩

theorem strict {a m : ℕ} (ap : 0 < a) (mp : 0 < m) (h : 6 ≤ orbN a m 0) :
    Run (orbN a m) (orbR a m) := by
  refine ⟨orbN_strictMono ap h,orbN_pos a m,orbR_pos ap mp,orbR_step ap mp,fun i => ?_,
    fun i => ?_⟩
  · have t := (orb_gap_two_of_ge_six ap h i).1
    have hi := orbR_hi ap mp i (by omega)
    have hn : (2:ℚ) ≤ orbN a m i := by exact_mod_cast (show 2 ≤ orbN a m i by omega)
    rw [Nat.cast_sub (by omega),Nat.cast_one] at hi
    apply (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ (by nlinarith : 0 < ((orbN a m i:ℚ)-1)^2)]
    nlinarith
  · have := (orb_gap_two_of_ge_six ap h i).1
    have t : (orbN a m i:ℚ)^3 < 4*(orbN a m (i+1):ℚ)^2 := by
      exact_mod_cast orb_growth ap i (show 4 ≤ orbN a m i by omega)
    linarith [sq_nonneg (orbN a m (i+1):ℚ)]

theorem gain {u v : ℚ} (hu : 16*8^5 ≤ u) (hv : 0 < v) (g : u^3 ≤ 8*v^2) :
    4*u^7 ≤ v^5 := by
  have up : 0 < u := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  calc
    (4*u^7)^2 = (16*8^5)*u^14 / 8^5 := by ring
    _ ≤ u*u^14 / 8^5 := by gcongr
    _ = (u^3)^5 / 8^5 := by ring
    _ ≤ (8*v^2)^5 / 8^5 := by gcongr
    _ = (v^5)^2 := by ring

theorem Run.cost (g : Run n r) :
    ∃ c : ℚ, 0 < c ∧ ∀ᶠ i : ℕ in atTop, ((i:ℚ)+1)*ht (r i) ≤ c*(n i:ℚ)^5 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (16*8^5 : ℚ)
  let c := ((k:ℚ)+1)*ht (r k)
  have cp : 0 < c := mul_pos (by positivity) (htPos _)
  refine ⟨c,cp,eventually_atTop.mpr ⟨k,fun i hi => ?_⟩⟩
  induction i, hi using Nat.le_induction with
  | base =>
    exact le_mul_of_one_le_right cp.le (one_le_pow₀ (by exact_mod_cast g.np k))
  | succ i hi ih =>
    have u : 16*8^5 ≤ (n i:ℚ) := hk.le.trans (by exact_mod_cast hi.trans (g.inc.id_le i))
    have v := gain u (Nat.cast_pos.mpr (g.np (i+1))) (g.grow i)
    have s := SqGap.subHeight (g.np i) (r i)
    rw [g.step] at s
    calc
      _ ≤ 2*((i:ℚ)+1)*(2*ht (r i)*(n i:ℚ)^2) :=
        mul_le_mul (by push_cast; linarith [(Nat.cast_nonneg i : (0:ℚ) ≤ i)]) s
          (htPos _).le (by positivity)
      _ = ((i:ℚ)+1)*ht (r i)*(4*(n i:ℚ)^2) := by ring
      _ ≤ c*(n i:ℚ)^5*(4*(n i:ℚ)^2) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      _ = c*(4*(n i:ℚ)^7) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left v cp.le

theorem Run.spread (g : Run n r) (k : ℕ) :
    ∃ c : ℚ, 0 < c ∧ ∀ i, (n i:ℚ)^(3^k) ≤ c*(n (i+k):ℚ)^(2^k) := by
  induction k with
  | zero => exact ⟨1,one_pos,by simp⟩
  | succ k ih =>
    obtain ⟨c,cp,h⟩ := ih
    refine ⟨c^3*8^(2^k),by positivity,fun i => ?_⟩
    rw [pow_succ 3,pow_succ 2,pow_mul,pow_mul]
    calc
      _ ≤ (c*(n (i+k):ℚ)^(2^k))^3 := pow_le_pow_left₀ (by positivity) (h i) _
      _ = c^3*((n (i+k):ℚ)^3)^(2^k) := by rw [mul_pow,pow_right_comm _ (2^k)]
      _ ≤ c^3*(8*(n (i+k+1):ℚ)^2)^(2^k) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) (g.grow _) _
      _ = _ := by rw [mul_pow,pow_right_comm _ 2 (2^k),mul_assoc, Nat.add_assoc]

theorem Run.fourth (g : Run n r) :
    ∃ c : ℚ, 0 < c ∧ ∀ i, (n i:ℚ)^10 * r (i+4) ≤ c := by
  obtain ⟨c,cp,h⟩ := g.spread 4
  refine ⟨(c+1)*4,by positivity,fun i => ?_⟩
  have np : (1:ℚ) ≤ n i := by exact_mod_cast g.np i
  have k : (n i:ℚ)^10 ≤ (c+1)*(n (i+4):ℚ)^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity)
    rw [mul_pow,← pow_mul,← pow_mul]
    apply (pow_le_pow_right₀ np (show 10*8 ≤ 3^4 by decide)).trans
    apply (h i).trans
    rw [show 2*8 = 2^4 by decide]
    exact mul_le_mul_of_nonneg_right ((by linarith : c ≤ c+1).trans
      (le_self_pow₀ (by linarith) (by decide : 8 ≠ 0))) (by positivity)
  calc
    _ ≤ (c+1)*(n (i+4):ℚ)^2*r (i+4) := mul_le_mul_of_nonneg_right k (g.rp _).le
    _ = (c+1)*(r (i+4)*(n (i+4):ℚ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (g.size _) (by positivity)

theorem Run.cheap (g : Run n r) (ji : StrictMono j)
    (out : Represents A B x (fun i => (n (j i):ℚ))) :
    Cheap x (fun i => r (j i)) (5*deg A B) := by
  obtain ⟨c,cp,h⟩ := g.cost
  obtain ⟨u,_,up,_,est⟩ := bounds out
  intro b bp
  have big : Tendsto (fun i => (j i:ℚ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ji.tendsto_atTop
  filter_upwards [ji.tendsto_atTop.eventually h,big.eventually (eventually_gt_atTop (b*c*u^5))]
    with i hi hl
  have t := (est i).1
  rw [htNat (g.np _)] at t
  have hp := htPos (x i)
  rw [Nat.mul_comm 5,pow_mul]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (j i:ℚ)+1)
  calc
    _ = b*(((j i:ℚ)+1)*ht (r (j i))) := by ring
    _ ≤ b*(c*(n (j i):ℚ)^5) := mul_le_mul_of_nonneg_left hi bp.le
    _ ≤ b*(c*(u*ht (x i)^deg A B)^5) := by
      apply mul_le_mul_of_nonneg_left _ bp.le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t _) cp.le
    _ = b*c*u^5*(ht (x i)^deg A B)^5 := by ring
    _ < _ := mul_lt_mul_of_pos_right (by linarith) (by positivity)

theorem Run.fourSum (g : Run n r)
    (out : ∀ k < 4, ∃ A B : Poly, Represents A B x (fun i => (n (j i+k):ℚ)))
    (d : ℕ) (pad : ∃ V : Poly, V.natDegree ≤ d ∧ Large x V d) :
    ∃ l, SumForm x (fun i => r (j i)-r (j i+4)) (d+l) := by
  suffices ∀ u ≤ 4, ∃ l, SumForm x (fun i => r (j i)-r (j i+u)) (d+l) from this _ le_rfl
  intro u hu
  induction u with
  | zero =>
    obtain ⟨V,v,k⟩ := pad
    exact ⟨0,0,V,by simp,by simpa using v,by simpa using k,by simp⟩
  | succ u ih =>
    obtain ⟨l,s⟩ := ih (by omega)
    obtain ⟨N,M,rep⟩ := out u hu
    have t := s.add (unitForm (fun i => g.np (j i+u)) rep)
    have e : (fun i => r (j i)-r (j i+u)+1/(n (j i+u):ℚ)^2) =
        fun i => r (j i)-r (j i+u.succ) := by
      funext i
      rw [Nat.add_succ,← g.step]; ring
    rw [e,Nat.add_assoc] at t
    exact ⟨_,t⟩

/-- Four adjacent integral outputs determine the incoming rational tail.
The positions can be any strictly increasing sequence of sample times. -/
theorem recoverFour (g : Run n r) (ji : StrictMono j)
    (first : Represents A B x (fun i => (n (j i):ℚ)))
    (out : ∀ k < 4, ∃ U V : Poly, Represents U V x (fun i => (n (j i+k):ℚ))) :
    ∃ R S : Poly, EventuallyRep x (fun i => r (j i)) R S ∧ deg R S < 5*deg A B := by
  let d := 5*deg A B
  have inj := injective first (fun i k eq => ji.injective
    (g.inc.injective (Nat.cast_injective eq)))
  have pad : ∃ V : Poly, V.natDegree ≤ d ∧ Large x V d :=
    ⟨A^5,by rw [natDegree_pow]; exact Nat.mul_le_mul_left _ (le_max_left _ _),
      (largeOutput (fun i => g.np (j i)) first).pow 5⟩
  obtain ⟨l,s⟩ := g.fourSum out d pad
  have w := (smallOutput (A := A) (B := B) (x := x) (fun i => (n (j i):ℤ))
    ⟨first.1,by simpa using first.2⟩).power 10
  rw [show 10*deg A B = d+d by unfold d; omega] at w
  apply recover inj s w _ (g.cheap ji first)
  obtain ⟨c,cp,h⟩ := g.fourth
  obtain ⟨_,v,_,vp,est⟩ := bounds first
  refine ⟨v^10*c,by positivity,fun i => ?_⟩
  have t := (est i).2
  rw [htNat (g.np _)] at t
  rw [sub_sub_cancel,abs_of_pos (g.rp _),show d+d = deg A B*10 by unfold d; omega,pow_mul]
  calc
    _ ≤ (v*(n (j i):ℚ))^10 * r (j i+4) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg (htPos _).le _) t _) (g.rp _).le
    _ = v^10*((n (j i):ℚ)^10*r (j i+4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h _) (by positivity)

end
end SqFour
