import Reset

/-! # A lower bound for two consecutive completion denominators

The candidate roots B and C are arbitrary. Only the denominator bound
before the first subtraction is needed. The second remainder may not be
a reciprocal square.
-/

namespace OMA.TwoCuts
open OMA.Reset OMA.StrictOrbit

/-- A common multiple of the two costs will be used at both cuts. -/
theorem scale {x S : ℚ} {B D : ℕ} (hb : 0 < B) (hd : cost x S B ∣ D) :
    ∃ F : ℤ, (F:ℚ)*B+D = D*(x-S)*(B:ℚ)^2 := by
  let Y := (S + 1/(B:ℚ)^2)*B
  obtain ⟨m,hm⟩ := hd
  have hm' : D = x.den * Y.den * m := hm
  refine ⟨(x.num * B * Y.den - Y.num * x.den) * m, ?_⟩
  have hx : (x.num:ℚ) = x*x.den := (div_eq_iff (by positivity)).mp x.num_div_den
  have hy : (Y.num:ℚ) = Y*Y.den := (div_eq_iff (by positivity)).mp Y.num_div_den
  have hydef : Y = (S + 1/(B:ℚ)^2)*B := rfl
  rw [hm']
  push_cast
  rw [hx,hy,hydef]
  field_simp
  ring

/-- A denominator at an arbitrary completion still controls the root. -/
theorem bound_dvd {B D m : ℕ} {F A : ℤ}
    (h : (F*B + (D:ℤ))*m^2 = A * B^2) : B ∣ D*m := by
  apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
  rw [← Int.natCast_dvd_natCast]
  refine ⟨((D:ℤ)-F*B)*A + F^2 * m^2, ?_⟩
  push_cast
  linear_combination ((D:ℤ)-F*B)*h

/-- Auxiliary variables independent of any lcm relation between B and C. -/
theorem pair_data {n m A B C D : ℕ} {F G : ℤ} {r s : ℚ}
    (hn : 0 < n) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D)
    (h : r*(m:ℚ)^2 = A)
    (step : r - 1/(n:ℚ)^2 = s)
    (hf : (F:ℚ)*B+D = D*r*(B:ℚ)^2)
    (hg : (G:ℚ)*C+D = D*s*(C:ℚ)^2) :
    B ∣ D*m ∧ ∃ t : ℕ, 0 < t ∧ C*t = D*B*n ∧
      (D:ℤ)^2 * ((F*B+D)*n^2 - (D:ℤ)*B^2) = (G*C+D)*t^2 := by
  have hb' : (F*B + (D:ℤ))*m^2 = ((D:ℤ)*A) * B^2 := by
    have hp : ((F:ℚ)*B+D)*(m:ℚ)^2 = ((D:ℚ)*A) * B^2 := by
      rw [hf, ← h]
      ring
    exact_mod_cast hp
  have he : (G*C + (D:ℤ))*(B*n:ℕ)^2 = ((F*B+D)*n^2 - (D:ℤ)*B^2) * C^2 := by
    have hp : ((G:ℚ)*C + D)*(B*n:ℕ)^2 = (((F:ℚ)*B+D)*n^2 - (D:ℚ)*B^2) * C^2 := by
      rw [hf,hg,← step]
      push_cast
      field_simp
    exact_mod_cast hp
  refine ⟨bound_dvd hb', ?_⟩
  obtain ⟨t,ht⟩ := bound_dvd he
  rw [← mul_assoc] at ht
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,mul_zero] at ht
    exact (show 0 < D*B*n by positivity).ne' ht)
  refine ⟨t,ht0,ht.symm,?_⟩
  have ht' : (D:ℤ) * (B*n:ℕ) = (C:ℤ) * t := by exact_mod_cast (by rw [← mul_assoc, ht] :
    D * (B*n) = C*t)
  apply mul_right_cancel₀ (show (C:ℤ)^2 ≠ 0 by positivity)
  calc
    ((D:ℤ)^2 * ((F*B+D)*n^2 - (D:ℤ)*B^2)) * C^2 =
        (D:ℤ)^2 * (((F*B+D)*n^2 - (D:ℤ)*B^2) * C^2) := by ring
    _ = (G*C+D)*((D:ℤ) * (B*n:ℕ))^2 := by rw [← he]; ring
    _ = _ := by rw [ht']; ring

/-- A nonzero integer slope implies a height lower bound on C, or
else D was large already. -/
theorem spacing {C n D : ℕ} {G : ℤ} {s : ℚ}
    (hn : 0 < n) (hc : 0 < C) (hd : 0 < D) (hs : 0 < s)
    (hh : s*(n:ℚ)^3 < 4)
    (hg : (G:ℚ)*C+D = D*s*(C:ℚ)^2) (hne : s ≠ 1/(C:ℚ)^2) :
    n ≤ 2*D ∨ n^3 < 4*D*C := by
  have hcq : (0:ℚ) < C := by positivity
  have hdq : (0:ℚ) < D := by positivity
  have ht : ((G:ℚ)*C+D)*(n:ℚ)^3 < 4*D*(C:ℚ)^2 := by
    rw [hg]
    have := mul_lt_mul_of_pos_right hh (show (0:ℚ)<D*(C:ℚ)^2 by positivity)
    linarith
  rcases lt_trichotomy G 0 with h|h|h
  · left
    have hp : 0 < G*(C:ℤ)+D := by
      have hr : (0:ℚ)<G*(C:ℚ)+D := by rw [hg]; positivity
      exact_mod_cast hr
    have hp' : (1:ℚ) ≤ (G:ℚ)*C+D := by
      exact_mod_cast (show 1 ≤ G*(C:ℤ)+D by omega)
    have h1 : (n:ℚ)^3 < 4*D*(C:ℚ)^2 := by
      linarith [mul_le_mul_of_nonneg_right hp' (show 0 ≤ (n:ℚ)^3 by positivity)]
    have h2 : n^3 < 4*D*C^2 := by exact_mod_cast h1
    have h3 : C ≤ D := by
      have := mul_le_mul_of_nonneg_right (show G ≤ -1 by omega) (show 0 ≤ (C:ℤ) by positivity)
      omega
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    exact h2.le.trans (by nlinarith [Nat.mul_le_mul_left (4*D) (Nat.pow_le_pow_left h3 2)])
  · subst G
    exfalso
    apply hne
    push_cast at hg
    field_simp
    apply mul_left_cancel₀ hdq.ne'
    linarith
  · right
    have hp : (1:ℚ) ≤ G := by exact_mod_cast (show 1 ≤ G by omega)
    have h1 : (C:ℚ) ≤ G*(C:ℚ)+D := by
      linarith [mul_le_mul_of_nonneg_right hp hcq.le]
    have h2 : (n:ℚ)^3 < 4*D*(C:ℚ) := by
      apply lt_of_mul_lt_mul_left _ hcq.le
      linarith [mul_le_mul_of_nonneg_right h1 (show (0:ℚ) ≤ (n:ℚ)^3 by positivity)]
    exact_mod_cast h2

end OMA.TwoCuts

namespace OMA.TwoCuts

set_option maxHeartbeats 600000 in
/-- Eliminate both completion roots by first reducing modulo B and then n. -/
theorem eliminate {n B C D t : ℕ} {F G : ℤ}
    (ht : C*t = D*B*n) (htn : t ≤ D*n)
    (he : (D:ℤ)^2 * ((F*B+D)*n^2 - (D:ℤ)*B^2) = (G*C+D)*t^2) :
    ∃ w : ℕ, B*w + D*t^2 = D^3*n^2 ∧ n ∣ D*t^2*(D^4*t^2+w^2) := by
  have ht' : (C:ℤ)*t = (D:ℤ)*B*n := by exact_mod_cast ht
  have hx : (D:ℤ)^3*n^2-D*t^2 =
      (B:ℤ)*((D:ℤ)^3*B + G*D*n*t - (D:ℤ)^2*F*n^2) := by
    linear_combination he + G*t*ht'
  have hy : (D:ℤ)*((D:ℤ)^2*B^2+t^2) =
      (n:ℤ)*((D:ℤ)^2*(F*B+D)*n - G*D*B*t) := by
    linear_combination -he - G*t*ht'
  have ht2 : D*t^2 ≤ D^3*n^2 := by
    have h := Nat.mul_le_mul_left D (Nat.pow_le_pow_left htn 2)
    rw [mul_pow] at h
    exact h.trans_eq (by ring)
  have hd : B ∣ D^3*n^2 - D*t^2 := by
    rw [← Int.natCast_dvd_natCast, Int.natCast_sub ht2]
    push_cast
    exact ⟨_,hx⟩
  obtain ⟨w,hw⟩ := hd
  have hw' : B*w + D*t^2 = D^3*n^2 := by rw [← hw, Nat.sub_add_cancel ht2]
  refine ⟨w,hw',?_⟩
  have hwz : (B:ℤ)*w + (D:ℤ)*t^2 = (D:ℤ)^3*n^2 := by exact_mod_cast hw'
  have hwz' : (B:ℤ)*w = (D:ℤ)^3*n^2-D*t^2 := by linarith
  rw [← Int.natCast_dvd_natCast]
  refine ⟨((D:ℤ)^2*(F*B+D)*n - G*D*B*t)*(w:ℤ)^2 -
    (D:ℤ)^7*n*((D:ℤ)^2*n^2-2*t^2), ?_⟩
  push_cast
  have hsq := congrArg (fun a : ℤ => a^2) hwz'
  linear_combination (w:ℤ)^2*hy - (D:ℤ)^3*hsq

/-- A height bound m ≤ R n² controls both unknown quotients. -/
theorem estimates {n B C D t R : ℕ}
    (hn : 0 < n)
    (ht : 0 < t) (he : C*t = D*B*n)
    (hh : n^3 < 4*D*C) (hu : B ≤ D*(R*n^2)) :
    t ≤ (4*R)*D^3 ∧ n^2 ≤ 4*D^2*B := by
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < n^3 by positivity)
    calc
      n^3*t ≤ 4*D*C*t := Nat.mul_le_mul_right _ hh.le
      _ = 4*D*(D*B*n) := by rw [mul_assoc (4*D), he]
      _ ≤ 4*D*(D*(D*(R*n^2))*n) := by gcongr
      _ = n^3*(4*R*D^3) := by ring
  · apply Nat.le_of_mul_le_mul_right _ hn
    calc
      n^2*n = n^3 := by ring
      _ ≤ 4*D*C := hh.le
      _ ≤ 4*D*(C*t) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ ht)
      _ = 4*D^2*B*n := by rw [he]; ring

theorem final_bound {n B C D t R : ℕ} {F G : ℤ}
    (hn : 0 < n) (hb : 0 < B) (hd : 0 < D) (hr : 0 < R)
    (ht : 0 < t) (he : C*t = D*B*n)
    (hh : n^3 < 4*D*C) (hu : B ≤ D*(R*n^2))
    (ha : (D:ℤ)^2 * ((F*B+D)*n^2 - (D:ℤ)*B^2) = (G*C+D)*t^2) :
    n ≤ 2*(4*R)^4 * D^17 := by
  obtain ⟨htb,hn2⟩ := estimates hn ht he hh hu
  by_cases ht' : t ≤ D*n
  · obtain ⟨w,hw,hdiv⟩ := eliminate he ht' ha
    have hw' : w ≤ 4*R*D^5 := by
      apply Nat.le_of_mul_le_mul_left _ hb
      calc
        B*w ≤ D^3*n^2 := by omega
        _ ≤ D^3*(4*D^2*B) := Nat.mul_le_mul_left _ hn2
        _ = B*(4*D^5) := by ring
        _ ≤ B*(4*R*D^5) := by gcongr; omega
    calc
      n ≤ D*t^2*(D^4*t^2+w^2) := Nat.le_of_dvd (by positivity) hdiv
      _ ≤ D*(4*R*D^3)^2*(D^4*(4*R*D^3)^2+(4*R*D^5)^2) := by gcongr
      _ = 2*(4*R)^4 * D^17 := by ring
  · have h1 : n ≤ t := (Nat.le_mul_of_pos_left _ hd).trans (by omega)
    have h2 : 4*R ≤ 2*(4*R)^4 := by
      apply le_trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
      exact Nat.le_mul_of_pos_left _ (by decide)
    exact h1.trans (htb.trans (Nat.mul_le_mul h2 (Nat.pow_le_pow_right hd (by decide))))

end OMA.TwoCuts

namespace OMA.TwoCuts
open OMA.Reset OMA.StrictOrbit

theorem gap (i : ℕ) : r (i+1)*(n i:ℚ)^3 < 4 := by
  have hn : (4:ℚ) ≤ n i := by
    exact_mod_cast (show 4 ≤ n i by have := large i; omega)
  have h1 : (0:ℚ) < n i := by linarith
  have h2 : (0:ℚ) < (n i:ℚ)-1 := by linarith
  rw [← r_step]
  calc
    _ ≤ (1/((n i:ℚ)-1)^2 - 1/(n i:ℚ)^2)*(n i:ℚ)^3 :=
      mul_le_mul_of_nonneg_right (sub_le_sub (r_hi i) le_rfl) (by positivity)
    _ < 4 := by field_simp; nlinarith

theorem no_square {i C : ℕ} (hc : 0 < C)
    (h : r i < 1/((n i:ℚ)-1)^2) : r i ≠ 1/(C:ℚ)^2 := by
  intro he
  have h1 := r_lo i
  rw [he] at h1 h
  have hn : (1:ℚ) < n i := by exact_mod_cast one_lt i
  have hu : 0 < (n i:ℚ)-1 := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, one_mul] at h1 h
  rcases le_or_gt (n i) C with hh|hh
  · have := Nat.pow_le_pow_left hh 2
    exact h1.not_ge (by exact_mod_cast this)
  · have : (C:ℚ)+1 ≤ n i := by exact_mod_cast hh
    nlinarith

/-- Two arbitrary completion roots at consecutive strict-process cuts.
A small joint cost forces an exact upper boundary at the second cut. -/
theorem consecutive {i B C D : ℕ} (hb : 0 < B) (hc : 0 < C) (hd : 0 < D)
    (h : r (i+1) < 1/((n (i+1):ℚ)-1)^2)
    (h0 : cost (r 0) (spent i) B ∣ D)
    (h1 : cost (r 0) (spent (i+1)) C ∣ D) :
    n i ≤ 2*(4*4^i)^4*D^17 := by
  obtain ⟨F,hf⟩ := scale hb h0
  obtain ⟨G,hg⟩ := scale hc h1
  unfold spent at hf hg
  rw [sub_sub_cancel] at hf hg
  have hm := m_pos i
  have hn := n_pos i
  have hr : r i * (M i:ℚ)^2 = A i := by unfold r; field_simp
  obtain ⟨hdiv,t,ht,he,ha⟩ := pair_data hn hb hc hd hr (r_step i) hf hg
  rcases spacing hn hc hd (r_pos _) (gap i) hg (no_square hc h) with hh|hh
  · have hle : D ≤ D^17 := Nat.le_self_pow (by decide) _
    have h2 : 2 ≤ 2*(4*4^i)^4 := Nat.le_mul_of_pos_right _ (by positivity)
    exact hh.trans (Nat.mul_le_mul h2 hle)
  · have hu := (Nat.le_of_dvd (Nat.mul_pos hd hm) hdiv).trans (Nat.mul_le_mul_left D (height i))
    exact final_bound hn hb hd (by positivity) ht he hh hu ha

theorem arbitrary {i B C : ℕ} (hb : 0 < B) (hc : 0 < C)
    (h : r (i+1) < 1/((n (i+1):ℚ)-1)^2) :
    n i ≤ 2*(4*4^i)^4*((r 0).den*defect (spent i) B*defect (spent (i+1)) C)^17 := by
  apply consecutive hb hc _ h
  · exact dvd_mul_right _ _
  · rw [mul_right_comm]
    exact dvd_mul_right _ _
  · exact Nat.mul_pos (cost_pos _ _ _) (Rat.den_pos _)

end OMA.TwoCuts

namespace OMA.TwoCuts
open OMA.Reset OMA.StrictOrbit

/-- No termination hypothesis is used. At every sufficiently late triple of
successive strict cuts, one cut is expensive for all possible completions. -/
theorem every_three (N i : ℕ) (hi : ((r 0).den*(N+1)*(N+1))^17 ≤ i) :
    ∃ j, i ≤ j ∧ j ≤ i+2 ∧ ∀ B : ℕ, 0 < B → N < defect (spent j) B := by
  let K := (r 0).den*(N+1)*(N+1)
  have hk : 0 < K := by unfold K; positivity
  have hi' : K^17 ≤ i := hi
  have hi4 : i < 4^i :=
    (Nat.lt_two_pow_self (n := i)).trans_le (Nat.pow_le_pow_left (by decide) i)
  have h4 : 0 < 4^i := by positivity
  have hhigh : 2*(4*4^i)^4*K^17 < n i := by
    calc
      _ < 2*(4*4^i)^4*(4^i) :=
        Nat.mul_lt_mul_of_pos_left (hi'.trans_lt hi4) (by positivity)
      _ = 2*4^4*(4^i)^5 := by ring
      _ ≤ 4^5*(4^i)^10 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right h4 (by decide))
      _ = (4*(4^i)^2)^5 := by ring
      _ ≤ n i := exponential i
  by_contra! hh
  obtain ⟨B,hb,h0⟩ := hh i le_rfl (by omega)
  obtain ⟨C,hc,h1⟩ := hh (i+1) (by omega) (by omega)
  obtain ⟨E,he,h2⟩ := hh (i+2) (by omega) le_rfl
  rcases (r_hi (i+1)).lt_or_eq with hn|hn
  · have hl : (r 0).den*defect (spent i) B*defect (spent (i+1)) C ≤ K := by
      unfold K
      gcongr <;> omega
    exact hhigh.not_ge ((arbitrary hb hc hn).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 17)))
  · have hl : cost (r 0) (spent (i+2)) E ≤ K := by
      unfold cost K
      apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos N))
      gcongr
      omega
    have hj := (((hit_price hn).2 E he).trans (Nat.pow_le_pow_left hl 2)).trans
      ((Nat.pow_le_pow_right hk (by decide : 2 ≤ 17)).trans hi')
    have hji : i < n (i+1) := (rising.id_le (i+1))
    omega

end OMA.TwoCuts
