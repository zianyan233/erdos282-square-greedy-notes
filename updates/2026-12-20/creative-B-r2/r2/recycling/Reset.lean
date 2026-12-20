import StrictOrbit

/-! # Uniform denominator growth immediately after a strict hit

This module uses Lab D's formula for the defect at an arbitrary positive B.
The bound holds simultaneously for every B, including the root lcm.
-/

namespace OMA.Reset

def defect (S : ℚ) (B : ℕ) : ℕ := ((S+1/(B:ℚ)^2)*B).den

def cost (x S : ℚ) (B : ℕ) : ℕ := x.den * defect S B

theorem cost_pos (x S : ℚ) (B : ℕ) : 0 < cost x S B :=
  Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)

/-- Clear denominators in the two forms of the same input. -/
theorem clear {x S : ℚ} {l H B : ℕ} (hl : 0 < l) (hb : 0 < B)
    (he : x - S = (H:ℚ) / (l:ℚ)^2) :
    ∃ F : ℤ, (cost x S B : ℤ) * H * B^2 =
      (cost x S B : ℤ) * l^2 + F * l^2 * B := by
  let Y := (S + 1/(B:ℚ)^2)*B
  refine ⟨x.num * B * Y.den - Y.num * x.den, ?_⟩
  have hx : (x.num:ℚ) = x*x.den := (div_eq_iff (by positivity)).mp x.num_div_den
  have hy : (Y.num:ℚ) = Y*Y.den := (div_eq_iff (by positivity)).mp Y.num_div_den
  have hydef : Y = (S + 1/(B:ℚ)^2)*B := rfl
  have hq : cost x S B = x.den * Y.den := rfl
  have ht : (cost x S B:ℚ) * H * B^2 = (cost x S B:ℚ) * l^2 +
      (x.num * (B:ℚ) * Y.den - Y.num * (x.den:ℚ)) * l^2 * B := by
    rw [hq, Nat.cast_mul, hx, hy, hydef, show x = S + (H:ℚ) / (l:ℚ)^2 by linarith]
    field_simp
    ring
  exact_mod_cast ht

/-- Split the two integer quotients hidden in the cleared equation. -/
theorem quotients {l H B Q : ℕ} {F : ℤ} (hl : 0 < l) (hb : 0 < B)
    (hQ : 0 < Q) (hc : H.Coprime l)
    (he : (Q:ℤ) * H * B^2 = (Q:ℤ) * l^2 + F * l^2 * B) :
    ∃ U V : ℕ, 0 < U ∧ 0 < V ∧ l*U = Q*B ∧ B*V = Q*l ∧ U*V = Q^2 ∧
      H * U ≡ V [MOD l] := by
  have hd : l^2 ∣ H * (Q*B^2) := by
    rw [← Int.natCast_dvd_natCast]
    refine ⟨(Q:ℤ)+F*B, ?_⟩
    push_cast
    linear_combination he
  have hu : l ∣ Q * B := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [mul_pow, pow_two Q, mul_assoc]
    exact dvd_mul_of_dvd_right ((hc.pow_right 2).symm.dvd_of_dvd_mul_left hd) _
  obtain ⟨U,hU⟩ := hu
  have hU' : (Q:ℤ) * B = (l:ℤ) * U := by exact_mod_cast hU
  have hF : (Q:ℤ)*l = (B:ℤ) * ((H:ℤ)*U - F*l) := by
    apply mul_left_cancel₀ (show (l:ℤ) ≠ 0 by positivity)
    linear_combination -(he) + (H:ℤ)*B*hU'
  have hv : B ∣ Q*l := by
    rw [← Int.natCast_dvd_natCast]
    refine ⟨(H:ℤ)*U - F*l, ?_⟩
    push_cast
    exact hF
  obtain ⟨V,hV⟩ := hv
  have hV' : (Q:ℤ) * l = (B:ℤ) * V := by exact_mod_cast hV
  have hp : U * V = Q^2 := by
    apply mul_left_cancel₀ (show l * B ≠ 0 by positivity)
    calc
      l * B * (U*V) = l*U*(B*V) := by ring
      _ = Q*B*(Q*l) := by rw [← hU, ← hV]
      _ = l*B*Q^2 := by ring
  have hu0 : 0 < U := Nat.pos_of_ne_zero (by
    intro h
    rw [h, zero_mul] at hp
    exact (show 0 < Q^2 by positivity).ne hp)
  have hv0 : 0 < V := Nat.pos_of_ne_zero (by
    intro h
    rw [h, mul_zero] at hp
    exact (show 0 < Q^2 by positivity).ne hp)
  refine ⟨U,V,hu0,hv0,hU.symm,hV.symm,hp,?_⟩
  rw [Nat.modEq_iff_dvd]
  refine ⟨-F,?_⟩
  push_cast
  apply mul_left_cancel₀ (show (B:ℤ) ≠ 0 by positivity)
  linear_combination hF - hV'

theorem axes {k l H : ℕ} (hl : l = k*(k+1)) (hh : H = 2*k+1) :
    H.Coprime l ∧ H^2 ≡ 1 [MOD l] := by
  have h : H^2 = l*4+1 := by rw [hl, hh]; ring
  have hm : H^2 ≡ 1 [MOD l] := by rw [h]; exact Nat.ModEq.modulus_mul_add
  exact ⟨Nat.coprime_of_mul_modEq_one H (by rw [← pow_two]; exact hm), hm⟩

theorem small_cost {k l H B Q U V : ℕ} (_hk : 0 < k)
    (hl : l = k*(k+1)) (hh : H = 2*k+1)
    (hu : 0 < U) (hv : 0 < V) (hQ : 0 < Q)
    (hU : l*U = Q*B) (hV : B*V = Q*l)
    (hp : U * V = Q^2) (hm : H*U ≡ V [MOD l]) (hs : 2*Q ≤ k) :
    B^2 = H*l^2 ∧ H ≤ Q^2 := by
  obtain ⟨hc,he⟩ := axes hl hh
  have h1 : H*Q < l := by rw [hh, hl]; nlinarith
  have h2 : Q^2 < l := by rw [hl]; nlinarith
  have hu' : U < l := (Nat.le_mul_of_pos_right U hv).trans_lt (hp ▸ h2)
  have hv' : V < l := (Nat.le_mul_of_pos_left V hu).trans_lt (hp ▸ h2)
  have hun : Q < U := by
    by_contra! h
    have h3 := hm.eq_of_lt_of_lt ((Nat.mul_le_mul_left H h).trans_lt h1) hv'
    have hsq : H*B^2 = l^2 := by
      apply mul_left_cancel₀ (show Q ≠ 0 by omega)
      rw [← h3] at hV
      calc
        Q*(H*B^2) = H * B * (Q*B) := by ring
        _ = l * (B*(H*U)) := by rw [← hU]; ring
        _ = Q*l^2 := by rw [hV]; ring
    have hdiv : H ∣ l^2 := hsq ▸ dvd_mul_right _ _
    have : H ∣ 1 := (hc.pow_right 2).dvd_of_dvd_mul_left (by simpa using hdiv)
    have := Nat.le_of_dvd (by decide : 0 < 1) this
    omega
  have hvq : V ≤ Q := by
    by_contra! h
    have := Nat.mul_lt_mul_of_lt_of_lt hun h
    nlinarith
  have hm' : H * V ≡ U [MOD l] := by
    have hx := hm.symm.mul_left H
    rw [← mul_assoc, ← pow_two] at hx
    simpa using hx.trans (he.mul_right U)
  have heq := hm'.eq_of_lt_of_lt ((Nat.mul_le_mul_left H hvq).trans_lt h1) hu'
  constructor
  · apply mul_left_cancel₀ (show Q ≠ 0 by omega)
    rw [← heq] at hU
    calc
      Q*B^2 = B*(Q*B) := by ring
      _ = H*l*(B*V) := by rw [← hU]; ring
      _ = Q*(H*l^2) := by rw [hV]; ring
  · rw [← hp, ← heq, mul_assoc]
    exact Nat.le_mul_of_pos_right H (by positivity)

/-- For a remainder obtained by subtracting 1/(k+1)^2 from a hit 1/k^2,
every possible positive completion root has large defect. -/
theorem after_hit {x S : ℚ} {k B : ℕ} (hk : 0 < k) (hb : 0 < B)
    (he : x - S = 1/(k:ℚ)^2 - 1/((k:ℚ)+1)^2) :
    k < 2 * cost x S B ∨
      B^2 = (2*k+1) * (k*(k+1))^2 ∧ 2*k+1 ≤ (cost x S B)^2 := by
  have hl : 0 < k*(k+1) := by positivity
  have hh : x-S = (↑(2*k+1:ℕ):ℚ) / (↑(k*(k+1):ℕ):ℚ)^2 := by
    rw [he]
    push_cast
    field_simp
    ring
  obtain ⟨F,hF⟩ := clear hl hb hh
  have hc := (axes (k:=k) rfl rfl).1
  have hQ := cost_pos x S B
  obtain ⟨U,V,hu,hv,hU,hV,hp,hm⟩ := quotients hl hb hQ hc hF
  rcases lt_or_ge k (2 * cost x S B) with h|h
  · exact Or.inl h
  · exact Or.inr (small_cost hk rfl rfl hu hv hQ hU hV hp hm h)

end OMA.Reset

namespace OMA.Reset

theorem unavoidable {x S : ℚ} {k B : ℕ} (hk : 9 ≤ k) (hb : 0 < B)
    (he : x - S = 1/(k:ℚ)^2 - 1/((k:ℚ)+1)^2) :
    2*k+1 ≤ (cost x S B)^2 := by
  rcases after_hit (by omega : 0 < k) hb he with h|h
  · have ht := Nat.pow_le_pow_left h.le 2
    nlinarith
  · exact h.2

open OMA.StrictOrbit Filter

def spent (i : ℕ) : ℚ := r 0 - r i

theorem spent_step (i : ℕ) : spent (i+1) = spent i + 1/(n i:ℚ)^2 := by
  unfold spent
  rw [← r_step]
  ring

theorem hit_price {i : ℕ} (hit : r i = 1/((n i:ℚ)-1)^2) :
    defect (spent i) (n i-1) ≤ (r 0).den ∧
      ∀ B : ℕ, 0 < B → 2*(n i-1)+1 ≤ (cost (r 0) (spent (i+1)) B)^2 := by
  have hi := large i
  have hs : (↑(n i - 1 : ℕ):ℚ) = (n i:ℚ)-1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  constructor
  · unfold defect spent
    rw [hs, ← hit, sub_add_cancel, ← hs]
    apply Nat.le_of_dvd (Rat.den_pos _)
    exact (Rat.mul_den_dvd _ _).trans (by simp)
  intro B hb
  apply unavoidable (k := n i - 1) (by omega) hb
  rw [hs, spent_step]
  unfold spent
  rw [hit, sub_add_cancel]
  ring

/-- Universal termination forces simultaneous arithmetic overlap and
large defect for every choice of the next prefix completion. -/
theorem frequent_prices (sq : type_of% @Erdos282.erdos_282.variants.sq) (j : ℕ) :
    ∃ i ≥ j, n i < 4*(4^i)^2*g i^4 ∧ n (i+1) - 1 ∣ M (i+1) ∧ n i ∣ history i * g i ∧
      defect (spent (i+1)) (n (i+1)-1) ≤ (r 0).den ∧
      ∀ B : ℕ, 0 < B → 2*(n (i+1)-1)+1 ≤ (cost (r 0) (spent (i+2)) B)^2 := by
  by_contra hn
  apply disproof_of_avoidance _ sq
  refine eventually_atTop.mpr ⟨j, fun i hi => ?_⟩
  exact lt_of_le_of_ne (r_hi _) (fun he =>
    hn ⟨i,hi,spike_bound i he,recycle i he,overlap i he,hit_price he⟩)

end OMA.Reset

namespace OMA.Reset

/-- Neither medium-sized alternative is supported on the required divisors. -/
theorem blocking {V k l : ℕ} (hk : 15 ≤ k) (hl : l = k*(k+1))
    (hd : V ∣ l^3) (he : 2*V = k+2 ∨ 2*V = 3*k+2) : False := by
  have hz : (l:ℤ) = k*(k+1:ℤ) := by exact_mod_cast hl
  have hd' : (V:ℤ) ∣ (l:ℤ)^3 := by exact_mod_cast hd
  have hez : 2*(V:ℤ) = k+2 ∨ 2*(V:ℤ) = 3*(k:ℤ)+2 := by exact_mod_cast he
  have h8 : (V:ℤ) ∣ 8 := by
    rcases hez with h|h
    · have hm : (2:ℤ) ≡ (l:ℤ) [ZMOD (V:ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨2*((k:ℤ)-1), ?_⟩
        rw [hz]
        linear_combination -((k:ℤ)-1)*h
      exact (hm.pow 3).dvd_iff.mpr hd'
    · have hm : (-2:ℤ) ≡ 9*(l:ℤ) [ZMOD (V:ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨2*(3*(k:ℤ)+1), ?_⟩
        rw [hz]
        linear_combination -(3*(k:ℤ)+1)*h
      have hneg : (V:ℤ) ∣ (-2:ℤ)^3 := (hm.pow 3).dvd_iff.mpr (by
        rw [mul_pow]; exact dvd_mul_of_dvd_right hd' _)
      simpa using hneg
  have h8n : V ∣ 8 := by exact_mod_cast h8
  have := Nat.le_of_dvd (by decide : 0 < 8) h8n
  omega

/-- If the smaller coordinate is at most k, the congruence lifts to
one of two exact equations. The shifted equation costs too much. -/
theorem no_shift {k l H m z : ℕ} (hk : 15 ≤ k)
    (hl : l = k*(k+1)) (hh : H = 2*k+1)
    (hm : 0 < m) (hz : m < z) (hp : m*z ≤ k^2)
    (hc : H*m ≡ z [MOD l]) (hd : H*m = z+l → m ∣ l^3 ∨ z ∣ l^3) :
    H*m = z := by
  have hm' : m ≤ k := by
    by_contra! hx
    nlinarith [Nat.mul_le_mul_left m hz.le]
  have hh' : H*m < 2*l := by
    rw [hh,hl]
    nlinarith [Nat.mul_le_mul_left (2*k+1) hm']
  have hz' : z < l := by
    rw [hl]
    nlinarith [Nat.le_mul_of_pos_left z hm]
  have hzle : z ≤ H*m := hc.symm.le_of_lt_add (by omega)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add hzle).mp hc.symm
  rcases t with _|t
  · simpa using ht
  have he : H*m = z+l := by
    have ht' : t = 0 := by
      by_contra hne
      have := Nat.mul_le_mul_left l (show 2 ≤ t+1 by omega)
      omega
    subst t
    simpa using ht
  have he' := hd he
  rw [hl,hh] at he
  have hm1 : k+1 < 2*m := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul_left k hh]
  have hm2 : 2*m < k+3 := by
    by_contra! h
    have hx : 5*k+3 ≤ 2*z := by
      nlinarith [Nat.mul_le_mul_left (2*k+1) h]
    nlinarith [Nat.mul_le_mul h hx]
  have hm3 : 2*m = k+2 := by omega
  have hz3 : 2*z = 3*k+2 := by nlinarith [congrArg (fun x => x*(2*k+1)) hm3]
  exact (he'.elim (fun hm => blocking hk hl hm (.inl hm3))
    (fun hz => blocking hk hl hz (.inr hz3))).elim

/-- Two exceptional completion roots are the only ones with cost ≤ k. -/
theorem rigid {k l H B Q U V : ℕ} (hk : 15 ≤ k)
    (hl : l = k*(k+1)) (hh : H = 2*k+1)
    (hu : 0 < U) (hv : 0 < V)
    (hU : l*U = Q*B) (hV : B*V = Q*l)
    (hp : U * V = Q^2) (hm : H*U ≡ V [MOD l]) (hs : Q ≤ k) :
    B = l ∨ B^2 = H*l^2 := by
  have hx : U*l^2 = V*B^2 := by
    calc
      U*l^2 = l*(l*U) := by ring
      _ = B*(Q*l) := by rw [hU]; ring
      _ = V*B^2 := by rw [← hV]; ring
  have hdiv : V ∣ U*l^2 := by rw [hx]; exact dvd_mul_right _ _
  have hlift {m z : ℕ} (hmz : (m=U ∧ z=V) ∨ (m=V ∧ z=U))
      (he : H*m = z + l) : V ∣ l^3 := by
    have hd : V ∣ H * (m*l^2) := dvd_mul_of_dvd_right
      (hmz.elim (fun h => h.1.symm ▸ hdiv) (fun h => h.1.symm ▸ dvd_mul_right _ _)) _
    rw [← mul_assoc, he, add_mul] at hd
    have hvd : V ∣ z*l^2 := hmz.elim (fun h => h.2.symm ▸ dvd_mul_right _ _)
      (fun h => h.2.symm ▸ hdiv)
    rw [show (3:ℕ) = 2+1 from rfl, pow_succ']
    exact (Nat.dvd_add_right hvd).mp hd
  obtain ⟨hc,he⟩ := axes hl hh
  rcases lt_trichotomy U V with h|h|h
  · have h3 := no_shift hk hl hh hu h (hp.le.trans (Nat.pow_le_pow_left hs 2)) hm
      (fun hh => Or.inr (hlift (.inl ⟨rfl,rfl⟩) hh))
    rw [← h3] at hx
    have hsq : l^2 = H*B^2 := by
      apply mul_left_cancel₀ (show U ≠ 0 by omega)
      rw [hx]
      ring
    have hdiv' : H ∣ l^2 := by rw [hsq]; exact dvd_mul_right _ _
    have : H ∣ 1 := (hc.pow_right 2).dvd_of_dvd_mul_left (by simpa using hdiv')
    have := Nat.le_of_dvd (by decide : 0 < 1) this
    omega
  · rw [h] at hx
    exact Or.inl ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
      (mul_left_cancel₀ (show V ≠ 0 by omega) hx.symm))
  · have hm' : H * V ≡ U [MOD l] := by
      have hx' := hm.symm.mul_left H
      rw [← mul_assoc, ← pow_two] at hx'
      simpa using hx'.trans (he.mul_right U)
    rw [mul_comm] at hp
    have h3 := no_shift hk hl hh hv h (hp.le.trans (Nat.pow_le_pow_left hs 2)) hm'
      (fun hh => Or.inl (hlift (.inr ⟨rfl,rfl⟩) hh))
    rw [← h3] at hx
    right
    apply mul_left_cancel₀ (show V ≠ 0 by omega)
    rw [← hx]
    ring

theorem sharp {x S : ℚ} {k B : ℕ} (hk : 15 ≤ k) (hb : 0 < B)
    (he : x - S = 1/(k:ℚ)^2 - 1/((k:ℚ)+1)^2)
    (hs : cost x S B ≤ k) :
    B = k*(k+1) ∨ B^2 = (2*k+1)*(k*(k+1))^2 := by
  have hk0 : 0 < k := by omega
  have hl : 0 < k*(k+1) := by positivity
  have hh : x-S = (↑(2*k+1:ℕ):ℚ) / (↑(k*(k+1):ℕ):ℚ)^2 := by
    rw [he]
    push_cast
    field_simp
    ring
  obtain ⟨F,hF⟩ := clear hl hb hh
  have hc := (axes (k:=k) rfl rfl).1
  obtain ⟨U,V,hu,hv,hU,hV,hp,hm⟩ := quotients hl hb (cost_pos _ _ _) hc hF
  exact rigid hk rfl rfl hu hv hU hV hp hm hs

end OMA.Reset
