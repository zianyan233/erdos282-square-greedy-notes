import FormalConjectures.ErdosProblems.«282»

/-!
# Two completions of a square prefix

A prefix S has a completion at B if B(S + 1/B²) is an integer.
Test this condition again after adding 1/c², at the new root Bc.
We use only the definition of the upstream recursion.
-/
namespace OMA.Recycling
open Erdos282

/-- The two possible orientations of an integral change of numerator. -/
def Bridge (b c k : ℕ) : Prop :=
  c^2 = b^2 + 1 + k*b*c ∨ b^2 + 1 = c^2 + k*b*c

/-- Vieta descent on the larger coordinate. The multiplier divides b,
and the new root c is one modulo the multiplier. -/
theorem descend (b c k : ℕ) (hc : 0 < c) (he : Bridge b c k) :
    ∃ i j : ℕ, b = k*i ∧ c = 1 + k*j := by
  by_cases hb : b = 0
  · subst b
    have h : c^2 = 1 := by rcases he with h | h <;> simp_all
    exact ⟨0,0,by simp,by simp; nlinarith⟩
  have hb' : 0 < b := by omega
  rcases he with h | h
  · have hprod : k*b < c := by
      apply lt_of_mul_lt_mul_right (a := c) <;> nlinarith
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hprod.le
    have hdc : d < c := by
      by_contra! h'
      have hk : k*b = 0 := by omega
      rw [hk] at h
      have : b < c := by nlinarith
      nlinarith
    have hd' : 0 < d := by omega
    have hm : Bridge b d k := by
      right
      rw [hd] at h
      nlinarith
    obtain ⟨i,j,hi,hj⟩ := descend b d k hd' hm
    exact ⟨i,b+j,hi,by rw [hd,hj]; ring⟩
  · have hbc : c ≤ b := by nlinarith [Nat.zero_le (k*b*c)]
    have hprod : k*c ≤ b := by
      apply le_of_mul_le_mul_right _ hb'
      nlinarith
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hprod
    have hdb : d < b := by
      by_contra! h'
      have hk : k*c = 0 := by omega
      rw [mul_right_comm k b c,hk] at h
      nlinarith
    have hm : Bridge d c k := by
      left
      rw [hd] at h
      nlinarith
    obtain ⟨i,j,hi,hj⟩ := descend d c k hc hm
    exact ⟨c+i,j,by rw [hd,hi]; ring,hj⟩
termination_by b+c
decreasing_by all_goals omega


/-- The short root controls its partner even when the ratio is unbounded. -/
theorem height {b c k : ℕ} (hb : 0 < b) (hc : 2 ≤ c) (h : Bridge b c k) :
    b^2 ≤ (c-1)*(c+1)^2 := by
  have pair : ∃ d : ℕ, c^2 = b*d+1 ∧ c ∣ d^2+1 := by
    rcases h with h|h
    · refine ⟨b+k*c,by nlinarith, ?_⟩
      refine ⟨c+k*b+k^2*c,?_⟩
      nlinarith
    · have hl : k*c < b := by
        apply lt_of_mul_lt_mul_right (a := b) <;> nlinarith
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hl.le
      rw [hd] at h
      refine ⟨d,by rw [hd]; nlinarith, ?_⟩
      have hdc : k*d < c := by
        apply lt_of_mul_lt_mul_right (a := c) <;> nlinarith
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hdc.le
      exact ⟨v, by rw [hv] at h ⊢; nlinarith⟩
  obtain ⟨d,hd,hdiv⟩ := pair
  have hdle : c-1 ≤ d^2 := by have := Nat.le_of_dvd (by omega : 0 < d^2+1) hdiv; omega
  have hprod : b*d = (c-1)*(c+1) := by
    have hsub : c-1+1 = c := by omega
    nlinarith
  apply le_of_mul_le_mul_right _ (show 0 < c-1 by omega)
  calc
    b^2*(c-1) ≤ b^2*d^2 := Nat.mul_le_mul_left _ hdle
    _ = (c-1)*(c+1)^2*(c-1) := by rw [← mul_pow,hprod]; ring

/-- Integral numerator after completing the prefix with the single root b. -/
def Close (S : ℚ) (b a : ℕ) : Prop := (S + 1 / (b:ℚ)^2) * b = a

theorem cross {S : ℚ} {b c a z : ℕ} (hb : 0 < b) (hc : 0 < c)
    (h : Close S b a) (h' : Close (S + 1 / (c:ℚ)^2) (b*c) z) :
    b^2 + 1 + a*c*b*c = c^2 + z*b*c := by
  unfold Close at h h'
  push_cast at h'
  field_simp at h h'
  have H : (b:ℚ)^2 + 1 + a*c*b*c = c^2 + z*b*c := by
    linear_combination h' - (c:ℚ)^2*h
  exact_mod_cast H

theorem bridge_data {b c a z : ℕ} (hc : 0 < c)
    (H : b^2 + 1 + a*c*b*c = c^2 + z*b*c) :
    (∃ k, Bridge b c k) ∧ c.Coprime z := by
  have key : ∃ k, Bridge b c k ∧ (a*c = z+k ∨ z = a*c+k) := by
    rcases le_total z (a*c) with he|he
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le he
      rw [hk] at H
      exact ⟨k,Or.inl (by nlinarith),Or.inl hk⟩
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le he
      rw [hk] at H
      exact ⟨k,Or.inr (by nlinarith),Or.inr hk⟩
  obtain ⟨k,hk,ha⟩ := key
  obtain ⟨i,j,_,hj⟩ := descend b c k hc hk
  refine ⟨⟨k,hk⟩,Nat.coprime_of_dvd ?_⟩
  intro p hp hpc hpz
  have hpa := dvd_mul_of_dvd_right hpc a
  have hpk : p ∣ k := by
    rcases ha with h|h
    · rw [h] at hpa
      exact (Nat.dvd_add_right hpz).mp hpa
    · rw [h] at hpz
      exact (Nat.dvd_add_right hpa).mp hpz
  rw [hj] at hpc
  exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_left hpk j)).mp hpc)

/-- A pair of completions forces the entire new root into the new denominator.
The bound uses the reduced denominator of the *second* completion. -/
theorem terminal {S x : ℚ} {b c a z : ℕ} (hb : 0 < b) (hc : 2 ≤ c)
    (h : Close S b a) (h' : Close (S + 1 / (c:ℚ)^2) (b*c) z)
    (hx : x = S + 1/(c:ℚ)^2 + 1/((b:ℚ)*c)^2) :
    c ∣ x.den ∧ (b*c)^2 ≤ (x.den-1)*(x.den+1)^2*x.den^2 := by
  obtain ⟨⟨k,hk⟩,hcop⟩ := bridge_data (by omega) (cross hb (by omega) h h')
  have H : (x.num:ℚ) * (b*c:ℕ) = z * (x.den:ℚ) := by
    unfold Close at h'
    push_cast at h' ⊢
    rw [← hx, ← x.num_div_den] at h'
    have : 0 < x.den := x.den_pos
    field_simp at h'
    linarith
  have hi : x.num * ((b:ℤ)*c) = (z:ℤ) * x.den := by exact_mod_cast H
  have hdiv : c ∣ x.den := by
    apply hcop.dvd_of_dvd_mul_left
    rw [← Int.natCast_dvd_natCast]
    push_cast
    rw [← hi]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  refine ⟨hdiv, ?_⟩
  have hl := Nat.le_of_dvd x.den_pos hdiv
  rw [mul_pow]
  calc
    b^2*c^2 ≤ (c-1)*(c+1)^2*c^2 := Nat.mul_le_mul_right _ (height hb hc hk)
    _ ≤ _ := by gcongr

theorem upper {b c k : ℕ} (hb : 0 < b) (hc : 2 ≤ c) (h : Bridge b c k) :
    c ≤ b^2+1 := by
  rcases h with h|h
  · have hprod : k*b < c := by
      apply lt_of_mul_lt_mul_right (a := c) <;> nlinarith
    nlinarith [Nat.mul_le_mul_right c (show k*b+1 ≤ c from hprod)]
  · nlinarith [Nat.zero_le (k*b*c)]

/-- If the current input exceeds the completed prefix, rational spacing
forces the root to be small. -/
theorem above {S x : ℚ} {b c a : ℕ} (hb : 0 < b) (hc : 2 ≤ c)
    (h : Close S b a) (hhi : x - S < 1/((c:ℚ)-1)^2)
    (hgt : S + 1/(b:ℚ)^2 < x) :
    (c-1)^2 < x.den*b := by
  have hq := x.den_pos
  have hh : (a:ℤ) * x.den < x.num * b := by
    have H : (a:ℚ) * x.den < x.num * b := by
      unfold Close at h
      rw [← h]
      rw [← x.num_div_den] at hgt
      replace hgt := (lt_div_iff₀ (by positivity)).mp hgt
      nlinarith [mul_lt_mul_of_pos_right hgt (show 0 < (b:ℚ) by positivity)]
    exact_mod_cast H
  have hh' : (a:ℚ)*x.den + 1 ≤ x.num * (b:ℚ) := by
    exact_mod_cast (show (a:ℤ)*x.den + 1 ≤ x.num*(b:ℤ) by omega)
  have hm : 1 / ((x.den:ℚ)*b) < x - S := by
    unfold Close at h
    rw [← h] at hh'
    have h1 : (x.num:ℚ) = x * x.den := by
      exact (div_eq_iff (by positivity)).mp x.num_div_den
    rw [h1] at hh'
    rw [div_lt_iff₀ (by positivity)]
    have h2 : 0 < 1/(b:ℚ)^2 * b * x.den := by positivity
    linarith
  have hc' : (1:ℚ) < c := by exact_mod_cast (show 1 < c by omega)
  have hd : 0 < ((c:ℚ)-1)^2 := by positivity
  have hh'' := (div_lt_div_iff₀ (by positivity) hd).mp (hm.trans hhi)
  simp only [one_mul] at hh''
  rw [show (c:ℚ)-1 = ↑(c-1:ℕ) by rw [Nat.cast_sub (by omega)]; norm_num] at hh''
  exact_mod_cast hh''

/-- At a fixed input, two adjacent completion conditions are impossible
at a root exceeding q²+4. This does not assume a terminal trajectory. -/
theorem horizon {S x : ℚ} {b c a z : ℕ} (hb : 0 < b) (hc : 2 ≤ c)
    (h : Close S b a) (h' : Close (S + 1 / (c:ℚ)^2) (b*c) z)
    (hlo : 1/(c:ℚ)^2 ≤ x-S) (hhi : x-S < 1/((c:ℚ)-1)^2) :
    c ≤ x.den^2 + 4 := by
  obtain ⟨⟨k,hk⟩,_⟩ := bridge_data (by omega) (cross hb (by omega) h h')
  have hq := x.den_pos
  rcases lt_trichotomy x (S + 1/(b:ℚ)^2) with hl|he|hg
  · have hh : x.num * (b:ℤ) < (a:ℤ)*x.den := by
      have H : (x.num:ℚ) * b < a * (x.den:ℚ) := by
        unfold Close at h
        rw [← h]
        rw [← x.num_div_den] at hl
        replace hl := (div_lt_iff₀ (by positivity)).mp hl
        linarith [mul_lt_mul_of_pos_right hl (show 0 < (b:ℚ) by positivity)]
      exact_mod_cast H
    have hh' : (x.num:ℚ)*b + 1 ≤ a*(x.den:ℚ) := by
      exact_mod_cast (show x.num * (b:ℤ)+1 ≤ (a:ℤ)*x.den by omega)
    have h1 : (x.num:ℚ) = x * x.den := (div_eq_iff (by positivity)).mp x.num_div_den
    unfold Close at h
    rw [h1,← h] at hh'
    have hpos : S < x := by linarith [show 0 < 1/(c:ℚ)^2 by positivity]
    have h2 : (b:ℚ) < x.den := by
      field_simp at hh'
      linarith [mul_lt_mul_of_pos_right hpos (show 0 < (x.den:ℚ)*b^2 by positivity)]
    have h3 : b < x.den := by exact_mod_cast h2
    nlinarith [upper hb hc hk]
  · rw [he,add_sub_cancel_left] at hlo hhi
    have hbc : c ≤ b := by
      have hc' : (1:ℚ) < c := by exact_mod_cast (show 1 < c by omega)
      have hl := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hhi
      simp only [one_mul] at hl
      by_contra! hbc
      have hm : (b:ℚ)+1 ≤ c := by exact_mod_cast hbc
      nlinarith
    have hcb : b ≤ c := by
      have hl := (div_le_div_iff₀ (by positivity) (by positivity)).mp hlo
      simp only [one_mul] at hl
      by_contra! hcb
      have hm : (c:ℚ) < b := by exact_mod_cast hcb
      nlinarith
    have : c = b := by omega
    subst c
    rcases hk with hk|hk
    · omega
    · have h1 : k*b*b = 1 := by omega
      have h2 : b ∣ 1 := h1 ▸ dvd_mul_left b (k*b)
      have := Nat.le_of_dvd (by decide : 0 < 1) h2
      omega
  · have h1 := above hb hc h hhi hg
    have h2 := height hb hc hk
    have h3 : (c-1)^4 < x.den^2*((c-1)*(c+1)^2) := by
      calc
        (c-1)^4 = ((c-1)^2)^2 := by ring
        _ < (x.den*b)^2 := Nat.pow_lt_pow_left h1 (by decide)
        _ ≤ _ := by rw [mul_pow]; gcongr
    have h4 : (c-1)^3 < x.den^2*(c+1)^2 := by
      apply lt_of_mul_lt_mul_right (a := c-1)
      · linarith
      · omega
    by_contra! hg'
    have hx := Nat.mul_le_mul_right ((c+1)^2) (show x.den^2+5 ≤ c by omega)
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ c by omega)
    rw [hm, Nat.add_sub_cancel_left] at h4
    rw [hm] at hx
    nlinarith
end OMA.Recycling

#print axioms OMA.Recycling.descend
#print axioms OMA.Recycling.terminal
#print axioms OMA.Recycling.horizon

namespace OMA.Recycling

/-- The denominator after dividing the completed sum's denominator by
its common part with the proposed final root. There is no requirement
that the sum be a greedy expansion. -/
def defect (S : ℚ) (B : ℕ) : ℕ := ((S+1/(B:ℚ)^2)*B).den

theorem clear_defect {S : ℚ} {B D : ℕ} (hS : 0 ≤ S) (h : defect S B ∣ D) :
    ∃ a : ℕ, (S + 1/(B:ℚ)^2) * B * D = a := by
  let f := (S+1/(B:ℚ)^2)*B
  have hf : 0 ≤ f := by unfold f; positivity
  change f.den ∣ D at h
  obtain ⟨k,hk⟩ := h
  have hden := f.den_pos
  have hn : (f.num:ℚ) = f * f.den := (div_eq_iff (by positivity)).mp f.num_div_den
  have hnp : 0 ≤ f.num := by
    have h' : 0 ≤ (f.num:ℚ) := by rw [hn]; positivity
    exact_mod_cast h'
  refine ⟨f.num.toNat * k, ?_⟩
  change f * (D:ℚ) = _
  rw [hk,Nat.cast_mul,Nat.cast_mul,← mul_assoc,← hn]
  have h_cast : (f.num:ℚ) = (f.num.toNat:ℚ) := by
    exact_mod_cast (Int.toNat_of_nonneg hnp).symm
  rw [h_cast]

/-- The coefficient D clears both adjacent defects. The common part
g of B and the next root cancels from both divisibility conditions. -/
theorem divisibilities {S : ℚ} {g u v D a z : ℕ} (hg : 0 < g)
    (hu : 0 < u) (hv : 2 ≤ v)
    (h : (S+1/((g:ℚ)*u)^2)*(g*u)*D = a)
    (h' : (S+1/((g:ℚ)*v)^2+1/((g:ℚ)*u*v)^2)*(g*u*v)*D = z) :
    v ∣ D*(u^2+1) ∧ ∃ w, u*w + D = D*v^2 := by
  have hv' : 0 < v := by omega
  have h1 : (S:ℚ)*(g*u)^2*D+D = a*g*u := by
    field_simp at h
    linarith
  have h2 : (S:ℚ)*(g*u*v)^2*D + D*u^2+D = z*g*u*v := by
    field_simp at h'
    linarith
  have hr : (D:ℚ)*(u^2+1) + a*g*u*v^2 = D*v^2 + z*g*u*v := by
    linear_combination h2 - (v:ℚ)^2*h1
  have H : D*(u^2+1) + a*g*u*v^2 = D*v^2 + z*g*u*v := by exact_mod_cast hr
  constructor
  · have hv2 : v ∣ v^2 := dvd_pow_self v (by decide)
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right hv2 (a*g*u))).mp (by
      rw [H]; exact dvd_add (dvd_mul_of_dvd_right hv2 _) (dvd_mul_left _ _))
  · have hu' : u ∣ D*(v^2-1) := by
      have aux : D*(v^2-1) + z*g*u*v = D*u^2 + a*g*u*v^2 := by
        have ht := Nat.sub_add_cancel (show 1 ≤ v^2 by nlinarith)
        nlinarith [congrArg (fun x => D*x) ht]
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_left u (z*g)) v)).mp (by
        rw [aux]; exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)
          (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
    obtain ⟨w,hw⟩ := hu'
    refine ⟨w, ?_⟩
    rw [← hw, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ v^2 by nlinarith)]

/-- A second divisibility after reversing one edge. -/
theorem cost {u v w D : ℕ} (hv : 2 ≤ v) (hD : 0 < D)
    (hd : v ∣ D*(u^2+1)) (hw : u*w+D = D*v^2) :
    u^2 ≤ 2*D^5*v^3 := by
  have hw' : 0 < w := by
    by_contra! h
    have : w = 0 := by omega
    rw [this, mul_zero, zero_add] at hw
    nlinarith [Nat.mul_lt_mul_of_pos_left (show 1 < v^2 by nlinarith) hD]
  have haux : v ∣ D*(w^2+D^2) := by
    have H : D*(w^2+D^2)+D*v^2*D*(u*w) = D*(u^2+1)*w^2+D*v^2*D*D := by
      have h1 : D*v^2 = u*w+D := hw.symm
      rw [h1]; ring
    have hv2 : v ∣ D*v^2*D :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) _
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hv2 (u*w))).mp (by
      rw [H];exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hv2 _))
  have hbound : v ≤ 2*D^3*w^2 := by
    have h1 : 1 ≤ D^2 := by nlinarith
    have h2 : 1 ≤ w^2 := by nlinarith
    apply (Nat.le_of_dvd (by positivity) haux).trans
    calc
      D*(w^2+D^2) ≤ D*(D^2*w^2+D^2*w^2) := by
        gcongr <;> nlinarith
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (show 0 < v*w^2 by positivity)
  calc
    u^2*(v*w^2) = (u*w)^2*v := by ring
    _ ≤ (D*v^2)^2*(2*D^3*w^2) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hbound
    _ = _ := by ring

end OMA.Recycling

namespace OMA.Recycling

/-- Rational spacing on the two sides of a proposed completion. -/
theorem spacing {S x : ℚ} {b c a D : ℕ} (hb : 0 < b) (hc : 2 ≤ c) (hD : 0 < D)
    (h : (S + 1/(b:ℚ)^2)*b*D = a)
    (hl : 1/(c:ℚ)^2 < x-S) (hh : x-S < 1/((c:ℚ)-1)^2) :
    b < x.den*D ∨ (c-1)^2 < x.den*b*D := by
  have hq := x.den_pos
  have hc' : (1:ℚ) < c := by exact_mod_cast (show 1 < c by omega)
  have hn : (x.num:ℚ) = x * x.den := (div_eq_iff (by positivity)).mp x.num_div_den
  rcases lt_trichotomy (x.num * (b:ℤ) * D) ((a:ℤ)*x.den) with hlt|he|hgt
  · left
    have h1 : (x.num:ℚ)*b*D + 1 ≤ a*(x.den:ℚ) := by
      exact_mod_cast (show x.num * (b:ℤ)*D+1 ≤ (a:ℤ)*x.den by omega)
    rw [hn,← h] at h1
    have hs : S < x := by linarith [show 0 < 1/(c:ℚ)^2 by positivity]
    have h2 : (b:ℚ) < x.den * (D:ℚ) := by
      field_simp at h1
      linarith [mul_lt_mul_of_pos_right hs (show 0 < (x.den:ℚ)*b^2*D by positivity)]
    exact_mod_cast h2
  · have h1 : (x.num:ℚ)*b*D = a*(x.den:ℚ) := by exact_mod_cast he
    rw [hn,← h] at h1
    have h2 : x-S = 1/(b:ℚ)^2 := by
      apply mul_right_cancel₀ (show (x.den:ℚ)*b*D ≠ 0 by positivity)
      linarith
    rw [h2] at hl hh
    rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,one_mul] at hl hh
    rcases lt_or_ge b c with hbc|hbc
    · have : (b:ℚ)+1 ≤ c := by exact_mod_cast hbc
      nlinarith
    · have : (c:ℚ) ≤ b := by exact_mod_cast hbc
      nlinarith
  · right
    have h1 : (a:ℚ)*x.den + 1 ≤ x.num * (b:ℚ) * D := by
      exact_mod_cast (show (a:ℤ)*x.den + 1 ≤ x.num*(b:ℤ)*D by omega)
    rw [hn,← h] at h1
    have hm : 1 / ((x.den:ℚ)*b*D) < x - S := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [show 0 < 1/(b:ℚ)^2*b*D*x.den by positivity]
    have H := (div_lt_div_iff₀ (by positivity) (by positivity)).mp (hm.trans hh)
    simp only [one_mul] at H
    rw [show (c:ℚ)-1 = ↑(c-1:ℕ) by rw [Nat.cast_sub (by omega)]; norm_num] at H
    exact_mod_cast H

end OMA.Recycling

namespace OMA.Recycling

/-- Integer part of the joint defect estimate. -/
theorem envelope {g u v D q : ℕ} (hg : 0 < g) (hu : 0 < u) (hv : 2 ≤ v)
    (hD : 0 < D) (_hq : 0 < q)
    (hd : v ∣ D*(u^2+1)) (hw : ∃ w, u*w + D = D*v^2)
    (hh : g*u < q*D ∨ (g*v-1)^2 < q*(g*u)*D) :
    g*v ≤ 32*q^2*D^7 := by
  obtain ⟨w,hw⟩ := hw
  have hbase : 1 ≤ u^2 := by nlinarith
  have hg' : 1 ≤ g := hg
  rcases hh with h|h
  · calc
      g*v ≤ g*(D*(u^2+1)) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) hd)
      _ ≤ g*(D*(2*u^2)) := by gcongr; omega
      _ ≤ g*(D*(2*u^2))*g := Nat.le_mul_of_pos_right _ hg
      _ = 2*(g*u)^2*D := by ring
      _ ≤ 32*(q*D)^2*D := by gcongr; omega
      _ = 32*q^2*D^3 := by ring
      _ ≤ _ := by gcongr; omega
  · have H := cost hv hD hd hw
    have hc : 2 ≤ g*v := by nlinarith
    have H1 : (g*v)^2 ≤ 4*(q*(g*u)*D) := by
      have ht := Nat.pow_le_pow_left (show g*v ≤ 2*(g*v-1) by omega) 2
      rw [mul_pow 2 _ 2] at ht
      omega
    have H2 : (g*u)^2 ≤ 2*D^5*(g*v)^3 := by
      calc
        (g*u)^2 = g^2*u^2 := mul_pow _ _ _
        _ ≤ g^3*(2*D^5*v^3) := by gcongr; omega
        _ = _ := by ring
    apply le_of_mul_le_mul_right _ (show 0 < (g*v)^3 by positivity)
    calc
      g*v*(g*v)^3 = ((g*v)^2)^2 := by ring
      _ ≤ (4*(q*(g*u)*D))^2 := Nat.pow_le_pow_left H1 _
      _ = 16*q^2*D^2*(g*u)^2 := by ring
      _ ≤ 16*q^2*D^2*(2*D^5*(g*v)^3) := Nat.mul_le_mul_left _ H2
      _ = _ := by ring

/-- The coefficient only needs to be a common multiple of the defects.
The next root must introduce a new factor to the least common multiple. -/
theorem adjacent {S x : ℚ} {b c D : ℕ} (hb : 0 < b) (hc : 2 ≤ c) (hs : 0 ≤ S)
    (hf : ¬ c ∣ b) (hl : 1/(c:ℚ)^2 < x-S) (hh : x-S < 1/((c:ℚ)-1)^2)
    (hD : 0 < D) (h : defect S b ∣ D)
    (h' : defect (S+1/(c:ℚ)^2) (b.lcm c) ∣ D) :
    c ≤ 32*x.den^2*D^7 := by
  obtain ⟨a,ha⟩ := clear_defect hs h
  obtain ⟨z,hz⟩ := clear_defect (by positivity) h'
  have hsp := spacing hb hc hD ha hl hh
  let g := b.gcd c
  obtain ⟨u,v,hcop,hu,hv⟩ := Nat.exists_coprime b c
  rw [mul_comm] at hu hv
  change b = g*u at hu
  change c = g*v at hv
  have hg : 0 < g := Nat.gcd_pos_of_pos_left c hb
  have hu' : 0 < u := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hu; omega)
  have hv' : 2 ≤ v := by
    rcases v with _|_|v
    · rw [mul_zero] at hv; omega
    · exact (hf ⟨u, by simpa [hv] using hu⟩).elim
    · omega
  have hL : b.lcm c = g*u*v := by
    apply Nat.eq_of_mul_eq_mul_left hg
    change b.gcd c * _ = _
    rw [Nat.gcd_mul_lcm]
    calc
      b*c = (g*u)*(g*v) := by rw [← hu,← hv]
      _ = _ := by ring
  rw [hL,hv] at hz
  rw [hu] at ha
  rw [hu,hv] at hsp
  push_cast at ha hz
  have hdiv := divisibilities hg hu' hv' ha hz
  rw [hv]
  exact envelope hg hu' hv' hD x.den_pos hdiv.1 hdiv.2 hsp

end OMA.Recycling
#print axioms OMA.Recycling.adjacent

namespace OMA.Recycling
open Erdos282 Filter

/-- One inert prime which is new to the least common multiple. -/
theorem inert {S : ℚ} {b p D : ℕ} (hs : 0 ≤ S) (hb : 0 < b)
    (hp : p.Prime) (hp3 : p % 4 = 3) (hf : ¬ p ∣ b)
    (h : defect S b ∣ D)
    (h' : defect (S+1/(p:ℚ)^2) (b.lcm p) ∣ D) : p ∣ D := by
  obtain ⟨a,ha⟩ := clear_defect hs h
  obtain ⟨z,hz⟩ := clear_defect (by positivity) h'
  have hL : b.lcm p = b*p := by
    have hc := (hp.coprime_iff_not_dvd.mpr hf).symm
    simpa [hc.gcd_eq_one] using Nat.gcd_mul_lcm b p
  rw [hL] at hz
  push_cast at hz
  have hh := (divisibilities (g := 1) (u := b) (v := p) (D := D)
    (a := a) (z := z) (S := S) (by decide) hb hp.two_le
    (by simpa using ha) (by simpa using hz)).1
  apply (hp.dvd_mul.mp hh).resolve_right
  intro hbad
  let : Fact (Nat.Prime p) := ⟨hp⟩
  apply (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp _ hp3
  have hz' := (ZMod.natCast_eq_zero_iff _ _).mpr hbad
  push_cast at hz'
  exact ⟨b,by simpa only [pow_two] using (eq_neg_of_add_eq_zero_left hz').symm⟩

/-- Positive cuts of the exact distinct-square recursion. The labels are
the time, cumulative sum, lcm of the roots, last root, and remaining set. -/
inductive Cut (x : ℚ) : ℕ → ℚ → ℕ → ℕ → Set ℕ → Prop
  | start : Cut x 0 0 1 0 {n | IsSquare n}
  | step {i S b k A c} (prev : Cut x i S b k A)
      (gt : k < c) (least : sInf {n | n ∈ A ∧ 1/(x-S) ≤ (n:ℚ)} = c^2)
      (pos : 1/(c:ℚ)^2 < x-S) :
      Cut x (i+1) (S+1/(c:ℚ)^2) (b.lcm c) c (A \ {c^2})

variable {x S : ℚ} {i b k : ℕ} {A : Set ℕ}

theorem Cut.info (t : Cut x i S b k A) :
    0 ≤ S ∧ 0 < b ∧ i ≤ k ∧ (0 < i → k ∣ b) ∧
    A ⊆ {n | IsSquare n} ∧ (∀ j : ℕ, k < j → j^2 ∈ A) ∧
    (0 < x-S → ∀ n ∈ A, 1/(x-S) ≤ (n:ℚ) → k^2 < n) := by
  induction t with
  | start =>
    refine ⟨le_rfl,by decide,le_rfl,by simp,Set.Subset.rfl,
      fun j _ => ⟨j,pow_two j⟩,?_⟩
    intro hx n _ hn
    have hp : 0 < (n:ℚ) := lt_of_lt_of_le (by positivity) hn
    simpa using (show 0 < n by exact_mod_cast hp)
  | @step i S b k A c prev gt least pos ih =>
    obtain ⟨hs,hb,hik,_,ha,hm,_⟩ := ih
    have hc : 0 < c := by omega
    refine ⟨by positivity,Nat.lcm_pos hb hc,by omega,fun _ => Nat.dvd_lcm_right _ _,
      fun n h => ha h.1,?_,?_⟩
    · intro j hj
      refine ⟨hm _ (by omega),?_⟩
      exact (Nat.pow_lt_pow_left hj (by decide : 2 ≠ 0)).ne'
    · intro hx n hn hl
      have hle : c^2 ≤ n := by
        rw [← least]
        apply Nat.sInf_le
        refine ⟨hn.1,le_trans ?_ hl⟩
        apply one_div_le_one_div_of_le hx
        linarith [show 0 < 1/(c:ℚ)^2 by positivity]
      exact lt_of_le_of_ne hle (Ne.symm hn.2)

/-- Replay after any positive prefix, including the initial empty cut. -/
theorem Cut.replay (t : Cut x i S b k A) (m : ℕ) :
    greedyUnitFractionRem {n | IsSquare n} x (i+m) =
      greedyUnitFractionRem A (x-S) m := by
  induction t generalizing m with
  | start => simp
  | @step i S b k A c prev gt least pos ih =>
    have hc : 0 < c := by omega
    have hx : 0 < x-S := lt_trans (by positivity) pos
    rw [show i+1+m=i+(m+1) by omega,ih,greedyUnitFractionRem,if_neg hx.not_ge]
    simp only [least,Nat.cast_pow,sub_add_eq_sub_sub]

set_option maxHeartbeats 500000 in
/-- A nonzero remainder guarantees a genuine cut, with no use of
any open statement from the imported file. -/
theorem exists_cut (x : ℚ) (i : ℕ)
    (h : greedyUnitFractionRem {n | IsSquare n} x i ≠ 0) :
    ∃ S b k A, Cut x (i+1) S b k A := by
  have step (m t : ℕ) (he : i=m+t) (hc : ∃ S b k A, Cut x m S b k A) :
      ∃ S b k A, Cut x (m+1) S b k A := by
    obtain ⟨S,b,k,A,hc⟩ := hc
    obtain ⟨hs,hb,hi,hd,ha,hm,hmin⟩ := hc.info
    rw [he, hc.replay] at h
    have hx : 0 < x-S := by
      by_contra! hbad
      apply h
      rw [greedyUnitFractionRem,if_pos hbad]
    let T := {n : ℕ | n ∈ A ∧ 1/(x-S) ≤ (n:ℚ)}
    obtain ⟨j,hj⟩ := exists_nat_gt (1/(x-S))
    have hne : T.Nonempty := by
      refine ⟨(j+k+1)^2,hm _ (by omega),hj.le.trans ?_⟩
      exact_mod_cast (show j ≤ (j+k+1)^2 by nlinarith)
    obtain ⟨hA,ht⟩ := show sInf T ∈ T from Nat.sInf_mem hne
    obtain ⟨c,heq⟩ := ha hA
    rw [← pow_two] at heq
    have hgt : k < c := by
      have := hmin hx _ hA ht
      rw [heq] at this
      nlinarith
    have hp : 0 < c := by omega
    have hle : 1/(c:ℚ)^2 ≤ x-S := by
      rw [heq,Nat.cast_pow,div_le_iff₀ hx,mul_comm] at ht
      exact (div_le_iff₀ (by positivity)).mpr ht
    have hpos : 1/(c:ℚ)^2 < x-S := by
      apply hle.lt_of_ne
      intro hzero
      apply h
      rw [greedyUnitFractionRem,if_neg hx.not_ge]
      change sInf {n : ℕ | n ∈ A ∧ 1/(x-S) ≤ (n:ℚ)} = c^2 at heq
      simp only [heq,Nat.cast_pow]
      have hzero' : x-S-1/(c:ℚ)^2 = 0 := by linarith
      simp only [hzero']
      cases t with
      | zero => rfl
      | succ t => simp only; rw [greedyUnitFractionRem, if_pos le_rfl]
    exact ⟨_,_,_,_,hc.step hgt heq hpos⟩
  suffices ∀ m ≤ i+1, ∃ S b k A, Cut x m S b k A from this (i+1) le_rfl
  intro m hm
  induction m with
  | zero => exact ⟨_,_,_,_,Cut.start⟩
  | succ m ih => exact step m (i-m) (by omega) (ih (by omega))
end OMA.Recycling

namespace OMA.Recycling
open Erdos282 Filter

/-- A bound on the cost at all cuts through the given time. -/
def Budget (x : ℚ) (M n : ℕ) : Prop :=
  ∀ {j T B r U}, j ≤ n → Cut x j T B r U → defect T B ≤ M

/-- Two inequalities, one for each parity of the step count. -/
def Growth (p i k : ℕ) : Prop :=
  (∀ t : ℕ, p + 2*t ≤ i → 4*2^(2^t) ≤ k) ∧
  (∀ t : ℕ, p + 2*t+1 ≤ i → (4*2^(2^t))^3 ≤ 4*k^2)

theorem grow {p i k c : ℕ} (hp : 16 ≤ p) (h : p < c) (hi : i ≤ k)
    (hh : p ≤ k → k^3 ≤ 4*c^2) (ih : Growth p i k) : Growth p (i+1) c := by
  constructor
  · rintro (_|t) ht
    · norm_num; omega
    have h1 := ih.2 t (by omega)
    have h2 := hh (by omega)
    let a : ℕ := 2^(2^t)
    change (4*a)^3 ≤ 4*k^2 at h1
    have h3 : (4*a)^9 ≤ 4^3*(4*c^2)^2 := by
      calc
        _ = ((4*a)^3)^3 := by ring
        _ ≤ (4*k^2)^3 := Nat.pow_le_pow_left h1 _
        _ = 4^3*(k^3)^2 := by ring
        _ ≤ _ := by gcongr
    have ha : 1 ≤ a := by exact Nat.succ_le_of_lt (by unfold a; positivity)
    rw [pow_succ, pow_mul]
    change 4*a^2 ≤ c
    by_contra! hbad
    have h4 := Nat.pow_lt_pow_left hbad (by decide : 4 ≠ 0)
    nlinarith only [h3,h4,Nat.mul_le_mul_right (a^8) ha]
  · intro t ht
    exact (Nat.pow_le_pow_left (ih.1 t (by omega)) 3).trans (hh (by omega))

def cap (x : ℚ) (M : ℕ) := 32*x.den^2*(M^2)^7

structure Barrier (x : ℚ) (M p i : ℕ) (S : ℚ) (b k : ℕ) : Prop where
  early : k < p → b ∣ Nat.factorial (p-1)
  skip : k ≠ p
  gap : p < k → x-S < 4/(k:ℚ)^3
  localBound : p < k → b ≤ Nat.factorial (p-1)*k^6
  globalBound : b ≤ Nat.factorial (p-1)*(max p (cap x M))^6
  growth : Growth p i k

theorem cube_gap {c : ℕ} (hc : 16 ≤ c) :
    1/((c:ℚ)-1)^2 - 1/(c:ℚ)^2 < 4/(c:ℚ)^3 := by
  have h1 : (16:ℚ) ≤ c := by exact_mod_cast hc
  have h2 : 0 < (c:ℚ)-1 := by linarith
  have h3 : 0 < (c:ℚ) := by linarith
  field_simp
  nlinarith

set_option maxHeartbeats 600000 in
/-- The first omitted inert prime makes all later choices ordinary.
After that, two steps at least square the normalized root. -/
theorem Cut.wall {x S : ℚ} {i b k p M N : ℕ} {A : Set ℕ} (t : Cut x i S b k A)
    (price : Budget x M N) (hiN : i ≤ N) (hp : p.Prime)
    (hp3 : p % 4 = 3) (hp16 : 16 ≤ p) (hm : M < p) :
    Barrier x M p i S b k := by
  have hF := Nat.factorial_pos (p-1)
  have hR : 0 < max p (cap x M) := by omega
  induction t with
  | start =>
    refine ⟨fun _ => one_dvd _,by omega,by omega,by omega,?_,?_⟩
    · exact Nat.succ_le_of_lt (by positivity)
    · constructor <;> intros <;> omega
  | @step i S b k A c prev gt least pos ih =>
    specialize ih (by omega)
    obtain ⟨hs,hb,hi,hd,ha,hm',hmin⟩ := prev.info
    have hc : 0 < c := by omega
    have cur := prev.step gt least pos
    let D := defect S b * defect (S+1/(c:ℚ)^2) (b.lcm c)
    have hD : 0 < D := Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)
    have hD' : D ≤ M^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (price (by omega) prev) (price hiN cur)
    have h1 : defect S b ∣ D := dvd_mul_right _ _
    have h2 : defect (S+1/(c:ℚ)^2) (b.lcm c) ∣ D := dvd_mul_left _ _
    by_cases hcp : c < p
    · have he := Nat.lcm_dvd (ih.early (by omega)) (Nat.dvd_factorial hc (by omega))
      refine ⟨fun _ => he,by omega,by omega,?_,?_,?_⟩
      · intro hbad; omega
      · exact (Nat.le_of_dvd hF he).trans (Nat.le_mul_of_pos_right _ (by positivity))
      · constructor <;> intros <;> omega
    have hpc : p < c := by
      by_contra! h
      have he : c = p := by omega
      subst c
      have hf : ¬ p ∣ b := fun h => by
        have := hp.dvd_factorial.mp (h.trans (ih.early gt))
        omega
      have hdiv := inert hs hb hp hp3 hf h1 h2
      rcases hp.dvd_mul.mp hdiv with h|h
      · have := (Nat.le_of_dvd (Rat.den_pos _) h).trans (price (by omega) prev)
        omega
      · have := (Nat.le_of_dvd (Rat.den_pos _) h).trans (price hiN cur)
        omega
    have hnext : p ≤ k → k^3 ≤ 4*c^2 := by
      intro hx
      have hkp := ih.skip
      have hk : 0 < k := by omega
      have he := pos.trans (ih.gap (by omega))
      rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at he
      exact_mod_cast he.le
    have hh : x-S < 1/((c:ℚ)-1)^2 := by
      by_cases hprev : k < c-1
      · have hroot : 0 < c-1 := by omega
        have hR' : ((c-1:ℕ):ℚ) = (c:ℚ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [← hR']
        by_contra! hbad
        have hx := lt_trans (show 0 < 1/(c:ℚ)^2 by positivity) pos
        have htest : 1/(x-S) ≤ (↑((c-1)^2 : ℕ):ℚ) := by
          rw [Nat.cast_pow,div_le_iff₀ hx,mul_comm]
          exact (div_le_iff₀ (by positivity)).mp hbad
        have hle : c^2 ≤ (c-1)^2 := by
          rw [← least]
          exact Nat.sInf_le ⟨hm' _ hprev,htest⟩
        exact (Nat.pow_lt_pow_left (by omega) (by decide : 2 ≠ 0)).not_ge hle
      · have he : c=k+1 := by omega
        have hk : p < k := by have := ih.skip; omega
        have hk' : (4:ℚ) < k := by exact_mod_cast (show 4 < k by omega)
        have hk0 : 0 < (k:ℚ) := by linarith
        simp only [he,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
        apply (ih.gap hk).trans
        field_simp
        linarith
    have localB : b.lcm c ≤ Nat.factorial (p-1)*c^6 := by
      apply (Nat.le_of_dvd (Nat.mul_pos hb hc) (Nat.lcm_dvd_mul b c)).trans
      by_cases hk : k < p
      · have he := Nat.le_of_dvd hF (ih.early hk)
        exact Nat.mul_le_mul he (by simpa using (Nat.pow_le_pow_right hc (show 1 ≤ 6 by decide)))
      have hpk : p < k := by have := ih.skip; omega
      have hsq : k^6*c ≤ c^6 := by
        calc
          _ = (k^3)^2*c := by ring
          _ ≤ (4*c^2)^2*c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hnext hpk.le) 2)
          _ = 16*c^5 := by ring
          _ ≤ c*c^5 := Nat.mul_le_mul_right _ (by omega)
          _ = _ := by ring
      apply (Nat.mul_le_mul_right c (ih.localBound hpk)).trans
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hsq
    refine ⟨by omega,by omega,?_,fun _ => localB,?_,grow hp16 hpc hi hnext ih.growth⟩
    · intro _
      linarith [cube_gap (show 16 ≤ c by omega)]
    · by_cases hf : c ∣ b
      · exact (Nat.le_of_dvd hb (Nat.lcm_dvd (dvd_refl b) hf)).trans ih.globalBound
      have hcc : c ≤ cap x M := by
        apply (adjacent hb (by omega) hs hf pos hh hD h1 h2).trans
        unfold cap
        gcongr
      exact localB.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_of_le_right hcc) _))

/-- A finite, explicit stopping bound. The defect bound is only needed
on positive cuts of length at most i+1. -/
theorem deadline {x : ℚ} {p M t i : ℕ}
    (price : Budget x M (i+1))
    (hp : p.Prime) (hp3 : p % 4 = 3) (hp16 : 16 ≤ p) (hm : M < p)
    (high : Nat.factorial (p-1)*(max p (cap x M))^6 < 4*2^(2^t))
    (hi : p + 2*t ≤ i+1) :
    greedyUnitFractionRem {n | IsSquare n} x i = 0 := by
  by_contra h
  obtain ⟨S,b,k,A,ht⟩ := exists_cut x i h
  obtain ⟨_,hb,_,hd,_⟩ := ht.info
  have wall := ht.wall price le_rfl hp hp3 hp16 hm
  have hkb := Nat.le_of_dvd hb (hd (by omega))
  exact high.not_ge ((wall.growth.1 t hi).trans (hkb.trans wall.globalBound))

theorem terminates_of_bounded {x : ℚ} {M : ℕ}
    (price : ∀ {j T B n U}, Cut x j T B n U → defect T B ≤ M) :
    greedyUnitFractionRem {n | IsSquare n} x =ᶠ[atTop] 0 := by
  obtain ⟨p,hp,hpr,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (16+M) (q := 4) (a := 3) (by decide) (by decide)
  have hp3 : p % 4 = 3 := hmod
  let t := Nat.factorial (p-1)*(max p (cap x M))^6
  have high : t < 4*2^(2^t) := by
    have h1 := Nat.lt_two_pow_self (n := t)
    have h2 := Nat.lt_two_pow_self (n := 2^t)
    omega
  filter_upwards [eventually_ge_atTop (p+2*t)] with i hi
  exact deadline (fun _ c => price c) hpr hp3 (by omega) (by omega) high (by omega)

end OMA.Recycling
#print axioms OMA.Recycling.deadline
#print axioms OMA.Recycling.terminates_of_bounded

namespace OMA.Recycling
open Erdos282

/-- The empty cut has root lcm one. Each extension multiplies
the old lcm by the next root, which is relatively prime to it. -/
def B : ℕ → ℕ
  | 0 => 1
  | i+1 => B i * ((B i)^2+1)

def newRoot (i : ℕ) : ℕ := (B i)^2+1

def partialSum : ℕ → ℚ
  | 0 => 0
  | i+1 => partialSum i + 1/(newRoot i:ℚ)^2

def input (i : ℕ) : ℚ := partialSum i + 1/(B i:ℚ)^2

theorem B_big (i : ℕ) : i+1 ≤ B i := by
  induction i with
  | zero => simp [B]
  | succ i ih =>
    rw [B]
    nlinarith [Nat.mul_le_mul_left (B i) (show 1 ≤ (B i)^2 by nlinarith)]

theorem disjoint (i : ℕ) : (B i).Coprime (newRoot i) := by
  unfold newRoot
  rw [pow_two,add_comm,Nat.coprime_add_mul_right_right]
  simp

theorem shift (i : ℕ) : input (i+1) = input i - 1/(newRoot i:ℚ) := by
  have hb : 0 < B i := by have := B_big i; omega
  simp only [input,partialSum,newRoot,B,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  field_simp
  ring

theorem input_mono : StrictAnti input := by
  apply strictAnti_nat_of_succ_lt
  intro i
  have hp : 0 < newRoot i := Nat.succ_pos _
  rw [shift]
  exact sub_lt_self _ (by positivity)

theorem sum_mono : StrictMono partialSum := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hp : 0 < newRoot i := Nat.succ_pos _
  rw [partialSum]
  exact lt_add_of_pos_right _ (by positivity)

theorem normalized (i : ℕ) : ∃ a : ℕ,
    0 < a ∧ a.Coprime (B i) ∧ input i * B i = a := by
  induction i with
  | zero => exact ⟨1,by decide,by simp,by norm_num [input,partialSum,B]⟩
  | succ i ih =>
    obtain ⟨a,ha,hcop,he⟩ := ih
    let b := B i
    let c := newRoot i
    have hb : 0 < b := by unfold b; have := B_big i; omega
    have hc : b < c := by change b < b^2+1; nlinarith
    have hca : b < a*c := hc.trans_le (Nat.le_mul_of_pos_left _ ha)
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hca.le
    have huc : u.Coprime (b*c) := by
      rw [Nat.coprime_mul_iff_right]
      have hbc : b.Coprime c := disjoint i
      constructor
      · have hh : b.Coprime (a*c) := hcop.symm.mul_right hbc
        rw [hu,Nat.coprime_self_add_right] at hh
        exact hh.symm
      · apply Nat.coprime_of_dvd
        intro p hp hpu hpc
        have hpb := (Nat.dvd_add_left hpu).mp (hu ▸ dvd_mul_of_dvd_right hpc a :
          p ∣ b+u)
        exact hp.not_dvd_one (hbc.gcd_eq_one ▸ Nat.dvd_gcd hpb hpc)
    refine ⟨u,by omega,huc,?_⟩
    rw [shift]
    change (input i - 1/(c:ℚ)) * ((b*c:ℕ):ℚ) = u
    change input i * b = (a:ℚ) at he
    have hc' : 0 < c := by omega
    have hu' : (a:ℚ)*c = b+u := by exact_mod_cast hu
    push_cast
    field_simp
    linarith [congrArg (fun v : ℚ => v*c) he]

theorem unit_defect (i : ℕ) : defect (partialSum i) (B i) = 1 ∧ (input i).den = B i := by
  obtain ⟨a,_,hc,hx⟩ := normalized i
  have hb : 0 < B i := by have := B_big i; omega
  constructor
  · change (input i * B i).den = 1
    rw [hx]; simp
  · have he : input i = ((a:ℤ):ℚ) / ((B i:ℤ):ℚ) := by
      push_cast
      exact (eq_div_iff (by positivity)).mpr hx
    have hd := Rat.den_div_eq_of_coprime (a := a) (b := B i) (by positivity) (by simpa)
    rw [he]
    exact_mod_cast hd

theorem narrow {i : ℕ} :
    input (i+1) - partialSum i < 1/((newRoot i:ℚ)-1)^2 := by
  have hb : 0 < B i := by have := B_big i; omega
  rw [shift]
  unfold input newRoot
  push_cast
  rw [add_sub_cancel_right]
  field_simp
  nlinarith

theorem ordinary {A : Set ℕ} {r : ℚ} {c : ℕ}
    (ha : A ⊆ {n | IsSquare n}) (hmem : c^2 ∈ A) (hc : 1 < c)
    (hlo : 1/(c:ℚ)^2 < r) (hhi : r < 1/((c:ℚ)-1)^2) :
    sInf {n | n ∈ A ∧ 1/r ≤ (n:ℚ)} = c^2 := by
  have hc' : (1:ℚ) < c := by exact_mod_cast hc
  have hr := lt_trans (show 0 < 1/(c:ℚ)^2 by positivity) hlo
  apply IsLeast.csInf_eq
  refine ⟨⟨hmem, ?_⟩, ?_⟩
  · rw [Nat.cast_pow,div_le_iff₀ hr,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hlo.le
  · rintro n ⟨hn,ht⟩
    obtain ⟨j,rfl⟩ := ha hn
    rw [← pow_two] at ht ⊢
    by_contra! h
    have hj : j < c := by nlinarith
    have hj' : (j:ℚ)+1 ≤ c := by exact_mod_cast hj
    rw [Nat.cast_pow,div_le_iff₀ hr] at ht
    rw [lt_div_iff₀ (by positivity)] at hhi
    nlinarith [mul_le_mul_of_nonneg_right (show (j:ℚ)^2 ≤ ((c:ℚ)-1)^2 by
      gcongr; linarith) hr.le]

end OMA.Recycling

namespace OMA.Recycling
open Erdos282

theorem prefix_cut {i : ℕ} {x : ℚ} (hl : partialSum i < x) (hu : x ≤ input i) :
    ∃ k A, Cut x i (partialSum i) (B i) k A ∧ k ≤ B i ∧ (2 ≤ i → k < B i) := by
  induction i with
  | zero => exact ⟨_,_,Cut.start,by simp [B],by omega⟩
  | succ i ih =>
    obtain ⟨k,A,t,hk,_⟩ := ih ((sum_mono (Nat.lt_succ_self i)).trans hl)
      (hu.trans (input_mono (Nat.lt_succ_self i)).le)
    obtain ⟨_,_,_,_,ha,hm,_⟩ := t.info
    have hb : 0 < B i := by have := B_big i; omega
    have hc : B i < newRoot i := by unfold newRoot; nlinarith
    have hgt := hk.trans_lt hc
    have hlo : 1/(newRoot i:ℚ)^2 < x-partialSum i := by rw [partialSum] at hl; linarith
    have hhi := (sub_le_sub_right hu (partialSum i)).trans_lt narrow
    have hs := ordinary ha (hm _ hgt) (by omega) hlo hhi
    have hjoin : (B i).lcm (newRoot i) = B (i+1) := by
      change (B i).lcm (newRoot i) = B i * newRoot i
      simpa only [(disjoint i).gcd_eq_one,one_mul] using Nat.gcd_mul_lcm (B i) (newRoot i)
    have t' := t.step hgt hs hlo
    rw [hjoin] at t'
    refine ⟨_,_,t',Nat.le_mul_of_pos_left _ hb,?_⟩
    intro hi
    change newRoot i < B i * newRoot i
    have he := B_big i
    nlinarith

theorem Cut.unique {x S : ℚ} {i b k : ℕ} {A : Set ℕ} (t : Cut x i S b k A)
    {T : ℚ} {B r : ℕ} {U : Set ℕ} (s : Cut x i T B r U) :
    S=T ∧ b=B ∧ k=r ∧ A=U := by
  induction t generalizing T B r U with
  | start => cases s; simp
  | @step i S b k A c prev gt least pos ih =>
    cases s with
    | @step _ S' b' k' A' c' prev' gt' least' pos' =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih prev'
      have he : c^2 = r^2 := least.symm.trans least'
      have h : c = r := by nlinarith
      subst r
      simp

theorem Cut.previous {x S : ℚ} {i b k : ℕ} {A : Set ℕ} (t : Cut x (i+1) S b k A) :
    0 < greedyUnitFractionRem {n | IsSquare n} x i := by
  cases t with
  | @step i T B r U c prev gt least pos =>
    have hc : 0 < k := by omega
    have hx := lt_trans (show 0 < 1/(k:ℚ)^2 by positivity) pos
    have hprev := prev.replay 0
    rw [Nat.add_zero] at hprev
    rw [hprev,greedyUnitFractionRem,if_neg hx.not_ge]
    simp only [least,Nat.cast_pow]
    exact sub_pos.mpr pos

/-- All earlier cuts of the same input are recoverable. -/
theorem earlier {i j : ℕ} (hji : j ≤ i) :
    ∃ k A, Cut (input i) j (partialSum j) (B j) k A ∧ (2 ≤ j → k < B j) := by
  have hb : 0 < B i := by have := B_big i; omega
  have hl : partialSum j < input i := (sum_mono.monotone hji).trans_lt
    (lt_add_of_pos_right _ (by positivity))
  obtain ⟨k,A,t,_,h⟩ := prefix_cut hl (input_mono.antitone hji)
  exact ⟨k,A,t,h⟩

/-- There are arbitrarily long terminating expansions with every
positive-prefix defect equal to one. The denominator varies with i. -/
theorem long_low_defect (i : ℕ) (hi : 2 ≤ i) :
    ((input i : ℚ) : ℝ) ∈ Set.Ico 0 (Real.pi^2/6-1) ∧
    (input i).den = B i ∧ Budget (input i) 1 i ∧
    (∀ j < i, 0 < greedyUnitFractionRem {n | IsSquare n} (input i) j) ∧
    greedyUnitFractionRem {n | IsSquare n} (input i) i = 0 := by
  obtain ⟨k,A,t,hk⟩ := earlier (le_refl i)
  obtain ⟨hs,hb,_,_,ha,hm,_⟩ := t.info
  refine ⟨?_,(unit_defect i).2,?_,?_,?_⟩
  · have h0 : 0 < input i := by unfold input; positivity
    have h1 := input_mono.antitone hi
    have h2 : input 2 = 3/10 := by norm_num [input,partialSum,newRoot,B]
    rw [h2] at h1
    have hp : (input i:ℝ) ≤ 3/10 := by simpa using (Rat.cast_le (K := ℝ)).mpr h1
    exact ⟨by exact_mod_cast h0.le,by nlinarith [Real.pi_gt_three]⟩
  · intro j T b r U hj cur
    obtain ⟨_,_,s,_⟩ := earlier hj
    obtain ⟨rfl,rfl,_,_⟩ := cur.unique s
    exact (unit_defect j).1.le
  · intro j hj
    obtain ⟨_,_,s,_⟩ := earlier (show j+1 ≤ i from hj)
    exact s.previous
  · have hr : input i - partialSum i = 1/(B i:ℚ)^2 := by unfold input; ring
    have he := t.replay 0
    rw [Nat.add_zero] at he
    rw [he,hr]
    have hp : 0 < 1/(B i:ℚ)^2 := by positivity
    have he : sInf {n | n ∈ A ∧ 1/(1/(B i:ℚ)^2) ≤ (n:ℚ)} = (B i)^2 := by
      apply IsLeast.csInf_eq
      refine ⟨⟨hm _ (hk hi),by simp⟩,?_⟩
      intro n hn
      have hl := hn.2
      simp only [one_div, inv_inv] at hl
      exact_mod_cast hl
    rw [greedyUnitFractionRem,if_neg hp.not_ge]
    simp only [he,Nat.cast_pow,sub_self]

end OMA.Recycling
#print axioms OMA.Recycling.long_low_defect

namespace OMA.Recycling
open Erdos282 Filter Real

def Bounded (x : ℚ) : Prop :=
  ∃ M : ℕ, ∀ {i S b k A}, Cut x i S b k A → defect S b ≤ M

theorem finiteBudget (x : ℚ) (i : ℕ) : ∃ M, Budget x M i := by
  induction i with
  | zero =>
    refine ⟨1, ?_⟩
    intro j S b k A hj cur
    have : j = 0 := by omega
    subst j
    cases cur
    norm_num [defect]
  | succ i ih =>
    obtain ⟨M,hM⟩ := ih
    by_cases h : ∃ S b k A, Cut x (i+1) S b k A
    · obtain ⟨S,b,k,A,t⟩ := h
      refine ⟨max M (defect S b), ?_⟩
      intro j T B r U hj cur
      rcases eq_or_lt_of_le hj with he|he
      · subst j
        obtain ⟨rfl,rfl,_,_⟩ := cur.unique t
        exact le_max_right _ _
      exact (hM (by omega) cur).trans (le_max_left _ _)
    · refine ⟨M, ?_⟩
      intro j T B r U hj cur
      rcases eq_or_lt_of_le hj with he|he
      · subst j
        exact (h ⟨_,_,_,_,cur⟩).elim
      exact hM (by omega) cur

theorem bounded_iff (x : ℚ) : Bounded x ↔
    greedyUnitFractionRem {n | IsSquare n} x =ᶠ[atTop] 0 := by
  constructor
  · rintro ⟨_,hb⟩
    exact terminates_of_bounded hb
  · intro h
    obtain ⟨i,hi⟩ := eventually_atTop.1 h
    obtain ⟨m,hm⟩ := finiteBudget x i
    refine ⟨m, ?_⟩
    intro j S b k A t
    apply hm _ t
    cases j with
    | zero => omega
    | succ j =>
      by_contra! hbad
      exact (Cut.previous t).ne' (hi j (by omega))

/-- Only the type of the upstream question is used. -/
theorem reduction : (type_of% @Erdos282.erdos_282.variants.sq) ↔
    ∀ x : ℚ, (x:ℝ) ∈ Set.Ico 0 (π^2/6-1) ∪ Set.Ico 1 (π^2/6) → Bounded x := by
  constructor
  · exact fun h x hx => (bounded_iff x).mpr (h x hx)
  · exact fun h x hx => (bounded_iff x).mp (h x hx)

end OMA.Recycling
#print axioms OMA.Recycling.reduction
