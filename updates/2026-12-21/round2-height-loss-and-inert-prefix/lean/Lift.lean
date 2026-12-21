import Sources

/-! Precision alone at an inert prime cannot improve the collision count.
Two unit classes may even be fixed as integers for all targets and precisions. -/
namespace SqLocal

theorem lift {p a b z : ℤ} (odd : Odd p) (initial : p ∣ a^2+b^2+1-z) (k : ℕ) :
    ∃ c : ℤ, p ∣ c-1 ∧ p^(k+1) ∣ a^2+b^2+c^2-z := by
  induction k with
  | zero => exact ⟨1,by simp,by simpa using initial⟩
  | succ k ih =>
    obtain ⟨c,⟨v,hv⟩,w,hw⟩ := ih
    obtain ⟨m,hm⟩ := odd
    let t := m*w
    have e : w+2*c*t = p*((1+2*m*v)*w) := by
      unfold t
      linear_combination 2*m*w*hv - w*hm
    refine ⟨c+p^(k+1)*t,⟨v+p^k*t,?_⟩,?_⟩
    · rw [pow_succ]
      linear_combination hv
    · refine ⟨(1+2*m*v)*w+p^k*t^2,?_⟩
      rw [pow_succ _ (k+1)]
      have aux : p^(k+1)*t^2 = p*(p^k*t^2) := by rw [pow_succ]; ring
      linear_combination hw + p^(k+1)*e + p^(k+1)*aux

theorem threeUnits {p : ℕ} (hp : p.Prime) (inert : p%4 = 3) :
    ∃ a b : ℤ, ¬ (p:ℤ) ∣ a ∧ ¬ (p:ℤ) ∣ b ∧
      ∀ z : ℤ, (p:ℤ) ∣ z → ∀ k : ℕ, ∃ c : ℤ, (p:ℤ) ∣ c-1 ∧
        (p:ℤ)^(k+1) ∣ a^2+b^2+c^2-z := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,h⟩ := ZMod.sq_add_sq p (-1)
  have no (x : ZMod p) (e : x^2 = -1) : False := by
    have sqr : IsSquare (-1 : ZMod p) := ⟨x,by rw [← sq,e]⟩
    rw [ZMod.exists_sq_eq_neg_one_iff] at sqr
    omega
  have odd : Odd (p:ℤ) := by
    exact_mod_cast hp.odd_of_ne_two (by omega)
  refine ⟨a.val,b.val,?_,?_,fun z hz k => lift odd (dvd_sub ?_ hz) k⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_natCast,ZMod.natCast_zmod_val]
    intro u
    exact no b (by simpa [u] using h)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_natCast,ZMod.natCast_zmod_val]
    intro u
    exact no a (by simpa [u] using h)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp [h]

end SqLocal
