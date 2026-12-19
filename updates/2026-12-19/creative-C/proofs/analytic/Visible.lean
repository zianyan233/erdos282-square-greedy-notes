import FormalConjectures.ErdosProblems.«282»

/-!
# A projection of complete greedy words

Keep only denominators sharing a prime with the input denominator b.
At a fixed b this projection determines the numerator in [0,b).
The length of the expansion and the sizes of the omitted denominators
are unrestricted.
-/

open Erdos282

namespace OMA.Visible

def value : List ℕ → ℚ
  | [] => 0
  | n :: tail => 1 / (n : ℚ) + value tail

def keep (b : ℕ) : List ℕ → List ℕ
  | [] => []
  | n :: tail => if b.Coprime n then keep b tail else n :: keep b tail

theorem omitted (b : ℕ) (l : List ℕ) :
    ∃ w a : ℕ, 0 < w ∧ b.Coprime w ∧ value l - value (keep b l) = (a:ℚ)/w := by
  induction l with
  | nil => exact ⟨1,0,by decide, Nat.coprime_one_right _,by simp [value,keep]⟩
  | cons n l ih =>
    obtain ⟨w,a,hw,hb,he⟩ := ih
    by_cases hc : b.Coprime n
    · by_cases hn : n = 0
      · exact ⟨w,a,hw,hb,by rw [keep, if_pos hc, value, hn]; simpa using he⟩
      refine ⟨n*w,w+n*a,by positivity,hc.mul_right hb,?_⟩
      simp only [value,keep,if_pos hc,add_sub_assoc,he,Nat.cast_mul,Nat.cast_add]
      field_simp
    · exact ⟨w,a,hw,hb,by simpa [value,keep,hc] using he⟩

theorem ordered_dvd {b a c : ℕ} {l r : List ℕ} (hb : 0 < b) (hac : c ≤ a)
    (ha : (a:ℚ)/b = value l) (hc : (c:ℚ)/b = value r)
    (hp : value (keep b l) = value (keep b r)) : b ∣ a - c := by
  obtain ⟨w,m,hw,hw',hm⟩ := omitted b l
  obtain ⟨z,n,hz,hz',hn⟩ := omitted b r
  have he : ((a:ℚ)-c)/b = (m:ℚ)/w - (n:ℚ)/z := by
    rw [sub_div,ha,hc,← hm,← hn,hp]
    ring
  have hx : (a-c)*(w*z)+b*(n*w)=b*(m*z) := by
    have hf : ((a:ℚ)-c)*(w*z)+b*(n*(w:ℚ))=b*(m*(z:ℚ)) := by
      field_simp at he
      linarith only [he]
    exact_mod_cast (show ((a-c:ℕ):ℚ)*(w*z)+b*(n*(w:ℚ))=b*(m*(z:ℚ)) by
      rw [Nat.cast_sub hac]; exact hf)
  apply (hw'.mul_right hz').dvd_of_dvd_mul_right
  apply (Nat.dvd_add_iff_left (dvd_mul_right b (n*w))).mpr
  rw [hx]
  exact dvd_mul_right b _

theorem injective {b a c : ℕ} {l r : List ℕ} (h1 : a < b) (h2 : c < b)
    (ha : (a:ℚ)/b = value l) (hc : (c:ℚ)/b = value r)
    (hp : value (keep b l) = value (keep b r)) : a = c := by
  have hb : 0 < b := by omega
  rcases lt_trichotomy a c with h|h|h
  · have := Nat.le_of_dvd (by omega : 0 < c-a) (ordered_dvd hb h.le hc ha hp.symm)
    omega
  · exact h
  · have := Nat.le_of_dvd (by omega : 0 < a-c) (ordered_dvd hb h.le ha hc hp)
    omega

noncomputable def trace (A : Set ℕ) (x : ℚ) (t : ℕ) : List ℕ :=
  if x ≤ 0 then [] else
    let n := sInf {n | n ∈ A ∧ 1 / x ≤ (n:ℚ)}
    match t with
    | 0 => [n]
    | t+1 => n :: trace (A \ {n}) (x - 1 / (n:ℚ)) t

theorem stop_value (t : ℕ) {A : Set ℕ} {x : ℚ} (hx : 0 ≤ x)
    (hz : greedyUnitFractionRem A x t = 0) : x = value (trace A x t) := by
  induction t generalizing A x with
  | zero =>
    by_cases he : x ≤ 0
    · rw [trace,if_pos he,value]; exact le_antisymm he hx
    simp only [greedyUnitFractionRem, if_neg he] at hz
    simpa only [trace,if_neg he,value,add_zero] using sub_eq_zero.mp hz
  | succ t ih =>
    by_cases he : x ≤ 0
    · rw [trace, if_pos he, value]; exact le_antisymm he hx
    let S := {n : ℕ | n ∈ A ∧ 1/x ≤ (n:ℚ)}
    let n := sInf S
    have hs : 0 ≤ x - 1/(n:ℚ) := by
      apply sub_nonneg.mpr
      by_cases hn : n = 0
      · simpa [hn] using hx
      have hmem : n ∈ S := by
        apply Nat.sInf_mem
        by_contra hempty
        exact hn (by simp only [n,Set.not_nonempty_iff_eq_empty.mp hempty,Nat.sInf_empty])
      have hlt : 0 < (n:ℚ) := by positivity
      have hpos : 0 < x := lt_of_not_ge he
      exact (div_le_iff₀ hlt).mpr (by rw [mul_comm]; exact (div_le_iff₀ hpos).mp hmem.2)
    rw [greedyUnitFractionRem, if_neg he] at hz
    have hh := ih (A := A \ {n}) hs hz
    rw [trace,if_neg he]
    change x = 1/(n:ℚ) + value (trace (A \ {n}) (x - 1 / (n:ℚ)) t)
    rw [← hh]
    ring

theorem projected_count (b : ℕ) (s : Finset ℕ) (t : ℕ → ℕ)
    (h1 : ∀ a ∈ s, a < b)
    (h2 : ∀ a ∈ s, greedyUnitFractionRem {d | IsSquare d} ((a:ℚ)/b) (t a) = 0) :
    let P := fun a : ℕ => value (keep b (trace {d | IsSquare d} ((a:ℚ)/b) (t a)))
    (s.image P).card = s.card := by
  dsimp only
  apply Finset.card_image_of_injOn
  intro a ha c hc he
  exact injective (h1 a ha) (h1 c hc) (stop_value _ (by positivity) (h2 a ha))
    (stop_value _ (by positivity) (h2 c hc)) he

end OMA.Visible
