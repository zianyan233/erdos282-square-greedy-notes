import DebtOverlap

/-! # Transfer from the literal greedy remainder to the debt law

A finite zero of the upstream recursion supplies a genuine root sequence.
The sequence stops on the first zero. Every cut of that sequence satisfies
the debt law and every two-term closing pair satisfies the overlap test.
The availability invariant follows the proof of `Cut.info` in
`refs/lab-D/proofs/Recycling.lean`.
-/

namespace OMA.GreedyDebt
open OMA.InertDebt Erdos282 Finset

/-- A finite run from remainder x with earlier largest root k.
Only entries n 0 through n (m-1) matter. -/
def Run (A : Set ℕ) (x : ℚ) (k : ℕ) (n : ℕ → ℕ) : ℕ → Prop
  | 0 => x = 0
  | m+1 => 0 < x ∧ k < n 0 ∧
      sInf {d : ℕ | d ∈ A ∧ 1/x ≤ (d:ℚ)} = (n 0)^2 ∧
      Run (A \ {(n 0)^2}) (x - 1/(n 0:ℚ)^2) (n 0) (fun i => n (i+1)) m

/-- The available squares include all roots above k, and any admissible
choice must be larger than k². -/
def Ready (A : Set ℕ) (x : ℚ) (k : ℕ) : Prop :=
  A ⊆ {d | IsSquare d} ∧ (∀ j : ℕ, k < j → j^2 ∈ A) ∧
  (0 < x → ∀ d ∈ A, 1/x ≤ (d:ℚ) → k^2 < d)

variable {A : Set ℕ} {x : ℚ} {k m : ℕ} {n : ℕ → ℕ}

theorem initial (x : ℚ) : Ready {d | IsSquare d} x 0 := by
  refine ⟨Set.Subset.rfl, fun j _ => ⟨j, pow_two j⟩, ?_⟩
  intro hx d _ hd
  have h : (0:ℚ) < d := lt_of_lt_of_le (by positivity) hd
  simpa using (show 0 < d by exact_mod_cast h)

theorem Ready.step (h : Ready A x k) (hx : 0 < x) :
    ∃ c : ℕ, k < c ∧ sInf {d : ℕ | d ∈ A ∧ 1/x ≤ (d:ℚ)} = c^2 ∧
      0 ≤ x - 1/(c:ℚ)^2 ∧ Ready (A \ {c^2}) (x - 1/(c:ℚ)^2) c := by
  obtain ⟨ha, hall, hmin⟩ := h
  let T := {d : ℕ | d ∈ A ∧ 1/x ≤ (d:ℚ)}
  obtain ⟨j,hj⟩ := exists_nat_gt (1/x)
  have hT : T.Nonempty := by
    refine ⟨(j+k+1)^2,hall _ (by omega),hj.le.trans ?_⟩
    exact_mod_cast (show j ≤ (j+k+1)^2 by nlinarith [Nat.zero_le (j^2), Nat.zero_le (k^2), Nat.zero_le (j*k)])
  obtain ⟨hA,ht⟩ := show sInf T ∈ T from Nat.sInf_mem hT
  obtain ⟨c,heq⟩ := ha hA
  rw [← pow_two] at heq
  have hgt : k < c := by
    have := hmin hx _ hA ht
    rw [heq] at this
    nlinarith
  have hp : 0 < c := by omega
  have hle : 1/(c:ℚ)^2 ≤ x := by
    rw [heq,Nat.cast_pow,div_le_iff₀ hx,mul_comm] at ht
    exact (div_le_iff₀ (by positivity)).mpr ht
  refine ⟨c,hgt,heq,sub_nonneg.mpr hle,fun _ h => ha h.1,?_,?_⟩
  · intro i hi
    exact ⟨hall i (by omega), (Nat.pow_lt_pow_left hi (by decide : 2 ≠ 0)).ne'⟩
  · intro hy d hd hl
    have hle' : c^2 ≤ d := by
      rw [← heq]
      apply Nat.sInf_le
      refine ⟨hd.1,le_trans ?_ hl⟩
      apply one_div_le_one_div_of_le hy
      exact sub_le_self _ (by positivity)
    exact lt_of_le_of_ne hle' (Ne.symm hd.2)

/-- If upstream has reached zero by index t, recover at most t+1 choices. -/
theorem extract (t : ℕ) (hx : 0 ≤ x) (ha : Ready A x k)
    (hz : greedyUnitFractionRem A x t = 0) :
    ∃ m n, m ≤ t+1 ∧ Run A x k n m := by
  induction t generalizing x A k
  all_goals
    rcases hx.eq_or_lt with he | hp
    · exact ⟨0, fun _ => 1, Nat.zero_le _, he.symm⟩
    obtain ⟨c,hc,he,hr,hnext⟩ := ha.step hp
    rw [greedyUnitFractionRem, if_neg hp.not_ge] at hz
    simp only [he, Nat.cast_pow] at hz
  case zero =>
    exact ⟨1, fun _ => c, le_rfl, hp, hc, he, hz⟩
  case succ t ih =>
    obtain ⟨m,n,hm,hn⟩ := ih hr hnext hz
    let f : ℕ → ℕ := fun j => Nat.casesOn j c n
    exact ⟨m+1, f, by omega, hp, hc, he, hn⟩

theorem Run.spec (h : Run A x k n m) :
    (∀ j < m, k < n j) ∧ (∀ i j, i < j → j < m → n i < n j) ∧
      x = ∑ j ∈ range m, 1/(n j:ℚ)^2 := by
  induction m generalizing x A k n with
  | zero => simp [Run] at h; simp [h]
  | succ m ih =>
    obtain ⟨_,hk,_,ht⟩ := h
    obtain ⟨hpos,hmono,hsum⟩ := ih ht
    refine ⟨?_, ?_, ?_⟩
    · rintro (_|j) hj
      · exact hk
      · exact hk.trans (hpos j (by omega))
    · rintro (_|i) (_|j) hij hj <;> try omega
      · exact hpos j (by omega)
      · exact hmono i j (by omega) (by omega)
    · rw [sum_range_succ']
      exact sub_eq_iff_eq_add.mp hsum

variable {a q : ℕ}

/-- Directly use the same rational and time convention as the upstream
definition. The empty input is included. -/
theorem all_cuts (hq : q ≠ 0) (t : ℕ)
    (hz : greedyUnitFractionRem {d | IsSquare d} ((a:ℚ)/q) t = 0) :
    ∃ m n, m ≤ t+1 ∧ Run {d | IsSquare d} ((a:ℚ)/q) 0 n m ∧
      (∀ i j, i < j → j < m → n i < n j) ∧
      ∀ i ≤ m, D₂ q (range i) n ^ 2 * D₁ q (range i) n ∣ (Ico i m).prod n := by
  obtain ⟨m,n,hm,hr⟩ := extract t (by positivity) (initial _) hz
  obtain ⟨hpos,hmono,hsum⟩ := hr.spec
  refine ⟨m,n,hm,hr,hmono,?_⟩
  intro i hi
  have hu : range i ∪ Ico i m = range m := by
    ext j; simp; omega
  apply ledger (a := a) hq
  · rw [hu]
    exact fun j hj => (hpos j (mem_range.mp hj)).ne'
  · rw [hu]; exact hsum

/-- The joint test at the last two choices of an actual greedy run. -/
theorem Run.pair {H i : ℕ} (hq : q ≠ 0)
    (hr : Run {d | IsSquare d} ((a:ℚ)/q) 0 n (i+2))
    (hH : H ≠ 0) (hqH : q ∣ H^2) (hs : (range i).lcm n ∣ H) :
    ∃ Q b c : ℕ, 0 < Q ∧ n i = (n i).gcd H * Q ∧ n (i+1) = (n (i+1)).gcd H * Q ∧
      H = (n i).gcd H * b ∧ H = (n (i+1)).gcd H * c ∧ Q^2 ∣ b^2 + c^2 ∧
      (∀ p : ℕ, p.Prime → p ∣ Q → p%4=1) ∧
      D₂ q (range i) n * Q ∣ (n i).gcd (n (i+1)) ∧
      D₂ q (range i) n ∣ ((n i).gcd H).gcd ((n (i+1)).gcd H) ∧
      D₂ q (range i) n ^ 2 * D₁ q (range i) n ∣ (n i).gcd H * (n (i+1)).gcd H := by
  obtain ⟨hpos,_,hsum⟩ := hr.spec
  have hu : range i ∪ {i,i+1} = range (i+2) := by ext j; simp; omega
  apply OMA.DebtOverlap.joint (a := a) (by omega) _ hq hH hqH hs
  · rw [hu]
    exact fun j hj => (hpos j (mem_range.mp hj)).ne'
  · rw [hu]; exact hsum
  · rw [disjoint_left]
    simp; omega

end OMA.GreedyDebt
