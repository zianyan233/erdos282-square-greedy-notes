import HeightLoss

/-! Arbitrary switching among finitely many rational four-root windows.
There is no transition, overlap, or consistency requirement on the parameters. -/
namespace SqMenu
open Polynomial SqHeight SqGap SqOrbit SqProjective SqFour SqBlocks SqLoss Filter
noncomputable section

variable {n : ℕ → ℕ} {r x : ℕ → ℚ} {j : ℕ → ℕ} {A B : Poly} {D L : ℕ}

def Drop (n : ℕ → ℕ) (r : ℕ → ℚ) (k : ℚ) (i : ℕ) : Prop :=
  gap (n i) (r i) = k ∧ gap (n (i+1)) (r (i+1)) < gap (n i) (r i)

theorem drop (g : Run n r) (ji : StrictMono j)
    (o : ∀ k < 4, Form x (fun i => (n (j i+k):ℚ))) (t : Form x (fun i => r (j i)))
    {c : ℚ} (cp : 0 < c) (sat : ∀ i, ht (r (j i))^8 ≤ c*ht (r (j i+3))) :
    ∃ k : ℚ, ∀ i, Drop n r k (j i) := by
  obtain ⟨d,dp,h⟩ := strongSteps g cp sat
  obtain ⟨k,kp,hk⟩ := constantGap g ji (o 0 (by decide)) t dp
    (fun i => h i 0 (by decide)) (fun i => h i 1 (by decide))
  have j1 : StrictMono (fun i => j i+1) := fun _ _ l => Nat.add_lt_add_right (ji l) _
  obtain ⟨v,vp,hv⟩ := constantGap g j1 (o 1 (by decide)) (advance g t o 1 (by decide)) dp
    (fun i => h i 1 (by decide)) (fun i => h i 2 (by decide))
  obtain ⟨P,Q,p⟩ := o 0 (by decide)
  obtain ⟨J,M,u⟩ := o 1 (by decide)
  have inf : Set.Infinite {i | gap (n (j i)) (r (j i)) = k ∧
      gap (n (j i+1)) (r (j i+1)) = v} :=
    Set.infinite_univ.mono (fun i _ => ⟨hk i,hv i⟩)
  have inc : Function.Injective (fun i => (n (j i+0):ℚ)) := fun _ _ e =>
    (g.inc.comp ji).injective (Nat.cast_injective e)
  have l := SqQuartic.dropGap (r := fun i => r (j i)) (s := fun i => r (j i+1))
    (n := fun i => n (j i)) (m := fun i => n (j i+1))
    (injective p inc) p (SqMulti.nonconstant p inc) u.2
    (fun z => regular u 0 (by simp [z])) (fun i => g.rp _) (fun i => g.rp _)
    (fun i => g.np _) (fun i => g.step _) kp inf
  refine ⟨k,fun i => ⟨hk i,?_⟩⟩
  rw [hk,hv]; linarith

/-- Either the three-step height exponent drops, or this sample has one
fixed starting gap which strictly decreases at the next digit. -/
theorem alternatives (g : Run n r) (ji : StrictMono j)
    (first : Represents A B x (fun i => (n (j i):ℚ)))
    (o : ∀ k < 4, Form x (fun i => (n (j i+k):ℚ))) (hd : 5*deg A B ≤ D) :
    ∃ k : ℚ, ∀ᶠ i in atTop, Loss r D (j i) ∨ Drop n r k (j i) := by
  obtain ⟨R,S,⟨cop,ev⟩,low⟩ := recoverFour g ji first o
  obtain ⟨b,hb⟩ := eventually_atTop.mp ev
  let f (i : ℕ) := i+b
  have sm : StrictMono f := fun _ _ l => Nat.add_lt_add_right l _
  have t : Represents R S (x ∘ f) (fun i => r (j (f i))) :=
    ⟨cop,fun i => hb _ (Nat.le_add_left b i)⟩
  have out (k : ℕ) (hk : k < 4) :
      Form (x ∘ f) (fun i => (n ((j ∘ f) i+k):ℚ)) := by
    obtain ⟨P,Q,p⟩ := o k hk
    exact ⟨P,Q,p.1,fun i => p.2 (f i)⟩
  obtain ⟨J,M,u⟩ := advance (j := j ∘ f) g ⟨R,S,t⟩ out 3 (by decide)
  have inj := injective first (fun _ _ e => (g.inc.comp ji).injective (Nat.cast_injective e))
  suffices ∃ k : ℚ, ∀ᶠ i in atTop, Loss r D (j (f i)) ∨ Drop n r k (j (f i)) by
    obtain ⟨k,he⟩ := this
    obtain ⟨l,h⟩ := eventually_atTop.mp he
    refine ⟨k,eventually_atTop.mpr ⟨l+b,fun i hi => ?_⟩⟩
    simpa only [f,Nat.sub_add_cancel (show b ≤ i by omega)] using h (i-b) (by omega)
  rcases compareEnd (inj.comp sm.injective) t u (low.trans_le hd) with loss | ⟨c,cp,sat⟩
  · exact ⟨0,loss.mono fun _ h => Or.inl h⟩
  obtain ⟨k,h⟩ := drop g (ji.comp sm) out ⟨R,S,t⟩ cp sat
  exact ⟨k,Eventually.of_forall fun i => Or.inr (h i)⟩

/-- L rational descriptions cover all sufficiently late starting positions.
The first degree in each description is at most D/5. -/
def Cover (n : ℕ → ℕ) (L D : ℕ) : Prop :=
  ∃ j : Fin L → ℕ → ℕ,
    (∀ t, StrictMono (j t) ∧ ∃ (x : ℕ → ℚ) (A B : Poly),
      Represents A B x (fun i => (n (j t i):ℚ)) ∧ 5*deg A B ≤ D ∧
      ∀ k < 4, Form x (fun i => (n (j t i+k):ℚ))) ∧
    ∀ᶠ i in atTop, ∃ t u, j t u = i

theorem finiteDrops (g : Run n r) (cover : Cover n L D) :
    ∃ k : Fin L → ℚ, ∀ᶠ i in atTop, Loss r D i ∨ ∃ t, Drop n r (k t) i := by
  obtain ⟨j,rows,h⟩ := cover
  have each (t : Fin L) : ∃ k : ℚ, ∀ᶠ i in atTop,
      Loss r D (j t i) ∨ Drop n r k (j t i) := by
    obtain ⟨ji,x,A,B,p,d,o⟩ := rows t
    exact alternatives g ji p o d
  choose k hk using each
  obtain ⟨b,hb⟩ := eventually_atTop.mp (eventually_all.mpr hk)
  have finite : ∀ᶠ i in atTop, ∀ t, j t b ≤ i :=
    eventually_all.mpr fun t => eventually_ge_atTop _
  refine ⟨k,?_⟩
  filter_upwards [h,finite] with i hi lim
  obtain ⟨t,u,rfl⟩ := hi
  exact (hb u ((rows t).1.le_iff_le.mp (lim t)) t).imp_right fun e => ⟨t,e⟩

/-- A uniform power loss in every interval of L+1 sufficiently late starts. -/
theorem boundedWait (g : Run n r) (cover : Cover n L D) :
    ∀ᶠ i in atTop, ∃ u ≤ L, Loss r D (i+u) := by
  obtain ⟨k,h⟩ := finiteDrops g cover
  obtain ⟨b,hb⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop b] with i hi
  by_contra! no
  have drops (u : Fin (L+1)) : ∃ t, Drop n r (k t) (i+u.val) :=
    (hb _ (hi.trans (Nat.le_add_right _ u.val))).resolve_left (no u.val (by omega))
  choose label ok using drops
  have dec : StrictAnti (fun u : Fin (L+1) => gap (n (i+u.val)) (r (i+u.val))) := by
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro u
    simpa only [Fin.val_succ,Fin.val_castSucc,Nat.add_assoc] using (ok u.castSucc).2
  have inj : Function.Injective label := by
    intro u v eq
    apply dec.injective
    exact (ok u).1.trans ((congrArg k eq).trans (ok v).1.symm)
  have := Fintype.card_le_of_injective label inj
  simp at this

end
end SqMenu
