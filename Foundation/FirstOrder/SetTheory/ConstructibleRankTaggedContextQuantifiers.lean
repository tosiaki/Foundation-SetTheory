module

public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedContext
public import Foundation.FirstOrder.SetTheory.InternalSetTaitGuardedQuantifiers

@[expose] public section
namespace LO.FirstOrder.SetTheory.InternalSetSignedEquivalenceIn
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
variable {T Γ p q g : V}

private theorem guardDisj_forward (hg : IsInternalSetOpenFormula g)
    (h : InternalSetTaitProvable T (insert (internalSetNeg p) (insert q (insert (internalSetNeg g) Γ)))) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetOr (internalSetNeg g) p)) (insert (internalSetOr (internalSetNeg g) q) Γ)) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hq := h.sequent.2 q (by simp)
  have hp := h.sequent.2 (internalSetNeg p) (by simp)
  have swap (a b D : V) : insert a (insert b D) = insert b (insert a D) := by ext x; simp [or_left_comm]
  have idg : InternalSetTaitProvable T (insert (internalSetNeg g) (insert g Γ)) :=
    internalSetTaitProvable_closed (p := g) ((hΓ.insert hg).insert hg.neg) (by simp) (by simp)
  have pos := idg.or_intro_left_context hq
  rw [swap _ g Γ] at pos
  have neg : InternalSetTaitProvable T (insert (internalSetNeg g) (insert q (insert (internalSetNeg p) Γ))) := by
    rw [show insert (internalSetNeg g) (insert q (insert (internalSetNeg p) Γ)) =
      insert (internalSetNeg p) (insert q (insert (internalSetNeg g) Γ)) by
      ext x; simp [or_left_comm,or_comm,or_assoc]]
    exact h
  have neg' := neg.or_pack_context
  rw [swap _ (internalSetNeg p) Γ] at neg'
  rw [internalSetNeg_or,internalSetNeg_neg hg]
  exact pos.and_intro_context neg'

/-- A signed equivalence under hypothesis g yields an unconditional
equivalence of the two implications with that antecedent. -/
theorem disj_guard (h : InternalSetSignedEquivalenceIn T (insert (internalSetNeg g) Γ) p q)
    (hg : IsInternalSetOpenFormula g) :
    InternalSetSignedEquivalenceIn T Γ (internalSetOr (internalSetNeg g) p) (internalSetOr (internalSetNeg g) q) :=
  ⟨guardDisj_forward hg h.forward,guardDisj_forward hg h.backward⟩

/-- The dual construction gives equivalence of g ∧ p and g ∧ q. -/
theorem conj_guard (h : InternalSetSignedEquivalenceIn T (insert (internalSetNeg g) Γ) p q)
    (hg : IsInternalSetOpenFormula g) :
    InternalSetSignedEquivalenceIn T Γ (internalSetAnd g p) (internalSetAnd g q) := by
  have hp := h.backward.sequent.2 p (by simp)
  have hq := h.forward.sequent.2 q (by simp)
  simpa only [internalSetNeg_or,internalSetNeg_neg hg,internalSetNeg_neg hp,internalSetNeg_neg hq] using
    (h.neg.disj_guard hg).neg

theorem all {p q : V} (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hq : IsInternalSetFormula (ω : V) (1 : V) q) (hΓ : IsInternalSetSequent Γ)
    (ih : InternalSetSignedEquivalenceIn T (internalSetShiftSequent Γ) (internalSetSyntacticFree p) (internalSetSyntacticFree q)) :
    InternalSetSignedEquivalenceIn T Γ (internalSetAll p) (internalSetAll q) :=
  ⟨ih.forward.all_congr_context hp hq hΓ,ih.backward.all_congr_context hq hp hΓ⟩

theorem exs {p q : V} (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hq : IsInternalSetFormula (ω : V) (1 : V) q) (hΓ : IsInternalSetSequent Γ)
    (ih : InternalSetSignedEquivalenceIn T (internalSetShiftSequent Γ) (internalSetSyntacticFree p) (internalSetSyntacticFree q)) :
    InternalSetSignedEquivalenceIn T Γ (internalSetExs p) (internalSetExs q) :=
  ⟨ih.forward.exs_congr_context hp hq hΓ,ih.backward.exs_congr_context hq hp hΓ⟩

/-- The induction hypothesis needs to compare the opened children only
when the fresh eigenvariable satisfies the guard. The original side
sequent shifts, including old free-name guards, and is then restored. -/
theorem guarded_all {G : V} (hG : IsInternalSetFormula (ω : V) (1 : V) G)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) (hq : IsInternalSetFormula (ω : V) (1 : V) q)
    (hΓ : IsInternalSetSequent Γ)
    (ih : InternalSetSignedEquivalenceIn T
      (insert (internalSetNeg (internalSetSyntacticFree G)) (internalSetShiftSequent Γ))
      (internalSetSyntacticFree p) (internalSetSyntacticFree q)) :
    InternalSetSignedEquivalenceIn T Γ
      (internalSetAll (internalSetOr (internalSetNeg G) p))
      (internalSetAll (internalSetOr (internalSetNeg G) q)) := by
  apply all (isInternalSetFormula_or_iff.mpr ⟨hG.neg,hp⟩) (isInternalSetFormula_or_iff.mpr ⟨hG.neg,hq⟩) hΓ
  have hFree (x y : V) : internalSetSyntacticFree (internalSetOr x y) =
      internalSetOr (internalSetSyntacticFree x) (internalSetSyntacticFree y) := internalSetSubstAt_or zero_mem_ω
  rw [hFree,hFree,internalSetSyntacticFree_neg hG]
  exact ih.disj_guard hG.syntacticFree

theorem guarded_exs {G : V} (hG : IsInternalSetFormula (ω : V) (1 : V) G)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) (hq : IsInternalSetFormula (ω : V) (1 : V) q)
    (hΓ : IsInternalSetSequent Γ)
    (ih : InternalSetSignedEquivalenceIn T
      (insert (internalSetNeg (internalSetSyntacticFree G)) (internalSetShiftSequent Γ))
      (internalSetSyntacticFree p) (internalSetSyntacticFree q)) :
    InternalSetSignedEquivalenceIn T Γ
      (internalSetExs (internalSetAnd G p)) (internalSetExs (internalSetAnd G q)) := by
  apply exs (isInternalSetFormula_and_iff.mpr ⟨hG,hp⟩) (isInternalSetFormula_and_iff.mpr ⟨hG,hq⟩) hΓ
  have hFree (x y : V) : internalSetSyntacticFree (internalSetAnd x y) =
      internalSetAnd (internalSetSyntacticFree x) (internalSetSyntacticFree y) := internalSetSubstAt_and zero_mem_ω
  rw [hFree,hFree]
  exact ih.conj_guard hG.syntacticFree

end LO.FirstOrder.SetTheory.InternalSetSignedEquivalenceIn
