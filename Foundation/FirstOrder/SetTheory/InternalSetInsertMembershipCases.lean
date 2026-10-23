module

public import Foundation.FirstOrder.SetTheory.InternalSetInsertMembership

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Extract the forward half of the fixed insertion-membership seed in
an arbitrary native context. Only the fixed sentence is instantiated;
there is no reflection of arbitrary native formulas. -/
theorem InternalSetTaitProvable.insert_mem_cases_imp {T Γ w z x y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph z x y) Γ)) :
    InternalSetTaitProvable T (insert
      (internalSetImp (internalSetRel (1 : V) w z)
        (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 : V) w y))) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hI.sequent.subset (by intro p hp; simp [hp])
  have hInst := internalSetTaitProvable_insert_membership_instance hSeed hw hz hx hy
  have hInstΓ := hInst.weaken
    (hΓ.insert (isInternalSetSequent_singleton_iff.mp hInst.sequent)) (by simp)
  exact (hInstΓ.modusPonens_context hI).and_elim_left_context

/-- Membership in an insertion gives the literal native disjunction:
equality to its inserted point or membership in its previous set. -/
theorem InternalSetTaitProvable.insert_mem_cases {T Γ w z x y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph z x y) Γ))
    (hMem : InternalSetTaitProvable T (insert (internalSetRel (1 : V) w z) Γ)) :
    InternalSetTaitProvable T (insert
      (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 : V) w y)) Γ) :=
  (insert_mem_cases_imp hSeed hw hz hx hy hI).modusPonens_context hMem

/-- The two signed native case derivations discharge the insertion
membership. These are actual branch proofs in the same entire context,
not a host-level case distinction on semantic membership. -/
theorem InternalSetTaitProvable.insert_mem_cases_elim {T Γ w z x y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph z x y) Γ))
    (hMem : InternalSetTaitProvable T (insert (internalSetRel (1 : V) w z) Γ))
    (hEqCase : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetRel (0 : V) w x)) Γ))
    (hOldCase : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetRel (1 : V) w y)) Γ)) :
    InternalSetTaitProvable T Γ := by
  have hΓ : IsInternalSetSequent Γ := hI.sequent.subset (by intro p hp; simp [hp])
  have hCases := insert_mem_cases hSeed hw hz hx hy hI hMem
  have hCasesFormula : IsInternalSetOpenFormula
      (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 : V) w y)) :=
    hCases.sequent.2 _ (by simp)
  have hNotCases : InternalSetTaitProvable T (insert
      (internalSetNeg (internalSetOr (internalSetRel (0 : V) w x)
        (internalSetRel (1 : V) w y))) Γ) := by
    simpa only [internalSetNeg_or] using hEqCase.and_intro_context hOldCase
  exact hCases.cut hNotCases hΓ hCasesFormula

/-- The concrete ZF case rule uses the existing actual derivation of
the single fixed seed; terms and the surrounding context remain native. -/
theorem internalSetZFTaitProvable_insert_mem_cases {Γ w z x y : V}
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hI : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetInsertGraph z x y) Γ))
    (hMem : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetRel (1 : V) w z) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert
      (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 : V) w y)) Γ) :=
  InternalSetTaitProvable.insert_mem_cases internalSetZFProvable_insertMembershipSentence
    hw hz hx hy hI hMem

end LO.FirstOrder.SetTheory
