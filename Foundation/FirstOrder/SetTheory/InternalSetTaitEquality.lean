module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitQuantifierClosure
public import Foundation.FirstOrder.SetTheory.InternalSetZFProofQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The actual singleton-bound substitution on the diagonal atomic
body. This identity is total: neither t nor r needs to be a valid code. -/
theorem internalSetSyntacticSubst_rel_bvarZero (r t : V) :
    internalSetSyntacticSubst t
      (internalSetRel r (internalSetBvar (0 : V)) (internalSetBvar (0 : V))) =
      internalSetRel r t t := by
  unfold internalSetSyntacticSubst internalSetSubst
  rw [internalSetSubstAt_rel zero_mem_ω]
  simp only [internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero,
    internalSetTermSubst_bvar,internalSetBoundSingletonMap_value]

/-- Exact substitution into the equality-reflexivity axiom's body. -/
theorem internalSetSyntacticSubst_refl (t : V) :
    internalSetSyntacticSubst t
      (internalSetRel (0 : V) (internalSetBvar (0 : V)) (internalSetBvar (0 : V))) =
      internalSetRel (0 : V) t t :=
  internalSetSyntacticSubst_rel_bvarZero 0 t

/-- Reflexivity for any valid native zero-context term, including a
nonstandard free-name index. The proof instantiates the actual quoted
reflexivity axiom; it does not quote an external syntax tree for t. -/
theorem internalSetTaitProvable_eq_refl {T t : V}
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetTaitProvable T ({internalSetRel (0 : V) t t} : V) := by
  have hb : IsInternalSetTerm (ω : V) (1 : V) (internalSetBvar (0 : V)) :=
    isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω 1,by simp⟩
  have hp : IsInternalSetFormula (ω : V) (1 : V)
      (internalSetRel (0 : V) (internalSetBvar (0 : V)) (internalSetBvar (0 : V))) :=
    isInternalSetFormula_rel_iff.mpr ⟨ofNat_mem_ω 1,by simp,hb,hb⟩
  have hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (Theory.Eq.refl ℒₛₑₜ)} : V) :=
    internalSetTaitProvable_axiom
      (isInternalSetSequent_singleton_iff.mpr
        (isInternalSetFormula_quoteSetSemisentence (ω : V) (Theory.Eq.refl ℒₛₑₜ)))
      (by simp) hRefl
  have hAll : InternalSetTaitProvable T
      ({internalSetAll (internalSetRel (0 : V)
        (internalSetBvar (0 : V)) (internalSetBvar (0 : V)))} : V) := hSeed
  simpa only [internalSetSyntacticSubst_refl] using hAll.all_elim hp ht

/-- Concrete native ZF proves reflexivity of every valid native term.
Only the fixed reflexivity axiom, not the supplied term, is quoted. -/
theorem internalSetZFProvable_eq_refl {t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetZFProvable (internalSetRel (0 : V) t t) :=
  internalSetTaitProvable_eq_refl
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl)) ht

end LO.FirstOrder.SetTheory
