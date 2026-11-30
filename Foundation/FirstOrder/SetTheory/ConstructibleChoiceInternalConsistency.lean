module

public import Foundation.FirstOrder.SetTheory.ConstructibleWellOrderChoice
public import Foundation.FirstOrder.SetTheory.InternalSetTaitProofInterpretation
public import Foundation.FirstOrder.SetTheory.InternalSetTaitImplication
public import Foundation.FirstOrder.SetTheory.InternalSetTheoryExtensions
public import Foundation.FirstOrder.SetTheory.SetZFProvabilityOperator

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The native consistency sentence for ZF with one specified sentence adjoined. -/
def setZFAdjoinedConsistency (σ : Sentence ℒₛₑₜ) : Sentence ℒₛₑₜ := f“∃ T,
  !internalSetZFAxioms.dfn T ∧ ∃ U,
    !(internalSetTheoryExtension.dfn σ) U T ∧ !InternalSetTaitConsistent.dfn U”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

@[simp] theorem models_setZFAdjoinedConsistency_iff (σ : Sentence ℒₛₑₜ) :
    V ⊧ₘ setZFAdjoinedConsistency σ ↔
      InternalSetTaitConsistent (internalSetTheoryExtension σ (internalSetZFAxioms : V)) := by
  simp [setZFAdjoinedConsistency, models_iff]

/-- The schemas in the two native axiom sets are identical, even for nonstandard
formula codes. Only the fixed choice axiom has been added. -/
theorem internalSetZFCAxioms_eq_adjoin_choice :
    (internalSetZFCAxioms : V) = internalSetTheoryExtension Axiom.choice internalSetZFAxioms := by
  ext p
  rw [mem_internalSetZFCAxioms, mem_internalSetTheoryExtension, mem_internalSetZFAxioms]
  constructor
  · rintro (⟨σ, hσ, rfl⟩ | hs)
    · rcases (mem_setFixedZFCAxioms_iff σ).mp hσ with hf | rfl
      · exact Or.inr (Or.inl ⟨σ, hf, rfl⟩)
      · exact Or.inl rfl
    · exact Or.inr (Or.inr hs)
  · rintro (rfl | h)
    · exact Or.inl IsInternalSetFixedZFCAxiom.choice
    · exact h.to_zfc

/-- Quotation and native modus ponens turn a fixed ZF implication into an
actual native proof from the adjoined antecedent. -/
theorem internalSetTaitProvable_adjoined_of_zf_imp {σ τ : Sentence ℒₛₑₜ}
    (h : 𝗭𝗙 ⊢ σ ➝ τ) :
    InternalSetTaitProvable (internalSetTheoryExtension σ (internalSetZFAxioms : V))
      ({SetSyntaxQuotation.quoteSetSentence τ} : V) := by
  have hImp := internalSetZFProvable_of_provable (V := V) h
  unfold InternalSetZFProvable at hImp
  rw [← internalSetImp_quoteSetSentence] at hImp
  apply (hImp.mono (subset_internalSetTheoryExtension σ _)).modusPonens
  exact internalSetTaitProvable_axiom
    (isInternalSetSequent_singleton_iff.mpr (isInternalSetFormula_quoteSetSemisentence (ω : V) σ))
    (by simp) (quote_mem_internalSetTheoryExtension σ _)

/-- Replacing an adjoined axiom by a ZF-provably weaker one preserves native
consistency, without assuming either axiom in the ambient model. -/
theorem internalSetTaitConsistent_adjoined_of_zf_imp {σ τ : Sentence ℒₛₑₜ}
    (h : 𝗭𝗙 ⊢ σ ➝ τ)
    (hC : InternalSetTaitConsistent (internalSetTheoryExtension σ (internalSetZFAxioms : V))) :
    InternalSetTaitConsistent (internalSetTheoryExtension τ (internalSetZFAxioms : V)) := by
  apply hC.of_axioms_provable
  intro p hp hpForm
  rcases mem_internalSetTheoryExtension.mp hp with rfl | hp
  · exact internalSetTaitProvable_adjoined_of_zf_imp h
  · exact internalSetTaitProvable_axiom (isInternalSetSequent_singleton_iff.mpr hpForm)
      (by simp) (subset_internalSetTheoryExtension σ _ p hp)

theorem zf_proves_constructibility_implies_choice :
    𝗭𝗙 ⊢ axiomOfConstructibility ➝ Axiom.choice := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  exact (Semantics.Imp.models_imply ..).mpr (models_choice_of_axiomOfConstructibility (V := M))

/-- The consistency of ZF+V=L here is the native *sentence*, not consistency
of an external Lean theory. -/
theorem zf_proves_zfcConsistency_of_constructibilityConsistency :
    𝗭𝗙 ⊢ setZFAdjoinedConsistency axiomOfConstructibility ➝ setZFCConsistency := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  apply (Semantics.Imp.models_imply ..).mpr
  intro h
  apply models_setZFCConsistency_iff.mpr
  rw [internalSetZFCAxioms_eq_adjoin_choice]
  exact internalSetTaitConsistent_adjoined_of_zf_imp zf_proves_constructibility_implies_choice
    ((models_setZFAdjoinedConsistency_iff _).mp h)

end LO.FirstOrder.SetTheory
