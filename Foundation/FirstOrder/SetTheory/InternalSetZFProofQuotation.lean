module

public import Foundation.FirstOrder.SetTheory.InternalSetAxiomSchemaQuotation
public import Foundation.FirstOrder.SetTheory.InternalSetZFProvability
public import Foundation.FirstOrder.SetTheory.InternalSetTaitExternalConsequences

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every external ZF axiom has its exact native code in the actual
native axiom set. This implication does not assume that all native schema
witnesses are externally standard. -/
theorem quoteSetSentence_mem_internalSetZFAxioms {σ : Sentence ℒₛₑₜ}
    (hσ : σ ∈ (𝗭𝗙 : Theory ℒₛₑₜ)) :
    SetSyntaxQuotation.quoteSetSentence (V := V) σ ∈ (internalSetZFAxioms : V) :=
  mem_internalSetZFAxioms.mpr (IsInternalSetZFAxiom.of_axiom hσ)

theorem quoteSetSentence_mem_internalSetZFCAxioms {σ : Sentence ℒₛₑₜ}
    (hσ : σ ∈ (𝗭𝗙𝗖 : Theory ℒₛₑₜ)) :
    SetSyntaxQuotation.quoteSetSentence (V := V) σ ∈ (internalSetZFCAxioms : V) :=
  mem_internalSetZFCAxioms.mpr (IsInternalSetZFCAxiom.of_axiom hσ)

/-- An actual external ZF proof quotes to the concrete native checker.
This is a modelwise quotation theorem; formalized D1 remains separate. -/
theorem internalSetZFProvable_of_provable {σ : Sentence ℒₛₑₜ} (hσ : 𝗭𝗙 ⊢ σ) :
    InternalSetZFProvable (SetSyntaxQuotation.quoteSetSentence (V := V) σ) :=
  internalSetTaitProvable_quoteSentence_of_provable
    (fun _ h ↦ quoteSetSentence_mem_internalSetZFAxioms h) hσ

theorem internalSetZFCProvable_of_provable {σ : Sentence ℒₛₑₜ} (hσ : 𝗭𝗙𝗖 ⊢ σ) :
    InternalSetZFCProvable (SetSyntaxQuotation.quoteSetSentence (V := V) σ) :=
  internalSetTaitProvable_quoteSentence_of_provable
    (fun _ h ↦ quoteSetSentence_mem_internalSetZFCAxioms h) hσ

/-- The fixed provability sentence applied to a named sentence code is
true whenever the corresponding external theorem has a proof. Neither
provability of this instance in ZF nor HBL is implicit in the conclusion. -/
theorem models_zfProvability_of_provable {σ : Sentence ℒₛₑₜ} (hσ : 𝗭𝗙 ⊢ σ) :
    V ⊧ₘ applyToSetSentenceCode InternalSetZFProvable.dfn σ := by
  rw [models_applyToSetSentenceCode]
  simpa using internalSetZFProvable_of_provable (V := V) hσ

theorem models_zfcProvability_of_provable {σ : Sentence ℒₛₑₜ} (hσ : 𝗭𝗙𝗖 ⊢ σ) :
    V ⊧ₘ applyToSetSentenceCode InternalSetZFCProvable.dfn σ := by
  rw [models_applyToSetSentenceCode]
  simpa using internalSetZFCProvable_of_provable (V := V) hσ

/-- A model of the concrete native consistency sentence implies external
syntactic consistency, by the actual proof-quotation map above. The
converse and the internal consistency-reflection proof are not asserted. -/
theorem consistent_zf_of_models_setZFConsistency (h : V ⊧ₘ setZFConsistency) :
    Entailment.Consistent (𝗭𝗙 : Theory ℒₛₑₜ) :=
  consistent_of_internalSetTaitConsistent
    (fun _ hσ ↦ quoteSetSentence_mem_internalSetZFAxioms hσ)
    (models_setZFConsistency_iff.mp h)

theorem consistent_zfc_of_models_setZFCConsistency (h : V ⊧ₘ setZFCConsistency) :
    Entailment.Consistent (𝗭𝗙𝗖 : Theory ℒₛₑₜ) :=
  consistent_of_internalSetTaitConsistent
    (fun _ hσ ↦ quoteSetSentence_mem_internalSetZFCAxioms hσ)
    (models_setZFCConsistency_iff.mp h)

end LO.FirstOrder.SetTheory
