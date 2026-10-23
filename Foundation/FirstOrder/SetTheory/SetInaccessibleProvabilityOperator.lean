module

public import Foundation.FirstOrder.SetTheory.InternalSetInaccessibleProvability
public import Foundation.FirstOrder.SetTheory.SetProvabilityOperator

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A supplied external proof quotes into the actual native inaccessible
extension. The ambient model need only satisfy ZF: this is proof syntax,
not soundness of the inaccessible or choice axiom in that model. -/
theorem internalSetZFIProvable_of_provable {σ : Sentence ℒₛₑₜ}
    (hσ : ZermeloFraenkelInaccessible ⊢ σ) :
    InternalSetZFIProvable (SetSyntaxQuotation.quoteSetSentence (V := V) σ) :=
  internalSetTaitProvable_quoteSentence_of_provable
    (fun _ h ↦ quoteSetSentence_mem_internalSetZFIAxioms h) hσ

theorem internalSetZFCIProvable_of_provable {σ : Sentence ℒₛₑₜ}
    (hσ : ZermeloFraenkelChoiceInaccessible ⊢ σ) :
    InternalSetZFCIProvable (SetSyntaxQuotation.quoteSetSentence (V := V) σ) :=
  internalSetTaitProvable_quoteSentence_of_provable
    (fun _ h ↦ quoteSetSentence_mem_internalSetZFCIAxioms h) hσ

theorem models_zfiProvability_of_provable {σ : Sentence ℒₛₑₜ}
    (hσ : ZermeloFraenkelInaccessible ⊢ σ) :
    V ⊧ₘ applyToSetSentenceCode InternalSetZFIProvable.dfn σ := by
  rw [models_applyToSetSentenceCode]
  simpa using internalSetZFIProvable_of_provable (V := V) hσ

theorem models_zfciProvability_of_provable {σ : Sentence ℒₛₑₜ}
    (hσ : ZermeloFraenkelChoiceInaccessible ⊢ σ) :
    V ⊧ₘ applyToSetSentenceCode InternalSetZFCIProvable.dfn σ := by
  rw [models_applyToSetSentenceCode]
  simpa using internalSetZFCIProvable_of_provable (V := V) hσ

theorem consistent_zfi_of_models_setZFIConsistency (h : V ⊧ₘ setZFIConsistency) :
    Entailment.Consistent ZermeloFraenkelInaccessible :=
  consistent_of_internalSetTaitConsistent
    (fun _ hσ ↦ quoteSetSentence_mem_internalSetZFIAxioms hσ)
    (models_setZFIConsistency_iff.mp h)

theorem consistent_zfci_of_models_setZFCIConsistency (h : V ⊧ₘ setZFCIConsistency) :
    Entailment.Consistent ZermeloFraenkelChoiceInaccessible :=
  consistent_of_internalSetTaitConsistent
    (fun _ hσ ↦ quoteSetSentence_mem_internalSetZFCIAxioms hσ)
    (models_setZFCIConsistency_iff.mp h)

omit [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
/-- Completeness upgrades modelwise quotation to actual D1 over base ZF.
No existence or consistency of an inaccessible-extension model is assumed. -/
theorem setZFIProvability_D1 {σ : Sentence ℒₛₑₜ}
    (hσ : ZermeloFraenkelInaccessible ⊢ σ) :
    𝗭𝗙 ⊢ applyToSetSentenceCode InternalSetZFIProvable.dfn σ := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  exact models_zfiProvability_of_provable (V := M) hσ

omit [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
theorem setZFCIProvability_D1 {σ : Sentence ℒₛₑₜ}
    (hσ : ZermeloFraenkelChoiceInaccessible ⊢ σ) :
    𝗭𝗙 ⊢ applyToSetSentenceCode InternalSetZFCIProvable.dfn σ := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  exact models_zfciProvability_of_provable (V := M) hσ

/-- These operators carry D1 only. HBL2, HBL3, fixed points and any
internal model-reflection theorem are separate obligations. -/
def setZFIProvabilityOperator :
    ProvabilityAbstraction.ProvabilityOperator 𝗭𝗙 ZermeloFraenkelInaccessible :=
  setCodeProvabilityOperator InternalSetZFIProvable.dfn setZFIProvability_D1

def setZFCIProvabilityOperator :
    ProvabilityAbstraction.ProvabilityOperator 𝗭𝗙 ZermeloFraenkelChoiceInaccessible :=
  setCodeProvabilityOperator InternalSetZFCIProvable.dfn setZFCIProvability_D1

@[simp] theorem setZFIProvabilityOperator_apply (σ : Sentence ℒₛₑₜ) :
    setZFIProvabilityOperator σ = applyToSetSentenceCode InternalSetZFIProvable.dfn σ := rfl

@[simp] theorem setZFCIProvabilityOperator_apply (σ : Sentence ℒₛₑₜ) :
    setZFCIProvabilityOperator σ = applyToSetSentenceCode InternalSetZFCIProvable.dfn σ := rfl

@[simp] theorem models_setZFIProvabilityOperator (σ : Sentence ℒₛₑₜ) :
    V ⊧ₘ setZFIProvabilityOperator σ ↔
      InternalSetZFIProvable (SetSyntaxQuotation.quoteSetSentence (V := V) σ) := by
  simp [setZFIProvabilityOperator]

@[simp] theorem models_setZFCIProvabilityOperator (σ : Sentence ℒₛₑₜ) :
    V ⊧ₘ setZFCIProvabilityOperator σ ↔
      InternalSetZFCIProvable (SetSyntaxQuotation.quoteSetSentence (V := V) σ) := by
  simp [setZFCIProvabilityOperator]

@[simp] theorem models_setZFIProvabilityOperator_con :
    V ⊧ₘ setZFIProvabilityOperator.con ↔
      ¬ InternalSetZFIProvable
        (SetSyntaxQuotation.quoteSetSentence (V := V) (⊥ : Sentence ℒₛₑₜ)) := by
  simp [ProvabilityAbstraction.ProvabilityOperator.con]

@[simp] theorem models_setZFCIProvabilityOperator_con :
    V ⊧ₘ setZFCIProvabilityOperator.con ↔
      ¬ InternalSetZFCIProvable
        (SetSyntaxQuotation.quoteSetSentence (V := V) (⊥ : Sentence ℒₛₑₜ)) := by
  simp [ProvabilityAbstraction.ProvabilityOperator.con]

end LO.FirstOrder.SetTheory
