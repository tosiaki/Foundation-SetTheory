module

public import Foundation.FirstOrder.SetTheory.InternalSetZFProofQuotation
public import Foundation.FirstOrder.SetTheory.SetProvabilityOperator

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- D1 is proved explicitly: quotation of a supplied external proof works
in every model of ZF, so first-order completeness yields a ZF proof of
its concrete provability statement. No model-existence assumption is used. -/
theorem setZFProvability_D1 {σ : Sentence ℒₛₑₜ} (hσ : 𝗭𝗙 ⊢ σ) :
    𝗭𝗙 ⊢ applyToSetSentenceCode InternalSetZFProvable.dfn σ := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  exact models_zfProvability_of_provable (V := M) hσ

/-- The same weak base proves quotation of every supplied ZFC proof.
The native ZFC axiom set can be named and checked in ZF without assuming
that the ambient model satisfies its choice axiom. -/
theorem setZFCProvability_D1 {σ : Sentence ℒₛₑₜ} (hσ : 𝗭𝗙𝗖 ⊢ σ) :
    𝗭𝗙 ⊢ applyToSetSentenceCode InternalSetZFCProvable.dfn σ := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  exact models_zfcProvability_of_provable (V := M) hσ

/-- A concrete native-code provability operator, with D1 supplied by the
theorem above. HBL2, HBL3 and a Gödel fixed point remain separate work. -/
def setZFProvabilityOperator : ProvabilityAbstraction.ProvabilityOperator 𝗭𝗙 𝗭𝗙 :=
  setCodeProvabilityOperator InternalSetZFProvable.dfn setZFProvability_D1

def setZFCProvabilityOperator : ProvabilityAbstraction.ProvabilityOperator 𝗭𝗙 𝗭𝗙𝗖 :=
  setCodeProvabilityOperator InternalSetZFCProvable.dfn setZFCProvability_D1

@[simp] theorem setZFProvabilityOperator_apply (σ : Sentence ℒₛₑₜ) :
    setZFProvabilityOperator σ = applyToSetSentenceCode InternalSetZFProvable.dfn σ := rfl

@[simp] theorem setZFCProvabilityOperator_apply (σ : Sentence ℒₛₑₜ) :
    setZFCProvabilityOperator σ = applyToSetSentenceCode InternalSetZFCProvable.dfn σ := rfl

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

@[simp] theorem models_setZFProvabilityOperator (σ : Sentence ℒₛₑₜ) :
    V ⊧ₘ setZFProvabilityOperator σ ↔
      InternalSetZFProvable (SetSyntaxQuotation.quoteSetSentence (V := V) σ) := by
  simp [setZFProvabilityOperator]

@[simp] theorem models_setZFCProvabilityOperator (σ : Sentence ℒₛₑₜ) :
    V ⊧ₘ setZFCProvabilityOperator σ ↔
      InternalSetZFCProvable (SetSyntaxQuotation.quoteSetSentence (V := V) σ) := by
  simp [setZFCProvabilityOperator]

/-- Operator-consistency is literally nonprovability of the falsum
singleton. Its equivalence to the empty-sequent consistency sentences is
not inferred from the definitions and is not asserted here. -/
@[simp] theorem models_setZFProvabilityOperator_con :
    V ⊧ₘ setZFProvabilityOperator.con ↔
      ¬ InternalSetZFProvable (SetSyntaxQuotation.quoteSetSentence (V := V) (⊥ : Sentence ℒₛₑₜ)) := by
  simp [ProvabilityAbstraction.ProvabilityOperator.con]

@[simp] theorem models_setZFCProvabilityOperator_con :
    V ⊧ₘ setZFCProvabilityOperator.con ↔
      ¬ InternalSetZFCProvable (SetSyntaxQuotation.quoteSetSentence (V := V) (⊥ : Sentence ℒₛₑₜ)) := by
  simp [ProvabilityAbstraction.ProvabilityOperator.con]

end LO.FirstOrder.SetTheory
