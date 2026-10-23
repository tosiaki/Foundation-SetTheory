module

public import Foundation.FirstOrder.SetTheory.SetProvabilityHBL2

@[expose] public section
namespace LO.FirstOrder.SetTheory

section Models
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The two consistency conventions agree by the native cut/weakening
theorem, not by identifying their differently represented sequents. -/
theorem models_setZFConsistency_iff_operator_con :
    V ⊧ₘ setZFConsistency ↔ V ⊧ₘ setZFProvabilityOperator.con := by
  rw [models_setZFConsistency_iff, models_setZFProvabilityOperator_con]
  change InternalSetTaitConsistent (internalSetZFAxioms : V) ↔
    ¬ InternalSetTaitProvable (internalSetZFAxioms : V) ({internalSetFalsum} : V)
  exact internalSetTaitConsistent_iff_not_provable_falsum

theorem models_setZFCConsistency_iff_operator_con :
    V ⊧ₘ setZFCConsistency ↔ V ⊧ₘ setZFCProvabilityOperator.con := by
  rw [models_setZFCConsistency_iff, models_setZFCProvabilityOperator_con]
  change InternalSetTaitConsistent (internalSetZFCAxioms : V) ↔
    ¬ InternalSetTaitProvable (internalSetZFCAxioms : V) ({internalSetFalsum} : V)
  exact internalSetTaitConsistent_iff_not_provable_falsum

theorem models_setZFIConsistency_iff_operator_con :
    V ⊧ₘ setZFIConsistency ↔ V ⊧ₘ setZFIProvabilityOperator.con := by
  rw [models_setZFIConsistency_iff, models_setZFIProvabilityOperator_con]
  change InternalSetTaitConsistent (internalSetZFIAxioms : V) ↔
    ¬ InternalSetTaitProvable (internalSetZFIAxioms : V) ({internalSetFalsum} : V)
  exact internalSetTaitConsistent_iff_not_provable_falsum

theorem models_setZFCIConsistency_iff_operator_con :
    V ⊧ₘ setZFCIConsistency ↔ V ⊧ₘ setZFCIProvabilityOperator.con := by
  rw [models_setZFCIConsistency_iff, models_setZFCIProvabilityOperator_con]
  change InternalSetTaitConsistent (internalSetZFCIAxioms : V) ↔
    ¬ InternalSetTaitProvable (internalSetZFCIAxioms : V) ({internalSetFalsum} : V)
  exact internalSetTaitConsistent_iff_not_provable_falsum

end Models

/-- Actual ZF proofs of the consistency identifications needed for the
abstract second-incompleteness obstruction. These equivalences do not
establish HBL3, a fixed point, or inaccessible-model reflection. -/
theorem setZFConsistency_iff_operator_con :
    𝗭𝗙 ⊢ setZFConsistency ⭤ setZFProvabilityOperator.con := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simpa only [Semantics.models_iff] using models_setZFConsistency_iff_operator_con (V := M)

theorem setZFCConsistency_iff_operator_con :
    𝗭𝗙 ⊢ setZFCConsistency ⭤ setZFCProvabilityOperator.con := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simpa only [Semantics.models_iff] using models_setZFCConsistency_iff_operator_con (V := M)

theorem setZFIConsistency_iff_operator_con :
    𝗭𝗙 ⊢ setZFIConsistency ⭤ setZFIProvabilityOperator.con := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simpa only [Semantics.models_iff] using models_setZFIConsistency_iff_operator_con (V := M)

theorem setZFCIConsistency_iff_operator_con :
    𝗭𝗙 ⊢ setZFCIConsistency ⭤ setZFCIProvabilityOperator.con := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simpa only [Semantics.models_iff] using models_setZFCIConsistency_iff_operator_con (V := M)

end LO.FirstOrder.SetTheory
