module

public import Foundation.FirstOrder.SetTheory.ConstructibleChoiceInternalConsistency
public import Foundation.FirstOrder.SetTheory.GCH

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Consistency of the actual native ZFC axiom set with one named sentence
adjoined. In particular, its schemas still range over all internal formula codes. -/
def setZFCAdjoinedConsistency (σ : Sentence ℒₛₑₜ) : Sentence ℒₛₑₜ := f“∃ T,
  !internalSetZFCAxioms.dfn T ∧ ∃ U,
    !(internalSetTheoryExtension.dfn σ) U T ∧ !InternalSetTaitConsistent.dfn U”

abbrev setZFGCHConsistency : Sentence ℒₛₑₜ :=
  setZFAdjoinedConsistency Axiom.generalizedContinuumHypothesis

abbrev setZFCGCHConsistency : Sentence ℒₛₑₜ :=
  setZFCAdjoinedConsistency Axiom.generalizedContinuumHypothesis

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

@[simp] theorem models_setZFCAdjoinedConsistency_iff (σ : Sentence ℒₛₑₜ) :
    V ⊧ₘ setZFCAdjoinedConsistency σ ↔
      InternalSetTaitConsistent (internalSetTheoryExtension σ (internalSetZFCAxioms : V)) := by
  simp [setZFCAdjoinedConsistency, models_iff]

theorem models_setZFCConsistency_of_models_setZFCAdjoinedConsistency (σ : Sentence ℒₛₑₜ)
    (h : V ⊧ₘ setZFCAdjoinedConsistency σ) : V ⊧ₘ setZFCConsistency :=
  models_setZFCConsistency_iff.mpr
    (((models_setZFCAdjoinedConsistency_iff σ).mp h).anti (subset_internalSetTheoryExtension σ _))

theorem models_setZFConsistency_of_models_setZFAdjoinedConsistency (σ : Sentence ℒₛₑₜ)
    (h : V ⊧ₘ setZFAdjoinedConsistency σ) : V ⊧ₘ setZFConsistency :=
  models_setZFConsistency_iff.mpr
    (((models_setZFAdjoinedConsistency_iff σ).mp h).anti (subset_internalSetTheoryExtension σ _))

theorem models_setZFAdjoinedConsistency_of_models_setZFCAdjoinedConsistency (σ : Sentence ℒₛₑₜ)
    (h : V ⊧ₘ setZFCAdjoinedConsistency σ) : V ⊧ₘ setZFAdjoinedConsistency σ :=
  (models_setZFAdjoinedConsistency_iff σ).mpr (((models_setZFCAdjoinedConsistency_iff σ).mp h).anti
    (internalSetTheoryExtension_mono σ internalSetZFAxioms_subset_internalSetZFCAxioms))

theorem models_setZFGCHConsistency_of_models_setZFCGCHConsistency
    (h : V ⊧ₘ setZFCGCHConsistency) : V ⊧ₘ setZFGCHConsistency :=
  models_setZFAdjoinedConsistency_of_models_setZFCAdjoinedConsistency _ h

/-- If ZF proves that σ supplies both choice and τ, then consistency of
native ZF+σ implies consistency of native ZFC+τ, by replaying axioms. -/
theorem internalSetTaitConsistent_zfcAdjoined_of_zf_imp {σ τ : Sentence ℒₛₑₜ}
    (hChoice : 𝗭𝗙 ⊢ σ ➝ Axiom.choice) (hτ : 𝗭𝗙 ⊢ σ ➝ τ)
    (hCon : InternalSetTaitConsistent (internalSetTheoryExtension σ (internalSetZFAxioms : V))) :
    InternalSetTaitConsistent (internalSetTheoryExtension τ (internalSetZFCAxioms : V)) := by
  apply hCon.of_axioms_provable
  intro p hp hpForm
  rcases mem_internalSetTheoryExtension.mp hp with rfl | hp
  · exact internalSetTaitProvable_adjoined_of_zf_imp hτ
  rw [internalSetZFCAxioms_eq_adjoin_choice] at hp
  rcases mem_internalSetTheoryExtension.mp hp with rfl | hp
  · exact internalSetTaitProvable_adjoined_of_zf_imp hChoice
  · exact internalSetTaitProvable_axiom (isInternalSetSequent_singleton_iff.mpr hpForm)
      (by simp) (subset_internalSetTheoryExtension σ _ p hp)

end LO.FirstOrder.SetTheory
