module

public import Foundation.FirstOrder.SetTheory.InternalSetConcretePositiveIntrospection
public import Foundation.FirstOrder.SetTheory.SetProvabilityHBL2

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Actual positive introspection in every ambient ZF model supplies
HBL3 by first-order completeness. No target-theory model is assumed. -/
theorem setProvabilityOperator_hbl3_of_models {T : Theory ℒₛₑₜ}
    (B : ProvabilityAbstraction.ProvabilityOperator 𝗭𝗙 T)
    (hIntrospection : ∀ (M : Type) [SetStructure M] [Nonempty M] [M ⊧ₘ* 𝗭𝗙]
      (σ : Sentence ℒₛₑₜ), M ⊧ₘ B σ → M ⊧ₘ B (B σ)) : B.HBL3 := by
  refine ⟨?_⟩
  intro σ
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simpa only [Semantics.Imp.models_imply] using hIntrospection M σ

instance setZFProvabilityOperator.hbl3 : setZFProvabilityOperator.HBL3 :=
  setProvabilityOperator_hbl3_of_models _ (by
    intro M _ _ _ σ h
    letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
    rw [models_setZFProvabilityOperator] at h ⊢
    have hNative := h.positiveIntrospection
    rw [internalSetNamedApply_quoteSentence] at hNative
    exact hNative)

instance setZFCProvabilityOperator.hbl3 : setZFCProvabilityOperator.HBL3 :=
  setProvabilityOperator_hbl3_of_models _ (by
    intro M _ _ _ σ h
    letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
    rw [models_setZFCProvabilityOperator] at h ⊢
    have hNative := h.positiveIntrospection
    rw [internalSetNamedApply_quoteSentence] at hNative
    exact hNative)

instance setZFIProvabilityOperator.hbl3 : setZFIProvabilityOperator.HBL3 :=
  setProvabilityOperator_hbl3_of_models _ (by
    intro M _ _ _ σ h
    letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
    rw [models_setZFIProvabilityOperator] at h ⊢
    have hNative := h.positiveIntrospection
    rw [internalSetNamedApply_quoteSentence] at hNative
    exact hNative)

instance setZFCIProvabilityOperator.hbl3 : setZFCIProvabilityOperator.HBL3 :=
  setProvabilityOperator_hbl3_of_models _ (by
    intro M _ _ _ σ h
    letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
    rw [models_setZFCIProvabilityOperator] at h ⊢
    have hNative := h.positiveIntrospection
    rw [internalSetNamedApply_quoteSentence] at hNative
    exact hNative)

/-- The concrete operators now carry all three derivability conditions. -/
instance setZFProvabilityOperator.hbl : setZFProvabilityOperator.HBL where
instance setZFCProvabilityOperator.hbl : setZFCProvabilityOperator.HBL where
instance setZFIProvabilityOperator.hbl : setZFIProvabilityOperator.HBL where
instance setZFCIProvabilityOperator.hbl : setZFCIProvabilityOperator.HBL where

end LO.FirstOrder.SetTheory
