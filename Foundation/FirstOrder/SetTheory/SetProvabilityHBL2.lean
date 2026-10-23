module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitImplication
public import Foundation.FirstOrder.SetTheory.SetZFProvabilityOperator
public import Foundation.FirstOrder.SetTheory.SetInaccessibleProvabilityOperator

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A semantic criterion for actual HBL2 over base ZF. Completeness is
applied only after implication elimination has been established for every
ambient ZF model; no existence or soundness of a target-theory model is
assumed. -/
theorem setProvabilityOperator_hbl2_of_models {T : Theory ℒₛₑₜ}
    (B : ProvabilityAbstraction.ProvabilityOperator 𝗭𝗙 T)
    (hMP : ∀ (M : Type) [SetStructure M] [Nonempty M] [M ⊧ₘ* 𝗭𝗙]
      (σ τ : Sentence ℒₛₑₜ),
      M ⊧ₘ B (σ ➝ τ) → M ⊧ₘ B σ → M ⊧ₘ B τ) : B.HBL2 := by
  refine ⟨?_⟩
  intro σ τ
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simpa only [Semantics.Imp.models_imply] using hMP M σ τ

section Native
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem InternalSetZFProvable.modusPonens {p q : V}
    (hpq : InternalSetZFProvable (internalSetImp p q)) (hp : InternalSetZFProvable p) :
    InternalSetZFProvable q := InternalSetTaitProvable.modusPonens hpq hp

theorem InternalSetZFCProvable.modusPonens {p q : V}
    (hpq : InternalSetZFCProvable (internalSetImp p q)) (hp : InternalSetZFCProvable p) :
    InternalSetZFCProvable q := InternalSetTaitProvable.modusPonens hpq hp

theorem InternalSetZFIProvable.modusPonens {p q : V}
    (hpq : InternalSetZFIProvable (internalSetImp p q)) (hp : InternalSetZFIProvable p) :
    InternalSetZFIProvable q := InternalSetTaitProvable.modusPonens hpq hp

theorem InternalSetZFCIProvable.modusPonens {p q : V}
    (hpq : InternalSetZFCIProvable (internalSetImp p q)) (hp : InternalSetZFCIProvable p) :
    InternalSetZFCIProvable q := InternalSetTaitProvable.modusPonens hpq hp

end Native

/-- These are HBL2 instances, not HBL: positive introspection and a
Gödel fixed point have not been supplied. -/
instance setZFProvabilityOperator.hbl2 : setZFProvabilityOperator.HBL2 :=
  setProvabilityOperator_hbl2_of_models _ (by
    intro M _ _ _ σ τ hpq hp
    letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
    rw [models_setZFProvabilityOperator] at hpq hp ⊢
    rw [← internalSetImp_quoteSetSentence] at hpq
    exact hpq.modusPonens hp)

instance setZFCProvabilityOperator.hbl2 : setZFCProvabilityOperator.HBL2 :=
  setProvabilityOperator_hbl2_of_models _ (by
    intro M _ _ _ σ τ hpq hp
    letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
    rw [models_setZFCProvabilityOperator] at hpq hp ⊢
    rw [← internalSetImp_quoteSetSentence] at hpq
    exact hpq.modusPonens hp)

instance setZFIProvabilityOperator.hbl2 : setZFIProvabilityOperator.HBL2 :=
  setProvabilityOperator_hbl2_of_models _ (by
    intro M _ _ _ σ τ hpq hp
    letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
    rw [models_setZFIProvabilityOperator] at hpq hp ⊢
    rw [← internalSetImp_quoteSetSentence] at hpq
    exact hpq.modusPonens hp)

instance setZFCIProvabilityOperator.hbl2 : setZFCIProvabilityOperator.HBL2 :=
  setProvabilityOperator_hbl2_of_models _ (by
    intro M _ _ _ σ τ hpq hp
    letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
    rw [models_setZFCIProvabilityOperator] at hpq hp ⊢
    rw [← internalSetImp_quoteSetSentence] at hpq
    exact hpq.modusPonens hp)

end LO.FirstOrder.SetTheory
