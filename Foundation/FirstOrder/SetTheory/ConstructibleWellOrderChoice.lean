module

public import Foundation.FirstOrder.SetTheory.ConstructibleWellOrder

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The uniform canonical stage construction proves V=L implies the
well-ordering principle. No constructibility-of-orders premise is added. -/
theorem hasWellOrdering_of_constructibility (hVL : ∀ X : V, IsConstructible X) :
    HasWellOrdering V :=
  hasWellOrdering_of_constructibleStages hVL (fun _ hα ↦ constructibleHierarchy_isWellOrderable hα)

theorem hasChoice_of_constructibility (hVL : ∀ X : V, IsConstructible X) : HasChoice V :=
  (hasWellOrdering_of_constructibility hVL).hasChoice

/-- Semantic implication between the actual fixed V=L and choice
sentences, valid in every native ZF model. -/
theorem models_choice_of_axiomOfConstructibility (hVL : V ⊧ₘ axiomOfConstructibility) :
    V ⊧ₘ Axiom.choice :=
  models_choice_iff.mpr (hasChoice_of_constructibility (eval_axiomOfConstructibility.mp hVL))

attribute [local instance] constructible_modelsZermelo constructible_modelsZF

/-- Apply the same ZF theorem inside L, which already satisfies V=L.
This avoids assuming ambient AC or upward absoluteness of well-orders. -/
theorem constructible_hasWellOrdering : HasWellOrdering (Constructible V) :=
  hasWellOrdering_of_constructibility constructible_isInternallyConstructible

theorem constructible_hasChoice : HasChoice (Constructible V) :=
  constructible_hasWellOrdering.hasChoice

theorem constructible_modelsAC : (Constructible V) ⊧ₘ* 𝗔𝗖 :=
  models_AC_iff.mpr constructible_hasChoice

/-- The global constructible class is a ZFC model over ambient ZF alone.
The full external ZF schemas were established before constructing choice. -/
theorem constructible_modelsZFC : (Constructible V) ⊧ₘ* 𝗭𝗙𝗖 :=
  ModelsTheory.add_iff.mpr ⟨constructible_modelsZF,constructible_modelsAC⟩

theorem constructible_evalInClass_choice :
    evalInClass (IsConstructible (V := V)) ![] Axiom.choice :=
  (constructible_modelsSentence_iff Axiom.choice).mp (models_choice_iff.mpr constructible_hasChoice)

end LO.FirstOrder.SetTheory
