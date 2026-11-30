module

public import Foundation.FirstOrder.SetTheory.ConstructibleChoice
public import Foundation.FirstOrder.Completeness.Completeness

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A uniform construction from native equality-normalized set models
transfers external consistency. Quotient normalization is essential:
completeness initially supplies a model with a language equality relation.
This theorem does not construct an internal arithmetized Con sentence. -/
theorem consistent_of_native_set_model_transfer
    {T U : Theory ℒₛₑₜ} [𝗘𝗤 ⪯ T] (hT : Entailment.Consistent T)
    (hModels : ∀ (V : Type) [SetStructure V] [Nonempty V] [V ⊧ₘ* T],
      Entailment.Consistent U) : Entailment.Consistent U := by
  let sat := satisfiable_of_consistent' hT
  let M := ModelOfSat sat
  have hM : M ⊧ₘ* T := ModelOfSat.models sat
  letI : M ⊧ₘ* (𝗘𝗤 : Theory ℒₛₑₜ) := models_of_subtheory hM
  let N := QuotNormalize M
  letI : N ⊧ₘ* T :=
    (inferInstanceAs (N ≡ₑ[ℒₛₑₜ] M)).modelsTheory.mpr hM
  exact hModels N

/-- A constructible ZFC class model supplies external consistency of ZFC.
Its model hypothesis is explicit and is not an assumption of ambient AC. -/
theorem consistent_zfc_of_constructible_modelsZFC
    (V : Type*) [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
    (hL : (Constructible V) ⊧ₘ* 𝗭𝗙𝗖) : Entailment.Consistent 𝗭𝗙𝗖 := by
  letI := hL
  exact consistent_of_model 𝗭𝗙𝗖 (Constructible V)

/-- The remaining canonical-stage-wellorder construction suffices for
external ZFC consistency from any native ZF model. -/
theorem consistent_zfc_of_model_of_constructibleStageWellOrders
    (V : Type*) [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
    (hStages : HasConstructibleStageWellOrders V) : Entailment.Consistent 𝗭𝗙𝗖 :=
  consistent_zfc_of_constructible_modelsZFC V
    (constructible_modelsZFC_of_constructibleStageWellOrders hStages)

/-- Conditional external relative consistency, uniformly over all native
ZF models. The hypothesis must be supplied for every model obtained from
completeness, not just for a single chosen ambient universe. -/
theorem consistent_zfc_of_consistent_zf_of_constructibleModelsZFC
    (hZF : Entailment.Consistent 𝗭𝗙)
    (hL : ∀ (V : Type) [SetStructure V] [Nonempty V]
      [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙], (Constructible V) ⊧ₘ* 𝗭𝗙𝗖) :
    Entailment.Consistent 𝗭𝗙𝗖 := by
  apply consistent_of_native_set_model_transfer hZF
  intro V _ _ hV
  letI : V ⊧ₘ* 𝗭 := models_of_subtheory hV
  exact consistent_zfc_of_constructible_modelsZFC V (hL V)

/-- Conditional external Con(ZF) implies Con(ZFC), with the precise
stage-wellorder obligation left explicit. This is not a claim that ZF
proves an internal consistency implication without a formalization. -/
theorem consistent_zfc_of_consistent_zf_of_constructibleStageWellOrders
    (hZF : Entailment.Consistent 𝗭𝗙)
    (hStages : ∀ (V : Type) [SetStructure V] [Nonempty V]
      [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙], HasConstructibleStageWellOrders V) :
    Entailment.Consistent 𝗭𝗙𝗖 := by
  apply consistent_zfc_of_consistent_zf_of_constructibleModelsZFC hZF
  intro V _ _ _ _
  exact constructible_modelsZFC_of_constructibleStageWellOrders (hStages V)

end LO.FirstOrder.SetTheory
