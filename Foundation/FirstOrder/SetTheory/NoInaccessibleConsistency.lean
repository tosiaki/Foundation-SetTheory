module

public import Foundation.FirstOrder.SetTheory.LeastInaccessibleModel

@[expose] public section
namespace LO.FirstOrder.SetTheory

local instance consistencyElementStructure {V : Type*} [SetStructure V] (A : V) :
    SetStructure {x : V // x ∈ A} := submodel (fun x : V ↦ x ∈ A)

/-- If the ambient model already has no inaccessible, retain it. Otherwise
use its internally least inaccessible stage. The rank-model hypothesis
makes the base theory explicit, rather than transferring arbitrary axioms. -/
private theorem consistent_add_noInaccessible_of_rank_models
    (T : Theory ℒₛₑₜ) (V : Type*) [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] [V ⊧ₘ* T]
    (hRank : ∀ κ : V, IsInaccessible κ → (∀ η ∈ κ, ¬ IsInaccessible η) →
      setModelsTheory (cumulativeHierarchy κ) (T + NoInaccessibleCardinals)) :
    Entailment.Consistent (T + NoInaccessibleCardinals) := by
  classical
  by_cases hSome : ∃ κ : V, IsInaccessible κ
  · obtain ⟨κ₀, hκ₀⟩ := hSome
    obtain ⟨κ, _, hκ, hMin⟩ := exists_least_ordinal_of_exists
      (fun κ : V ↦ IsInaccessible κ) (by definability) ⟨κ₀, hκ₀.1.1.1, hκ₀⟩
    have hLeast : ∀ η ∈ κ, ¬ IsInaccessible η := by
      intro η hη hηI
      exact mem_irrefl η (hMin η hηI.1.1.1 hηI η hη)
    let M := {x : V // x ∈ cumulativeHierarchy κ}
    letI : Nonempty M := ⟨⟨∅, hκ.isLimitOrdinal.empty_mem_cumulativeHierarchy⟩⟩
    letI : M ⊧ₘ* (T + NoInaccessibleCardinals) :=
      (setModelsTheory_iff_subtype (cumulativeHierarchy κ)
        (T + NoInaccessibleCardinals)).mp (hRank κ hκ hLeast)
    exact consistent_of_model (T + NoInaccessibleCardinals) M
  · letI : V ⊧ₘ* (T + NoInaccessibleCardinals) :=
      ModelsTheory.add_iff.mpr ⟨inferInstance,
        models_NoInaccessibleCardinals_iff.mpr (fun κ hκ ↦ hSome ⟨κ, hκ⟩)⟩
    exact consistent_of_model (T + NoInaccessibleCardinals) V

/-- Completeness first gives an arbitrary equality-language model.
QuotNormalize replaces its equality relation by actual equality and equips
it with the repository's standard native SetStructure. -/
private theorem consistent_of_consistent_set_models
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

/-- Any native ZF model yields external consistency of ZF with no
inaccessible cardinals. No internal axiom of choice is assumed. -/
theorem consistent_zf_noInaccessible_of_model
    (V : Type*) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] :
    Entailment.Consistent ZermeloFraenkelNoInaccessible := by
  apply consistent_add_noInaccessible_of_rank_models 𝗭𝗙 V
  intro κ hκ hLeast
  exact setModelsZFNoInaccessible_of_least_inaccessible hκ hLeast

/-- A native ZFC model supplies the explicit ambient choice hypothesis
required by the least-stage ZFC model theorem. -/
theorem consistent_zfc_noInaccessible_of_model
    (V : Type*) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]
    [V ⊧ₘ* 𝗭𝗙] [V ⊧ₘ* 𝗭𝗙𝗖] :
    Entailment.Consistent ZermeloFraenkelChoiceNoInaccessible := by
  apply consistent_add_noInaccessible_of_rank_models 𝗭𝗙𝗖 V
  intro κ hκ hLeast
  have hAC : HasChoice V :=
    models_AC_iff.mp (models_of_subtheory (inferInstanceAs (V ⊧ₘ* 𝗭𝗙𝗖)))
  exact setModelsZFCNoInaccessible_of_least_inaccessible hκ hLeast hAC

/-- External relative consistency: the assertion that no inaccessible
cardinals exist requires no stronger consistency hypothesis than ZF.
This is not an internal arithmetized consistency statement. -/
theorem consistent_zf_noInaccessible (h : Entailment.Consistent 𝗭𝗙) :
    Entailment.Consistent ZermeloFraenkelNoInaccessible := by
  apply consistent_of_consistent_set_models h
  intro V _ _ hV
  letI : V ⊧ₘ* 𝗭 := models_of_subtheory hV
  exact consistent_zf_noInaccessible_of_model V

/-- The analogous external relative-consistency implication for ZFC. -/
theorem consistent_zfc_noInaccessible (h : Entailment.Consistent 𝗭𝗙𝗖) :
    Entailment.Consistent ZermeloFraenkelChoiceNoInaccessible := by
  apply consistent_of_consistent_set_models h
  intro V _ _ hV
  letI : V ⊧ₘ* 𝗭𝗙 := models_of_subtheory hV
  letI : V ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (V ⊧ₘ* 𝗭𝗙))
  exact consistent_zfc_noInaccessible_of_model V

end LO.FirstOrder.SetTheory

