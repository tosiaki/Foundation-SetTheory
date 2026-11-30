module

public import Foundation.FirstOrder.SetTheory.ConstructibleWellOrderChoice
public import Foundation.FirstOrder.SetTheory.InternalSetNativeModelConsistency

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A single sentence for a specified finite external list of sentences.
Every native subtheory of the listed codes must be natively consistent. -/
def setFiniteFragmentConsistency (S : List (Sentence ℒₛₑₜ)) : Sentence ℒₛₑₜ := f“∀ T,
  (∀ p ∈ T, !(IsInternalSetSentenceCodeFromList.dfn S) p) → !InternalSetTaitConsistent.dfn T”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

@[simp] theorem models_setFiniteFragmentConsistency_iff (S : List (Sentence ℒₛₑₜ)) :
    V ⊧ₘ setFiniteFragmentConsistency S ↔
      ∀ T : V, (∀ p ∈ T, IsInternalSetSentenceCodeFromList S p) → InternalSetTaitConsistent T := by
  simp [setFiniteFragmentConsistency, models_iff]

/-- One nonempty constructible stage simultaneously models a given finite
list of ZFC theorems. No choice axiom is needed in the ambient model. -/
theorem exists_constructibleHierarchy_models_finite_zfc_theorems
    (S : List (Sentence ℒₛₑₜ)) (hS : ∀ σ ∈ S, 𝗭𝗙𝗖 ⊢ σ) :
    ∃ δ : V, IsLimitOrdinal δ ∧ IsNonempty (constructibleHierarchy δ) ∧
      ∀ σ ∈ S, internalSetSatisfies (constructibleHierarchy δ) (SetSyntaxQuotation.quoteSetSentence σ) := by
  let req : Sentence ℒₛₑₜ → FormulaReflectionRequest := fun σ ↦ ⟨0, σ⟩
  obtain ⟨δ, hδ, h0, _, hR⟩ :=
    exists_constructibleHierarchy_reflecting_formula_family_limit (S.map req) (∅ : V)
      IsOrdinal.zero (fun _ hx ↦ (not_mem_empty hx).elim)
  refine ⟨δ, hδ, ⟨0, ordinal_subset_constructibleHierarchy hδ.1 _ h0⟩, ?_⟩
  intro σ hσ
  apply (internalSetSatisfies_quoteSetSentence_iff _ _).mpr
  apply (hR (req σ) (List.mem_map.mpr ⟨σ, hσ, rfl⟩) ![] (fun i ↦ Fin.elim0 i)).mpr
  exact (constructible_modelsSentence_iff σ).mp (models_of_provable constructible_modelsZFC (hS σ hσ))

/-- Each externally given finite list has its own ZF proof of native
consistency. Soundness excludes arbitrary internally finite Tait refutations;
this theorem does not quantify internally over lists of ZFC theorems. -/
theorem zf_proves_finiteFragmentConsistency_of_zfc_theorems
    (S : List (Sentence ℒₛₑₜ)) (hS : ∀ σ ∈ S, 𝗭𝗙𝗖 ⊢ σ) :
    𝗭𝗙 ⊢ setFiniteFragmentConsistency S := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  apply (models_setFiniteFragmentConsistency_iff S).mpr
  obtain ⟨δ, _, hne, hModel⟩ := exists_constructibleHierarchy_models_finite_zfc_theorems (V := M) S hS
  intro T hT
  apply internalSetTaitConsistent_of_sentence_model hne
  intro p hp
  obtain ⟨σ, hσ, rfl⟩ := hT p hp
  exact hModel σ hσ

end LO.FirstOrder.SetTheory
