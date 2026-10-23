module

public import Foundation.FirstOrder.SetTheory.InternalSetEvaluationContext
public import Foundation.FirstOrder.SetTheory.InternalSetTaitProofs
public import Foundation.FirstOrder.SetTheory.InaccessibleRankModel
public import Foundation.FirstOrder.SetTheory.SetTheorySecondIncompleteness

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A native sentence ignores every raw free-assignment graph, not
merely the externally standard assignments. Its grammar, rather than
a quotation or a standardness hypothesis, makes the source support empty. -/
theorem internalSetOpenEval_iff_satisfies_of_sentence {A ε p : V}
    (hp : IsInternalSetSentence p) :
    InternalSetOpenEval A ε p ↔ internalSetSatisfies A p := by
  exact (internalSetEval_mono_free hp (empty_subset (ω : V))
    (IsInternalAssignment.empty A) (by intro i hi; exact (not_mem_empty hi).elim)).symm

/-- Sentence-model satisfaction supplies precisely the omega-assignment
semantics used by native Tait soundness. -/
theorem internalSetModelsTheory.openModelsTheory {A T : V}
    (h : internalSetModelsTheory A T) : InternalSetOpenModelsTheory A T := by
  intro p hp ε _hε
  exact (internalSetOpenEval_iff_satisfies_of_sentence (h p hp).sentence).mpr (h p hp)

/-- Uniform satisfaction of all native sentence axioms in a nonempty
native set excludes every internally finite empty-sequent proof. -/
theorem internalSetTaitConsistent_of_sentence_model {A T : V}
    (hA : IsNonempty A) (hT : internalSetModelsTheory A T) :
    InternalSetTaitConsistent T :=
  internalSetTaitConsistent_of_model hA hT.openModelsTheory

/-- Fixed-axiom recognition is exactly a finite family of quotations,
so the existing rank-stage theorem applies to every recognized fixed
axiom. This argument is deliberately not used for native schema codes. -/
theorem IsInaccessible.internalSetSatisfies_fixedZFAxiom {κ q : V}
    (hκ : IsInaccessible κ) (hq : IsInternalSetFixedZFAxiom q) :
    internalSetSatisfies (cumulativeHierarchy κ) q := by
  obtain ⟨σ,hσ,rfl⟩ := hq
  exact hκ.internalSetSatisfies_cumulativeHierarchy_of_mem_ZF
    (setFixedZFAxioms_subset_zf σ hσ)

/-- The finite ZFC core additionally uses explicit ambient choice. -/
theorem IsInaccessible.internalSetSatisfies_fixedZFCAxiom {κ q : V}
    (hκ : IsInaccessible κ) (hAC : HasChoice V) (hq : IsInternalSetFixedZFCAxiom q) :
    internalSetSatisfies (cumulativeHierarchy κ) q := by
  obtain ⟨σ,hσ,rfl⟩ := hq
  exact hκ.internalSetSatisfies_cumulativeHierarchy_of_mem_ZFC hAC
    (setFixedZFCAxioms_subset_zfc σ hσ)

/-- The recognizer decomposition retains both full native schemas,
including internally nonstandard matrix and universal-closure codes. -/
theorem internalSetModelsZF_of_axiom_satisfaction {A : V}
    (hFixed : ∀ q, IsInternalSetFixedZFAxiom q → internalSetSatisfies A q)
    (hSep : ∀ q, IsInternalSetSeparationAxiom q → internalSetSatisfies A q)
    (hRep : ∀ q, IsInternalSetReplacementAxiom q → internalSetSatisfies A q) :
    internalSetModelsTheory A (internalSetZFAxioms : V) := by
  intro q hq
  rcases mem_internalSetZFAxioms.mp hq with hq | hq | hq
  · exact hFixed q hq
  · exact hSep q hq
  · exact hRep q hq

theorem internalSetModelsZFC_of_axiom_satisfaction {A : V}
    (hFixed : ∀ q, IsInternalSetFixedZFCAxiom q → internalSetSatisfies A q)
    (hSep : ∀ q, IsInternalSetSeparationAxiom q → internalSetSatisfies A q)
    (hRep : ∀ q, IsInternalSetReplacementAxiom q → internalSetSatisfies A q) :
    internalSetModelsTheory A (internalSetZFCAxioms : V) := by
  intro q hq
  rcases mem_internalSetZFCAxioms.mp hq with hq | hq | hq
  · exact hFixed q hq
  · exact hSep q hq
  · exact hRep q hq

/-- Only the two genuine native-schema reflection obligations remain
as callbacks. Fixed external schema satisfaction is not substituted for
these stronger uniform native-code hypotheses. -/
theorem IsInaccessible.internalSetModelsZF_of_nativeSchemas {κ : V}
    (hκ : IsInaccessible κ)
    (hSep : ∀ q, IsInternalSetSeparationAxiom q →
      internalSetSatisfies (cumulativeHierarchy κ) q)
    (hRep : ∀ q, IsInternalSetReplacementAxiom q →
      internalSetSatisfies (cumulativeHierarchy κ) q) :
    internalSetModelsTheory (cumulativeHierarchy κ) (internalSetZFAxioms : V) :=
  internalSetModelsZF_of_axiom_satisfaction
    (fun _ hq ↦ hκ.internalSetSatisfies_fixedZFAxiom hq) hSep hRep

theorem IsInaccessible.internalSetModelsZFC_of_nativeSchemas {κ : V}
    (hκ : IsInaccessible κ) (hAC : HasChoice V)
    (hSep : ∀ q, IsInternalSetSeparationAxiom q →
      internalSetSatisfies (cumulativeHierarchy κ) q)
    (hRep : ∀ q, IsInternalSetReplacementAxiom q →
      internalSetSatisfies (cumulativeHierarchy κ) q) :
    internalSetModelsTheory (cumulativeHierarchy κ) (internalSetZFCAxioms : V) :=
  internalSetModelsZFC_of_axiom_satisfaction
    (fun _ hq ↦ hκ.internalSetSatisfies_fixedZFCAxiom hAC hq) hSep hRep

theorem IsInaccessible.internalSetTaitConsistentZF_of_nativeSchemas {κ : V}
    (hκ : IsInaccessible κ)
    (hSep : ∀ q, IsInternalSetSeparationAxiom q →
      internalSetSatisfies (cumulativeHierarchy κ) q)
    (hRep : ∀ q, IsInternalSetReplacementAxiom q →
      internalSetSatisfies (cumulativeHierarchy κ) q) :
    InternalSetTaitConsistent (internalSetZFAxioms : V) :=
  internalSetTaitConsistent_of_sentence_model hκ.isLimitOrdinal.nonempty_cumulativeHierarchy
    (hκ.internalSetModelsZF_of_nativeSchemas hSep hRep)

theorem IsInaccessible.internalSetTaitConsistentZFC_of_nativeSchemas {κ : V}
    (hκ : IsInaccessible κ) (hAC : HasChoice V)
    (hSep : ∀ q, IsInternalSetSeparationAxiom q →
      internalSetSatisfies (cumulativeHierarchy κ) q)
    (hRep : ∀ q, IsInternalSetReplacementAxiom q →
      internalSetSatisfies (cumulativeHierarchy κ) q) :
    InternalSetTaitConsistent (internalSetZFCAxioms : V) :=
  internalSetTaitConsistent_of_sentence_model hκ.isLimitOrdinal.nonempty_cumulativeHierarchy
    (hκ.internalSetModelsZFC_of_nativeSchemas hAC hSep hRep)

end LO.FirstOrder.SetTheory

namespace LO.FirstOrder.SetTheory

/-- A uniform native sentence-model callback, in every model of T,
is enough for an actual T-proof of the original base consistency
sentence. The callback must cover the whole native axiom set. -/
theorem setZFConsistency_provable_of_nativeModels {T : Theory ℒₛₑₜ} [𝗭𝗙 ⪯ T]
    (hModels : ∀ (M : Type) [SetStructure M] [Nonempty M]
      [M ⊧ₘ* 𝗭] [M ⊧ₘ* 𝗭𝗙] [M ⊧ₘ* T],
      ∃ A : M, IsNonempty A ∧ internalSetModelsTheory A (internalSetZFAxioms : M)) :
    T ⊢ setZFConsistency := by
  letI : 𝗘𝗤 ⪯ T := Entailment.WeakerThan.trans
    (inferInstanceAs (𝗘𝗤 ⪯ 𝗭𝗙)) (inferInstanceAs (𝗭𝗙 ⪯ T))
  apply provable_of_models.{0} T
  intro M _ _ hM
  letI : M ⊧ₘ* 𝗭𝗙 := models_of_subtheory hM
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  obtain ⟨A,hA,hModel⟩ := hModels M
  have hCon : M ⊧ₘ setZFConsistency := models_setZFConsistency_iff.mpr
    (internalSetTaitConsistent_of_sentence_model hA hModel)
  simpa only [Semantics.models_iff] using hCon

theorem setZFCConsistency_provable_of_nativeModels {T : Theory ℒₛₑₜ} [𝗭𝗙 ⪯ T]
    (hModels : ∀ (M : Type) [SetStructure M] [Nonempty M]
      [M ⊧ₘ* 𝗭] [M ⊧ₘ* 𝗭𝗙] [M ⊧ₘ* T],
      ∃ A : M, IsNonempty A ∧ internalSetModelsTheory A (internalSetZFCAxioms : M)) :
    T ⊢ setZFCConsistency := by
  letI : 𝗘𝗤 ⪯ T := Entailment.WeakerThan.trans
    (inferInstanceAs (𝗘𝗤 ⪯ 𝗭𝗙)) (inferInstanceAs (𝗭𝗙 ⪯ T))
  apply provable_of_models.{0} T
  intro M _ _ hM
  letI : M ⊧ₘ* 𝗭𝗙 := models_of_subtheory hM
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  obtain ⟨A,hA,hModel⟩ := hModels M
  have hCon : M ⊧ₘ setZFCConsistency := models_setZFCConsistency_iff.mpr
    (internalSetTaitConsistent_of_sentence_model hA hModel)
  simpa only [Semantics.models_iff] using hCon

/-- Native model reflection is the explicit remaining hypothesis.
The second-incompleteness obstruction itself is already concrete. -/
theorem zf_inaccessible_relative_consistency_unprovable_of_nativeModels
    [Entailment.Consistent ZermeloFraenkelInaccessible]
    (hModels : ∀ (M : Type) [SetStructure M] [Nonempty M]
      [M ⊧ₘ* 𝗭] [M ⊧ₘ* 𝗭𝗙] [M ⊧ₘ* ZermeloFraenkelInaccessible],
      ∃ A : M, IsNonempty A ∧ internalSetModelsTheory A (internalSetZFAxioms : M)) :
    𝗭𝗙 ⊬ setZFConsistency ➝ setZFIConsistency :=
  zf_inaccessible_relative_consistency_unprovable_of_reflection
    (setZFConsistency_provable_of_nativeModels hModels)

theorem zfc_inaccessible_relative_consistency_unprovable_of_nativeModels
    [Entailment.Consistent ZermeloFraenkelChoiceInaccessible]
    (hModels : ∀ (M : Type) [SetStructure M] [Nonempty M]
      [M ⊧ₘ* 𝗭] [M ⊧ₘ* 𝗭𝗙] [M ⊧ₘ* ZermeloFraenkelChoiceInaccessible],
      ∃ A : M, IsNonempty A ∧ internalSetModelsTheory A (internalSetZFCAxioms : M)) :
    𝗭𝗙𝗖 ⊬ setZFCConsistency ➝ setZFCIConsistency :=
  zfc_inaccessible_relative_consistency_unprovable_of_reflection
    (setZFCConsistency_provable_of_nativeModels hModels)

end LO.FirstOrder.SetTheory
