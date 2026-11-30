module

public import Foundation.FirstOrder.SetTheory.ConstructibleRowSchemaMatrixComparison
public import Foundation.FirstOrder.SetTheory.ConstructibleGuardedConsistencyConclusion

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The replay works for all schema codes recognized in a model of ZF,
including ones not obtained by quoting an external formula. -/
theorem nativeGuardedSchemaMatrices (V : Type*) [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] : NativeGuardedSchemaMatrices V := by
  intro repl p k hp
  dsimp only []
  intro hk
  exact RankTaggedSchema.guarded_matrix repl hp hk

theorem zf_proves_constructibleOpenSchemaProofs : 𝗭𝗙 ⊢ constructibleOpenSchemaProofs := by
  apply provable_of_models.{0} 𝗭𝗙
  intro V _ _ _
  letI : V ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (V ⊧ₘ* 𝗭𝗙))
  exact models_constructibleOpenSchemaProofs_iff_guarded.mpr (nativeGuardedSchemaMatrices V)

theorem zf_proves_constructibleSchemaTranslations : 𝗭𝗙 ⊢ constructibleSchemaTranslations := by
  apply provable_of_models.{0} 𝗭𝗙
  intro V _ _ _
  letI : V ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (V ⊧ₘ* 𝗭𝗙))
  exact models_constructibleSchemaTranslations_iff_open.mpr
    (models_constructibleOpenSchemaProofs_iff_guarded.mpr (nativeGuardedSchemaMatrices V))

/-- The internal relative consistency of Choice: ZF itself proves the
implication between the two consistency sentences. There is no Choice,
consistency, or standardness assumption on this theorem. -/
theorem zf_proves_choiceConsistencyImplication : 𝗭𝗙 ⊢ setZFConsistency ➝ setZFCConsistency :=
  zf_proves_choiceConsistency_of_openSchemaProofs ⨀ zf_proves_constructibleOpenSchemaProofs

/-- The converse is simpler: every ZF proof is already a ZFC proof. -/
theorem zf_proves_zfConsistency_iff_zfcConsistency : 𝗭𝗙 ⊢ setZFConsistency ⭤ setZFCConsistency := by
  apply provable_of_models.{0} 𝗭𝗙
  intro V _ _ _
  letI : V ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (V ⊧ₘ* 𝗭𝗙))
  apply (Semantics.models_iff ..).mpr
  exact ⟨(Semantics.Imp.models_imply ..).mp (models_of_provable
    (inferInstanceAs (V ⊧ₘ* 𝗭𝗙)) zf_proves_choiceConsistencyImplication),
    models_setZFConsistency_of_models_setZFCConsistency⟩

end LO.FirstOrder.SetTheory
