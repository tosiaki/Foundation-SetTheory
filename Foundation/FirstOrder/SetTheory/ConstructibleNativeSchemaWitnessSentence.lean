module

public import Foundation.FirstOrder.SetTheory.ConstructibleNativeSchemaWitnesses
public import Foundation.FirstOrder.SetTheory.InternalSetEvaluationDefinitions
public import Foundation.FirstOrder.SetTheory.LevyConstructibleHierarchy
public import Foundation.FirstOrder.SetTheory.InternalSetZFProofQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Single object-language predicate stating both one-step witness
properties for carriers A (source) and B (target). The code p and the
possibly internally nonstandard parameter sequence E are quantified. -/
def nativeSchemaStageWitnesses.dfn : Semisentence ℒₛₑₜ 2 := f“A B.
  (∀ X ∈ A, ∀ p, ∀ E ∈ !function.dfn A (!isω),
    !IsInternalSetFormula.dfn (!isω) (!((SetCodeExpr.nat 1).name)) p →
      ∃ Y ∈ B, ∀ z, z ∈ Y ↔ (z ∈ X ∧
        !assignmentPrepend.dfn A (!isEmpty) z (!isEmpty) ∈
          !internalSetTruthAssignments.dfn A (!isω) E p)) ∧
  (∀ X ∈ A, ∀ p, ∀ E ∈ !function.dfn A (!isω),
    !IsInternalSetFormula.dfn (!isω) (!((SetCodeExpr.nat 2).name)) p →
      ∃ Y ∈ B, ∀ y, y ∈ Y ↔ (y ∈ A ∧ ∃ x ∈ X,
        !assignmentPrepend.dfn A (!((SetCodeExpr.nat 1).name)) x
          (!assignmentPrepend.dfn A (!isEmpty) y (!isEmpty)) ∈
          !internalSetTruthAssignments.dfn A (!isω) E p))”

/-- One sentence packages the two properties uniformly over all
constructible stages and all native codes. It does not assert reflection
between the proper class L and a set carrier. -/
def constructibleNativeSchemaWitnessSentence : Sentence ℒₛₑₜ := f“
  ∀ α A B, !constructibleHierarchyFormula A α → !constructibleHierarchyFormula B (!succ.dfn α) →
    !nativeSchemaStageWitnesses.dfn A B”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def NativeSchemaStageWitnesses (A B : V) : Prop :=
  (∀ X ∈ A, ∀ p, ∀ ε ∈ A ^ (ω : V), IsInternalSetFormula (ω : V) (1 : V) p →
    ∃ Y ∈ B, ∀ z : V, z ∈ Y ↔ z ∈ X ∧ InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![z]) p) ∧
  (∀ X ∈ A, ∀ p, ∀ ε ∈ A ^ (ω : V), IsInternalSetFormula (ω : V) (2 : V) p →
    ∃ Y ∈ B, ∀ y : V, y ∈ Y ↔ y ∈ A ∧ ∃ x ∈ X,
      InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![x,y]) p)

instance nativeSchemaStageWitnesses.defined :
    ℒₛₑₜ-relation[V] NativeSchemaStageWitnesses via nativeSchemaStageWitnesses.dfn := by
  refine ⟨fun e ↦ ?_⟩
  simp only [NativeSchemaStageWitnesses,InternalSetEval]
  simp [nativeSchemaStageWitnesses.dfn,quoteInternalAssignment,show (0 : V) = ∅ from rfl]

private instance stageGraph.defined :
    Defined (fun e : Fin 2 → V ↦ IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1))
      constructibleHierarchyFormula :=
  ⟨fun e ↦ eval_constructibleHierarchyFormula e Empty.elim⟩

theorem zf_proves_constructibleNativeSchemaWitnessSentence :
    𝗭𝗙 ⊢ constructibleNativeSchemaWitnessSentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [constructibleNativeSchemaWitnessSentence,models_iff]
  intro α A B hα rfl _ rfl
  exact ⟨fun _ hX _ _ hε hp ↦ exists_constructibleHierarchy_succ_native_separation hα hX hp hε,
    fun _ hX _ _ hε hp ↦ exists_constructibleHierarchy_succ_native_range hα hX hp hε⟩

theorem nativeZFProvable_constructibleNativeSchemaWitnessSentence :
    InternalSetZFProvable (SetSyntaxQuotation.quoteSetSentence (V := V) constructibleNativeSchemaWitnessSentence) :=
  internalSetZFProvable_of_provable zf_proves_constructibleNativeSchemaWitnessSentence

end LO.FirstOrder.SetTheory
