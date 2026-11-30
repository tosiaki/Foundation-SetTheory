module

public import Foundation.FirstOrder.SetTheory.InternalGodelLocalEvaluation
public import Foundation.FirstOrder.SetTheory.GodelLocalClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The actual fixed finite-evaluation formula is absolute for every
transitive primitive-closed carrier containing the empty set. The carrier
need not be a model of ZF. -/
theorem evalInSet_internalGodelEvaluationFormula_iff_eval {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (w : Fin 4 → V) (hw : ∀ i, w i ∈ M)
    (hInputs : ∀ i ∈ w 2, (w 1) ‘ i ∈ M) :
    evalInSet M w Empty.elim internalGodelEvaluationFormula ↔
      Semiformula.Evalm V w Empty.elim internalGodelEvaluationFormula :=
  (evalInSet_internalGodelEvaluationFormula hTrans hM hEmpty w hw hInputs).trans
    (eval_internalGodelEvaluationFormula w Empty.elim).symm

/-- Finite native computations are locally correct at every limit L
stage, including L_omega. No whole omega-stage hull is assumed to belong
to the stage. -/
theorem evalInSet_internalGodelEvaluationFormula_constructibleHierarchy_limit
    {δ : V} (hδ : IsLimitOrdinal δ) (w : Fin 4 → V)
    (hw : ∀ i, w i ∈ constructibleHierarchy δ)
    (hInputs : ∀ i ∈ w 2, (w 1) ‘ i ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) w Empty.elim internalGodelEvaluationFormula ↔
      IsInternalGodelExpression (w 2) (w 3) ∧ w 0 = internalGodelEval (w 1) (w 3) := by
  obtain ⟨he,hc⟩ :=
    (evalInSet_godelLocalClosureSentence (constructibleHierarchy_isTransitive hδ.1)).mp
      (setModels_godelLocalClosureSentence_constructibleHierarchy_limit hδ)
  exact evalInSet_internalGodelEvaluationFormula
    (constructibleHierarchy_isTransitive hδ.1) hc he w hw hInputs

/-- Actual local evaluator correctness transfers to the canonical
collapse of an elementary subset of a transitive primitive-closed set. -/
theorem IsInternalSetElementarySubset.collapse_evalInSet_internalGodelEvaluationFormula
    {X A : V} (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A)
    (hEmpty : (∅ : V) ∈ A) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ A))
    (w : Fin 4 → V) (hw : ∀ i, w i ∈ setMembershipCollapse X)
    (hInputs : ∀ i ∈ w 2, (w 1) ‘ i ∈ setMembershipCollapse X) :
    evalInSet (setMembershipCollapse X) w Empty.elim internalGodelEvaluationFormula ↔
      IsInternalGodelExpression (w 2) (w 3) ∧ w 0 = internalGodelEval (w 1) (w 3) := by
  obtain ⟨he,hc⟩ := hX.collapse_godelClosed hA hEmpty hClosed
  exact evalInSet_internalGodelEvaluationFormula
    (setMembershipCollapse_isTransitive X) hc he w hw hInputs

/-- In particular, elementary collapses of arbitrary limit L stages
compute genuine native finite expressions correctly. This is finite
evaluation adequacy, not yet local hierarchy recognition or condensation. -/
theorem IsInternalSetElementarySubset.collapse_evalInSet_internalGodelEvaluationFormula_of_limit
    {X δ : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy δ))
    (hδ : IsLimitOrdinal δ) (w : Fin 4 → V)
    (hw : ∀ i, w i ∈ setMembershipCollapse X)
    (hInputs : ∀ i ∈ w 2, (w 1) ‘ i ∈ setMembershipCollapse X) :
    evalInSet (setMembershipCollapse X) w Empty.elim internalGodelEvaluationFormula ↔
      IsInternalGodelExpression (w 2) (w 3) ∧ w 0 = internalGodelEval (w 1) (w 3) := by
  obtain ⟨he,hc⟩ := hX.collapse_godelClosed_of_constructibleHierarchy_limit hδ
  exact evalInSet_internalGodelEvaluationFormula
    (setMembershipCollapse_isTransitive X) hc he w hw hInputs

end LO.FirstOrder.SetTheory

