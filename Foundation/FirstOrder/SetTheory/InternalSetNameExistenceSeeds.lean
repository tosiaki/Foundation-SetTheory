module

public import Foundation.FirstOrder.SetTheory.InternalSetInsertName
public import Foundation.FirstOrder.SetTheory.InternalSetZFProofQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- One fixed closed adjunction theorem. The formula-call wrappers on
isInsert are retained literally, not normalized to a direct membership
graph or a semantically equivalent bound substitution. -/
def setAdjunctionExistenceSentence : Sentence ℒₛₑₜ :=
  f“∀ x y, ∃ z, !isInsert z x y”

/-- The empty-name existence seed is the actual empty-set axiom. -/
theorem zf_provable_emptyName_exists : 𝗭𝗙 ⊢ (∃⁰ isEmpty) := by
  change 𝗭𝗙 ⊢ Axiom.empty
  exact Entailment.by_axm _ ZermeloFraenkel.axiom_of_empty_set

/-- Completeness is used only to obtain this one fixed external theorem
from the ordinary ZF insertion construction. Its conclusion is a proof,
not merely truth of its native code in an HF carrier. -/
theorem zf_provable_adjunctionExistenceSentence : 𝗭𝗙 ⊢ setAdjunctionExistenceSentence := by
  apply provable_of_models.{0} 𝗭𝗙 setAdjunctionExistenceSentence
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [setAdjunctionExistenceSentence,models_iff]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The fixed adjunction seed uses the exact graph-call AST. Inside its
three outer binders the assignment is z,y,x, hence the vector 0,2,1. -/
theorem quote_setAdjunctionExistenceSentence :
    SetSyntaxQuotation.quoteSetSentence (V := V) setAdjunctionExistenceSentence =
      internalSetAll (internalSetAll (internalSetExs
        (internalSetClosedGraphCall (n := 3) (m := 3) ![0,2,1]
          (SetSyntaxQuotation.quoteSetSemisentence isInsert)))) := by
  exact congrArg (fun p : V ↦ internalSetAll (internalSetAll (internalSetExs p)))
    (internalSetClosedGraphCall_quote (V := V) (![(0 : Fin 3),2,1]) isInsert).symm

/-- A real native finite ZF derivation of the empty-name existential.
No assertion about arbitrary native child-name formulas is implicit. -/
theorem internalSetZFProvable_emptyName_exists :
    InternalSetZFProvable (internalSetExs (internalSetEmptyName : V)) := by
  exact internalSetZFProvable_of_provable zf_provable_emptyName_exists

/-- A real native finite ZF derivation of the fixed adjunction seed,
including its literal graph-call wrappers. Only this fixed closed
external theorem is quoted; native child codes are not enumerated. -/
theorem internalSetZFProvable_adjunction_exists :
    InternalSetZFProvable (internalSetAll (internalSetAll (internalSetExs
      (internalSetClosedGraphCall (n := 3) (m := 3) ![0,2,1]
        (SetSyntaxQuotation.quoteSetSemisentence (V := V) isInsert))))) := by
  rw [← quote_setAdjunctionExistenceSentence]
  exact internalSetZFProvable_of_provable zf_provable_adjunctionExistenceSentence

end LO.FirstOrder.SetTheory
