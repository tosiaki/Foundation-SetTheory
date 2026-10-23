module

public import Foundation.FirstOrder.SetTheory.InternalSetExistentialTupleOpening
public import Foundation.FirstOrder.SetTheory.InternalSetInsertFunctionality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Eigenvariable shifting preserves the literal three-argument insertion
graph, shifting its three native terms and retaining every graph wrapper. -/
theorem internalSetSyntacticShift_insertGraph {z x y : V}
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y) :
    internalSetSyntacticShift (internalSetInsertGraph z x y) =
      internalSetInsertGraph (internalSetTermFreeShift z)
        (internalSetTermFreeShift x) (internalSetTermFreeShift y) := by
  have hBody := (isInternalSetFormula_quoteSetSemisentence (∅ : V) isInsert).closedGraphCall
    (m := 3) ![2,1,0]
  have hTerms : ∀ i : Fin 3, IsInternalSetTerm (ω : V) (0 : V) (![y,x,z] i) := by
    intro i
    exact Fin.cases hy (fun j ↦ Fin.cases hx
      (fun k ↦ Fin.cases hz (fun l ↦ Fin.elim0 l) k) j) i
  have hTuple : (fun i : Fin 3 ↦ internalSetTermFreeShift (![y,x,z] i)) =
      ![internalSetTermFreeShift y,internalSetTermFreeShift x,internalSetTermFreeShift z] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl
      (fun k ↦ Fin.cases rfl (fun l ↦ Fin.elim0 l) k) j) i
  unfold internalSetInsertGraph
  rw [internalSetSyntacticShift_subst_quote ![y,x,z] hBody hTerms,hTuple]

end LO.FirstOrder.SetTheory
