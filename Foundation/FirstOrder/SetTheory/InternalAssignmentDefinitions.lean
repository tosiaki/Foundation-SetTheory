module

public import Foundation.FirstOrder.SetTheory.InternalAssignmentQuotation
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionBasicDefinitions
public import Foundation.FirstOrder.SetTheory.SetCodeNames

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Name a finite tuple graph whose entries are closed set constructions.
The carrier is itself formula-named; no constants or numeric syntax
encodings are introduced. Recursion is only on this fixed finite tuple. -/
def quoteInternalAssignment.dfn (carrier : Semisentence ℒₛₑₜ 1) :
    {n : ℕ} → (Fin n → SetCodeExpr) → Semisentence ℒₛₑₜ 1
  | 0, _ => isEmpty
  | n + 1, e => f“v.
      v = !assignmentPrepend.dfn (!carrier) (!((SetCodeExpr.nat n).name))
        (!((e 0).name)) (!(quoteInternalAssignment.dfn carrier (fun i : Fin n ↦ e i.succ)))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- One fixed formula names the actual native finite assignment graph,
uniformly in every model in which the carrier formula names A. -/
instance quoteInternalAssignment.defined (A : V) (carrier : Semisentence ℒₛₑₜ 1)
    [ℒₛₑₜ-function₀[V] A via carrier] {n : ℕ} (e : Fin n → SetCodeExpr) :
    ℒₛₑₜ-function₀[V] (quoteInternalAssignment A (fun i ↦ (e i).value))
      via quoteInternalAssignment.dfn carrier e := by
  induction n with
  | zero =>
    exact ⟨fun v ↦ by simp [quoteInternalAssignment.dfn, isEmpty_iff_eq_empty]⟩
  | succ n ih =>
    refine ⟨fun v ↦ ?_⟩
    letI := ih (fun i : Fin n ↦ e i.succ)
    simp [quoteInternalAssignment.dfn, quoteInternalAssignment]

end LO.FirstOrder.SetTheory
