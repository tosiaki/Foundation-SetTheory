module

public import Foundation.FirstOrder.SetTheory.InternalSetSchemaEvaluation
public import Foundation.FirstOrder.SetTheory.InternalSetUnivClosureSemantics
public import Foundation.FirstOrder.SetTheory.InaccessibleRankModel

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Separation for the uniform native evaluator needs only closure
under subsets of members. The formula and its free-parameter graph may
be internally nonstandard. Ambient Separation uses their fixed uniform
evaluation predicate, never an externally indexed formula translation. -/
theorem internalSetEval_separationMatrix_of_subset_closed {A ε p : V}
    (hClosed : ∀ X ∈ A, ∀ Y : V, Y ⊆ X → Y ∈ A)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hε : ε ∈ A ^ (ω : V)) :
    InternalSetEval A (ω : V) ε ∅ (internalSetSeparationMatrix p) := by
  apply (internalSetEval_separationMatrix hp hε).mpr
  intro X hX
  let Y : V := sep X (InternalSetUnaryTruth A (ω : V) ε p)
    (internalSetUnaryTruth_parameter_definable A (ω : V) ε p)
  have hYX : Y ⊆ X := sep_subset
  refine ⟨Y,hClosed X hX Y hYX,?_⟩
  intro z _hz
  rw [show z ∈ Y ↔ z ∈ X ∧ InternalSetUnaryTruth A (ω : V) ε p z from mem_sep_iff]
  rfl

/-- Every ordinal rank stage has the native open separation matrix
property. Rank monotonicity supplies subset closure; no cardinal
regularity, strong-limit bound, or choice principle is needed. -/
theorem IsOrdinal.internalSetEval_separationMatrix_cumulativeHierarchy {κ ε p : V}
    (hκ : IsOrdinal κ) (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hε : ε ∈ cumulativeHierarchy κ ^ (ω : V)) :
    InternalSetEval (cumulativeHierarchy κ) (ω : V) ε ∅
      (internalSetSeparationMatrix p) :=
  internalSetEval_separationMatrix_of_subset_closed
    (fun _ hX _ hY ↦ hκ.mem_cumulativeHierarchy_of_subset hX hY) hp hε

/-- Every native separation axiom holds in any nonempty carrier closed
under subsets of its members, including internally nonstandard universal
closures and free-name supports. -/
theorem internalSetSatisfies_separationAxiom_of_subset_closed {A q : V}
    (hNonempty : IsNonempty A)
    (hClosed : ∀ X ∈ A, ∀ Y : V, Y ⊆ X → Y ∈ A)
    (hq : IsInternalSetSeparationAxiom q) : internalSetSatisfies A q := by
  obtain ⟨p,hp,hClosure⟩ := hq
  exact hClosure.satisfies_of_open_valid hNonempty
    (fun _ hε ↦ internalSetEval_separationMatrix_of_subset_closed hClosed hp hε)

/-- Native separation reflection already holds at every nonempty
ordinal rank stage; inaccessible cardinal hypotheses are unnecessary. -/
theorem IsOrdinal.internalSetSatisfies_cumulativeHierarchy_of_separationAxiom {κ q : V}
    (hκ : IsOrdinal κ) (hNonempty : IsNonempty (cumulativeHierarchy κ))
    (hq : IsInternalSetSeparationAxiom q) :
    internalSetSatisfies (cumulativeHierarchy κ) q :=
  internalSetSatisfies_separationAxiom_of_subset_closed hNonempty
    (fun _ hX _ hY ↦ hκ.mem_cumulativeHierarchy_of_subset hX hY) hq

/-- Nonzero limit stages are automatically nonempty, so their native
separation satisfaction needs no additional witness. -/
theorem IsLimitOrdinal.internalSetSatisfies_cumulativeHierarchy_of_separationAxiom {κ q : V}
    (hκ : IsLimitOrdinal κ) (hq : IsInternalSetSeparationAxiom q) :
    internalSetSatisfies (cumulativeHierarchy κ) q :=
  hκ.1.internalSetSatisfies_cumulativeHierarchy_of_separationAxiom
    hκ.nonempty_cumulativeHierarchy hq

/-- In particular every inaccessible stage satisfies every actual native
separation schema code, not just the quotations of external formulas. -/
theorem IsInaccessible.internalSetSatisfies_cumulativeHierarchy_of_separationAxiom {κ q : V}
    (hκ : IsInaccessible κ) (hq : IsInternalSetSeparationAxiom q) :
    internalSetSatisfies (cumulativeHierarchy κ) q :=
  hκ.isLimitOrdinal.internalSetSatisfies_cumulativeHierarchy_of_separationAxiom hq

end LO.FirstOrder.SetTheory
