module

public import Foundation.FirstOrder.SetTheory.BooleanCompletion

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Every member of A lies below some member of D. The two sets need
not be antichains, and zero is allowed in a refinement. -/
def IsBooleanRefinement (A D B m c z : V) : Prop :=
  A ⊆ B ∧ D ⊆ B ∧ ∀ a ∈ A, ∃ d ∈ D, ⟨a, d⟩ₖ ∈ booleanOrder B m c z

def IsDenseBooleanSubset (D B m c z : V) : Prop :=
  D ⊆ B ∧ z ∉ D ∧ ∀ b ∈ B, b ≠ z → ∃ d ∈ D, ⟨d, b⟩ₖ ∈ booleanOrder B m c z

/-- Open in the forcing order: closed downwards among nonzero elements. -/
def IsOpenDenseBooleanSubset (D B m c z : V) : Prop :=
  IsDenseBooleanSubset D B m c z ∧ ∀ d ∈ D, ∀ b ∈ B, b ≠ z →
    ⟨b, d⟩ₖ ∈ booleanOrder B m c z → b ∈ D

instance IsBooleanRefinement.definable : Language.DefinableRel₆ ℒₛₑₜ (IsBooleanRefinement (V := V)) := by
  unfold IsBooleanRefinement booleanOrder booleanDifference
  definability
instance IsDenseBooleanSubset.definable : ℒₛₑₜ-relation₅[V] IsDenseBooleanSubset := by
  unfold IsDenseBooleanSubset booleanOrder booleanDifference
  definability
instance IsOpenDenseBooleanSubset.definable : ℒₛₑₜ-relation₅[V] IsOpenDenseBooleanSubset := by
  unfold IsOpenDenseBooleanSubset IsDenseBooleanSubset booleanOrder booleanDifference
  definability

theorem IsBooleanAlgebraOn.refinement_refl {B j m c z o A : V}
    (h : IsBooleanAlgebraOn B j m c z o) (hA : A ⊆ B) : IsBooleanRefinement A A B m c z :=
  ⟨hA, hA, fun a ha ↦ ⟨a, ha, h.order_refl (hA a ha)⟩⟩

theorem IsBooleanAlgebraOn.refinement_trans {B j m c z o A D E : V}
    (h : IsBooleanAlgebraOn B j m c z o)
    (hAD : IsBooleanRefinement A D B m c z) (hDE : IsBooleanRefinement D E B m c z) :
    IsBooleanRefinement A E B m c z := by
  refine ⟨hAD.1, hDE.2.1, ?_⟩
  intro a ha
  obtain ⟨d, hd, had⟩ := hAD.2.2 a ha
  obtain ⟨e, he, hde⟩ := hDE.2.2 d hd
  exact ⟨e, he, h.order_trans (hAD.1 a ha) (hAD.2.1 d hd) (hDE.2.1 e he) had hde⟩

end LO.FirstOrder.SetTheory
