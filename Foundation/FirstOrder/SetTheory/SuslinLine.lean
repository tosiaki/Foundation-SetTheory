module

public import Foundation.FirstOrder.SetTheory.OrderTopology

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def IsOrderOpenInterval (R X U : V) : Prop :=
  IsNonempty U ∧ ∃ a ∈ X, ∃ b ∈ X, U = orderOpenInterval R X a b

instance IsOrderOpenInterval.definable : ℒₛₑₜ-relation₃[V] IsOrderOpenInterval := by
  unfold IsOrderOpenInterval
  definability

/-- Every pairwise disjoint family of nonempty open intervals is countable. -/
def HasCountableIntervalCondition (R X : V) : Prop :=
  ∀ F, (∀ U ∈ F, IsOrderOpenInterval R X U) →
    (∀ U ∈ F, ∀ W ∈ F, U ≠ W → U ∩ W = ∅) → F ≤# (ω : V)

instance HasCountableIntervalCondition.definable : ℒₛₑₜ-relation[V] HasCountableIntervalCondition := by
  unfold HasCountableIntervalCondition
  definability

/-- The dense-order, interval-ccc, nonseparable convention for Suslin lines.
Neither Dedekind completeness nor absence of endpoints is imposed. Density
of a subset is expressed by meeting every between-points interval. -/
def IsSuslinLine (R X : V) : Prop :=
  IsDenselyOrderedOn R X ∧ HasCountableIntervalCondition R X ∧
    ∀ D, D ≤# (ω : V) → ¬ IsOrderDenseSubset R X D

instance IsSuslinLine.definable : ℒₛₑₜ-relation[V] IsSuslinLine := by
  unfold IsSuslinLine
  definability

theorem IsSuslinLine.no_countable_topologically_dense_subset {R X D : V}
    (h : IsSuslinLine R X) (hD : D ≤# (ω : V)) : ¬ IsDense (orderSpace R X) D :=
  fun hd ↦ h.2.2 D hD (hd.orderDenseSubset h.1)

theorem IsSuslinLine.orderSpace_isTopologicalSpace {R X : V} (_h : IsSuslinLine R X) :
    IsTopologicalSpace (orderSpace R X) := SetTheory.orderSpace_isTopologicalSpace R X

end LO.FirstOrder.SetTheory
