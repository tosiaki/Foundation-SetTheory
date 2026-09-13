module

public import Foundation.FirstOrder.SetTheory.PrincipalFilter

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A partition is a set of nonempty, pairwise disjoint subsets covering
X. Finite partitions are allowed in this general definition. -/
def IsPartitionOn (P X : V) : Prop :=
  (∀ B ∈ P, B ⊆ X ∧ IsNonempty B) ∧ ⋃ˢ P = X ∧
    ∀ B ∈ P, ∀ C ∈ P, B ≠ C → B ∩ C = ∅

instance IsPartitionOn.definable : ℒₛₑₜ-relation[V] IsPartitionOn := by
  unfold IsPartitionOn
  definability

/-- Countably infinitely many distinct pieces, represented as a family,
not an enumeration with possible repetitions or empty entries. -/
def IsOmegaPartition (P : V) : Prop := IsPartitionOn P ω ∧ P ≋ (ω : V)

instance IsOmegaPartition.definable : ℒₛₑₜ-predicate[V] IsOmegaPartition := by
  unfold IsOmegaPartition
  definability

def IsPPoint (U : V) : Prop :=
  IsUltrafilterOn U ω ∧ ¬ IsPrincipalFilterOn U ω ∧
    ∀ P : V, IsOmegaPartition P → (∀ B ∈ P, B ∉ U) →
      ∃ A ∈ U, ∀ B ∈ P, IsFinite (A ∩ B)

def IsRamseyUltrafilter (U : V) : Prop :=
  IsUltrafilterOn U ω ∧ ¬ IsPrincipalFilterOn U ω ∧
    ∀ P : V, IsOmegaPartition P → (∀ B ∈ P, B ∉ U) →
      ∃ A ∈ U, ∀ B ∈ P, ∃ x : V, A ∩ B = {x}

instance IsPPoint.definable : ℒₛₑₜ-predicate[V] IsPPoint := by
  unfold IsPPoint
  definability

instance IsRamseyUltrafilter.definable : ℒₛₑₜ-predicate[V] IsRamseyUltrafilter := by
  unfold IsRamseyUltrafilter
  definability

theorem IsRamseyUltrafilter.isPPoint [V ⊧ₘ* 𝗭𝗙] {U : V} (hU : IsRamseyUltrafilter U) : IsPPoint U := by
  refine ⟨hU.1, hU.2.1, ?_⟩
  intro P hP hAvoid
  obtain ⟨A, hAU, hA⟩ := hU.2.2 P hP hAvoid
  refine ⟨A, hAU, ?_⟩
  intro B hB
  obtain ⟨x, he⟩ := hA B hB
  rw [he]
  exact IsFinite.singleton x

end LO.FirstOrder.SetTheory
