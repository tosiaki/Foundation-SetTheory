module

public import Foundation.FirstOrder.SetTheory.ConstructibleOrderMembership
public import Foundation.FirstOrder.SetTheory.GodelClosedHulls
public import Foundation.FirstOrder.SetTheory.Rank

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every definable ordinal-valued class function has arbitrarily late
strictly closed nonzero limit ordinals. Native finite assignments reuse
the existing choice-free Collection/Replacement closure construction. -/
theorem exists_ordinal_function_closed_limit (F : V → V)
    (hF : ℒₛₑₜ-function₁[V] F)
    (hOrd : ∀ α : V, IsOrdinal α → IsOrdinal (F α))
    {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ ∀ γ ∈ δ, F γ ∈ δ := by
  letI := hF
  let G : V → V → V := fun _ t ↦ F (t ‘ (0 : V))
  have hG : ℒₛₑₜ-function₂[V] G :=
    Language.DefinableFunction₁.comp (F := F)
      (Language.DefinableFunction₂.comp (F := value)
        (Language.DefinableFunction.projection 1) (Language.DefinableFunction.const (0 : V)))
  obtain ⟨δ,hδ,hβδ,_hEmpty,hClosed⟩ :=
    exists_cumulativeHierarchy_family_function_closed_limit G hG ({0} : V) ∅ hβ
  refine ⟨δ,hδ,hβδ,?_⟩
  intro γ hγ
  let e : Fin 1 → V := ![γ]
  have he : ∀ i, e i ∈ cumulativeHierarchy δ :=
    Fin.cases (ordinal_subset_cumulativeHierarchy hδ.1 γ hγ) (fun i ↦ Fin.elim0 i)
  let t := quoteInternalAssignment (cumulativeHierarchy δ) e
  have ht : t ∈ internalFiniteAssignments (cumulativeHierarchy δ) :=
    (quoteInternalAssignment_valid e he).mem_internalFiniteAssignments
  have hValue : t ‘ (0 : V) = γ := quoteInternalAssignment_value e he (0 : Fin 1)
  have hIn := hClosed (0 : V) (by simp) t ht
  change F (t ‘ (0 : V)) ∈ cumulativeHierarchy δ at hIn
  rw [hValue] at hIn
  have hRank := (mem_cumulativeHierarchy_iff_rank_lt hδ.1).mp hIn
  rwa [rank_ordinal (hOrd γ (hδ.1.of_mem hγ))] at hRank

/-- The sufficient working-bound closure condition is available
arbitrarily high; it is not an extra large-cardinal or choice assumption. -/
theorem exists_constructibleOrderBoundingClosed_limit {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧
      ∀ γ ∈ δ, constructibleOrderBoundingStage γ ∈ δ :=
  exists_ordinal_function_closed_limit constructibleOrderBoundingStage
    constructibleOrderBoundingStage.definable
    (fun _ hα ↦ (constructibleOrderBoundingStage_isLimit hα).1) hβ

/-- A set of constructible parameters can be retained while taking an
arbitrarily late working-bound-closed limit stage. -/
theorem exists_constructibleOrderBoundingClosed_limit_of_subset
    (X : V) (hX : ∀ x ∈ X, IsConstructible x) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ constructibleHierarchy δ ∧
      ∀ γ ∈ δ, constructibleOrderBoundingStage γ ∈ δ := by
  obtain ⟨α,hα,hXα⟩ := exists_constructibleHierarchy_stage_of_subset hX
  have hMax := ordinalMax_isOrdinal hα hβ
  obtain ⟨δ,hδ,hMaxδ,hClosed⟩ :=
    exists_constructibleOrderBoundingClosed_limit hMax
  have hSub : ordinalMax α β ⊆ δ := hδ.1.transitive _ hMaxδ
  have hβδ : β ∈ δ := by
    letI := hβ
    letI := hMax
    rcases (IsOrdinal.subset_iff (α := β) (β := ordinalMax α β)).mp
      (subset_union_right α β) with h | h
    · exact h.symm ▸ hMaxδ
    · exact hδ.1.transitive _ hMaxδ β h
  refine ⟨δ,hδ,hβδ,?_,hClosed⟩
  exact subset_trans hXα (constructibleHierarchy_mono hα hδ.1
    (subset_trans (subset_union_left α β) hSub))

/-- Actual canonical outputs and their fixed local graph witnesses occur
at arbitrarily late limit stages containing any specified constructible
parameters. Existence is supplied by the genuine ordinal stage bound. -/
theorem exists_constructibleWellOrder_actualValue_limit_of_subset
    (X : V) (hX : ∀ x ∈ X, IsConstructible x) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ constructibleHierarchy δ ∧
      ∀ α : V, IsOrdinal α → α ∈ constructibleHierarchy δ →
        constructibleWellOrder α ∈ constructibleHierarchy δ ∧
          evalInSet (constructibleHierarchy δ) ![constructibleWellOrder α,α]
            Empty.elim localConstructibleWellOrderFormula := by
  obtain ⟨δ,hδ,hβδ,hXδ,hClosed⟩ :=
    exists_constructibleOrderBoundingClosed_limit_of_subset X hX hβ
  exact ⟨δ,hδ,hβδ,hXδ,fun _ hα hαM ↦
    evalInSet_localConstructibleWellOrderFormula_actualValue_of_boundingClosed_limit
      hδ hClosed hα hαM⟩

end LO.FirstOrder.SetTheory
