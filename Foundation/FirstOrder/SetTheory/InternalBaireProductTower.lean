module

public import Foundation.FirstOrder.SetTheory.UniversalAnalyticSets

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

instance binaryProductBasis.definable : ℒₛₑₜ-function₂[V] binaryProductBasis := by
  have hd : ℒₛₑₜ-relation₃[V] (fun B S T ↦ ∀ R,
      R ∈ B ↔ R ⊆ Topology.space S ×ˢ Topology.space T ∧
        ∃ U ∈ Topology.topology S, ∃ W ∈ Topology.topology T, R = U ×ˢ W) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = binaryProductBasis (v 1) (v 2) ↔ _
  simp only [binaryProductBasis, mem_ext_iff, mem_sep_iff, mem_power_iff]

instance binaryProductSpace.definable : ℒₛₑₜ-function₂[V] binaryProductSpace := by
  unfold binaryProductSpace
  definability

private theorem productWithBaire_definable :
    ℒₛₑₜ-function₁[V] (fun S : V ↦ binaryProductSpace S (baireSpace : V)) :=
  Language.DefinableFunction₂.comp (F := binaryProductSpace)
    (Language.DefinableFunction.projection 0) (Language.DefinableFunction.const _)

/-- Internal iterated witness products. Values at internal natural numbers
are defined by recursion in the model, not external Lean recursion. -/
noncomputable def internalBaireProductTower (T n : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn
    (IsOrdinal.SuccLimitRecursionStep T (fun S ↦ binaryProductSpace S (baireSpace : V))) n

theorem internalBaireProductTower_fixed_definable (T : V) :
    ℒₛₑₜ-function₁[V] (internalBaireProductTower T) :=
  IsOrdinal.transfiniteRecursionValueFn_definable _
    (IsOrdinal.succLimitRecursionStep_definable T _ productWithBaire_definable)

@[simp] theorem internalBaireProductTower_zero (T : V) :
    internalBaireProductTower T 0 = T :=
  IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn T _ productWithBaire_definable

theorem internalBaireProductTower_succ {T n : V} (hn : IsOrdinal n) :
    internalBaireProductTower T (succ n) =
      binaryProductSpace (internalBaireProductTower T n) (baireSpace : V) :=
  IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn T _
    productWithBaire_definable hn

/-- Replacement packages all internal finite stages in a single set graph. -/
theorem exists_internalBaireProductTower_sequence (T : V) :
    ∃ f, IsFunction f ∧ domain f = (ω : V) ∧
      ∀ n ∈ (ω : V), ∀ S, ⟨n, S⟩ₖ ∈ f ↔ S = internalBaireProductTower T n := by
  obtain ⟨f, hf, hd, hg⟩ := replacement_graph_exists_on_of_definableRelation
    (ω : V) (fun n S ↦ S = internalBaireProductTower T n)
    (by
      letI := internalBaireProductTower_fixed_definable T
      definability)
    (fun n _ ↦ ⟨internalBaireProductTower T n, rfl, fun S hS ↦ hS⟩)
  exact ⟨f, hf, hd, hg⟩

end LO.FirstOrder.SetTheory
