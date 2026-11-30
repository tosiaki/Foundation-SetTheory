module

public import Foundation.FirstOrder.SetTheory.ConstructibleHierarchy
public import Foundation.FirstOrder.SetTheory.OrdinalPart
public import Foundation.FirstOrder.SetTheory.Rank

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem ordinal_mem_constructibleHierarchy_imp {α β : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hβα : β ∈ constructibleHierarchy α) : β ∈ α := by
  have hRank := rank_mem_of_mem_cumulativeHierarchy hα
    (constructibleHierarchy_subset_cumulativeHierarchy hα β hβα)
  rwa [rank_ordinal hβ] at hRank

private theorem ordinalPart_constructibleHierarchy_of_subset {α : V}
    (hα : IsOrdinal α) (hSub : α ⊆ constructibleHierarchy α) :
    ordinalPart (constructibleHierarchy α) = α := by
  apply mem_ext
  intro β
  rw [mem_ordinalPart]
  exact ⟨fun h ↦ ordinal_mem_constructibleHierarchy_imp hα h.2 h.1,
    fun h ↦ ⟨hSub β h,hα.of_mem h⟩⟩

/-- Every ordinal lies below its own constructible stage. At successors
the previous ordinal is defined over the previous stage by the fixed
ordinal predicate; no power-set closure or choice principle is used. -/
theorem ordinal_subset_constructibleHierarchy {α : V} (hα : IsOrdinal α) :
    α ⊆ constructibleHierarchy α := by
  have hall : ∀ α : Ordinal V, α.val ⊆ constructibleHierarchy α.val := by
    apply transfinite_induction
      (P := fun α ↦ α ⊆ constructibleHierarchy α) (by definability)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz,constructibleHierarchy_zero]
      exact empty_subset _
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β,he⟩ := hs
      have hβα : β ∈ α.val := by rw [he]; simp
      have hβ := α.ordinal.of_mem hβα
      have hPrev := ih ⟨β,hβ⟩ (Ordinal.lt_def.mpr hβα)
      have hPart := ordinalPart_constructibleHierarchy_of_subset hβ hPrev
      have hβNext : β ∈ definablePowerSet (constructibleHierarchy β) := by
        simpa only [hPart] using
          (constructibleHierarchy_isTransitive hβ).ordinalPart_mem_definablePowerSet
      rw [he,constructibleHierarchy_succ hβ]
      intro x hx
      rcases mem_succ_iff.mp hx with rfl | hx
      · exact hβNext
      · exact (constructibleHierarchy_isTransitive hβ).subset_definablePowerSet x (hPrev x hx)
    · have hLimit : IsLimitOrdinal α.val := ⟨α.ordinal,hz,hs⟩
      intro x hx
      have hxOrd := α.ordinal.of_mem hx
      have hsx := hLimit.succ_mem hx
      exact (mem_constructibleHierarchy_limit hLimit).mpr
        ⟨succ x,hsx,ih ⟨succ x,hxOrd.succ⟩ (Ordinal.lt_def.mpr hsx) x (mem_succ_self x)⟩
  exact hall ⟨α,hα⟩

/-- The ordinals occurring in a constructible stage are exactly its
index ordinal. This includes all native ordinal indices, not merely
externally standard stages. -/
theorem ordinalPart_constructibleHierarchy {α : V} (hα : IsOrdinal α) :
    ordinalPart (constructibleHierarchy α) = α :=
  ordinalPart_constructibleHierarchy_of_subset hα (ordinal_subset_constructibleHierarchy hα)

theorem ordinal_mem_constructibleHierarchy_iff {α β : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) :
    β ∈ constructibleHierarchy α ↔ β ∈ α :=
  ⟨ordinal_mem_constructibleHierarchy_imp hα hβ,
    fun h ↦ ordinal_subset_constructibleHierarchy hα β h⟩

/-- An ordinal is first available as an element at its successor stage. -/
theorem ordinal_mem_constructibleHierarchy_succ {α : V} (hα : IsOrdinal α) :
    α ∈ constructibleHierarchy (succ α) :=
  (ordinal_mem_constructibleHierarchy_iff hα.succ hα).mpr (mem_succ_self α)

/-- The hierarchy has its expected ordinal height: each stage has rank
exactly its index. The upper bound is Lα ⊆ Vα and the lower bound is
the ordinal trace α ⊆ Lα. -/
theorem rank_constructibleHierarchy {α : V} (hα : IsOrdinal α) :
    rank (constructibleHierarchy α) = α := by
  apply subset_antisymm
  · exact rank_le_of_subset_cumulativeHierarchy hα
      (constructibleHierarchy_subset_cumulativeHierarchy hα)
  · have hRank := rank_mono (ordinal_subset_constructibleHierarchy hα)
    rwa [rank_ordinal hα] at hRank

end LO.FirstOrder.SetTheory
