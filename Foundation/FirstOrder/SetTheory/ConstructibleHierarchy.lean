module

public import Foundation.FirstOrder.SetTheory.DefinablePowerSet
public import Foundation.FirstOrder.SetTheory.RecursionLimit
public import Foundation.FirstOrder.SetTheory.CumulativeHierarchy

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The constructible hierarchy, using the native definable power set.
Only values at internal ordinals are used. In particular this is not a
recursion over an external enumeration of standard formula codes. -/
noncomputable def constructibleHierarchy (α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn
    (IsOrdinal.SuccLimitRecursionStep ∅ definablePowerSet) α

instance constructibleHierarchy.definable : ℒₛₑₜ-function₁[V] constructibleHierarchy :=
  IsOrdinal.transfiniteRecursionValueFn_definable _
    (IsOrdinal.succLimitRecursionStep_definable ∅ definablePowerSet definablePowerSet.definable)

@[simp] theorem constructibleHierarchy_zero : constructibleHierarchy (0 : V) = ∅ :=
  IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn
    ∅ definablePowerSet definablePowerSet.definable

theorem constructibleHierarchy_succ {α : V} (hα : IsOrdinal α) :
    constructibleHierarchy (succ α) = definablePowerSet (constructibleHierarchy α) :=
  IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn
    ∅ definablePowerSet definablePowerSet.definable hα

theorem mem_constructibleHierarchy_limit {α x : V} (hα : IsLimitOrdinal α) :
    x ∈ constructibleHierarchy α ↔ ∃ β ∈ α, x ∈ constructibleHierarchy β :=
  IsOrdinal.mem_succLimitRecursionValue_limit
    ∅ definablePowerSet definablePowerSet.definable hα

theorem mem_constructibleHierarchy_succ {α x : V} (hα : IsOrdinal α) :
    x ∈ constructibleHierarchy (succ α) ↔
      IsSetDefinableSubset (constructibleHierarchy α) x := by
  rw [constructibleHierarchy_succ hα]
  exact mem_definablePowerSet

theorem constructibleHierarchy_isTransitive {α : V} (hα : IsOrdinal α) :
    IsTransitive (constructibleHierarchy α) := by
  have hall : ∀ α : Ordinal V, IsTransitive (constructibleHierarchy α.val) := by
    apply transfinite_induction
      (P := fun α ↦ IsTransitive (constructibleHierarchy α)) (by definability)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, constructibleHierarchy_zero]
      infer_instance
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hb : β ∈ α.val := by rw [he]; simp
      have ho := α.ordinal.of_mem hb
      rw [he, constructibleHierarchy_succ ho]
      exact definablePowerSet_isTransitive (ih ⟨β, ho⟩ (Ordinal.lt_def.mpr hb))
    · have hl : IsLimitOrdinal α.val := ⟨α.ordinal, hz, hs⟩
      refine ⟨?_⟩
      intro x hx y hy
      obtain ⟨β, hb, hxβ⟩ := (mem_constructibleHierarchy_limit hl).mp hx
      have ht := ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)
      exact (mem_constructibleHierarchy_limit hl).mpr ⟨β, hb, ht.transitive x hxβ y hy⟩
  exact hall ⟨α, hα⟩

theorem constructibleHierarchy_subset_succ {α : V} (hα : IsOrdinal α) :
    constructibleHierarchy α ⊆ constructibleHierarchy (succ α) := by
  rw [constructibleHierarchy_succ hα]
  exact (constructibleHierarchy_isTransitive hα).subset_definablePowerSet

theorem constructibleHierarchy_succ_subset_power {α : V} (hα : IsOrdinal α) :
    constructibleHierarchy (succ α) ⊆ ℘ (constructibleHierarchy α) := by
  rw [constructibleHierarchy_succ hα]
  exact definablePowerSet_subset_power _

theorem constructibleHierarchy_subset_of_mem {α β : V} (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    constructibleHierarchy α ⊆ constructibleHierarchy β := by
  have hall : ∀ β : Ordinal V, ∀ α ∈ β.val,
      constructibleHierarchy α ⊆ constructibleHierarchy β.val := by
    apply transfinite_induction
      (P := fun β ↦ ∀ α ∈ β, constructibleHierarchy α ⊆ constructibleHierarchy β)
      (by definability)
    intro β ih α hα
    by_cases hz : β.val = 0
    · rw [hz] at hα
      exact (not_mem_empty hα).elim
    by_cases hs : ∃ γ, β.val = succ γ
    · obtain ⟨γ, he⟩ := hs
      have hg : γ ∈ β.val := by rw [he]; simp
      have ho := β.ordinal.of_mem hg
      rw [he] at hα ⊢
      rcases mem_succ_iff.mp hα with rfl | hαγ
      · exact constructibleHierarchy_subset_succ ho
      · exact subset_trans (ih ⟨γ, ho⟩ (Ordinal.lt_def.mpr hg) α hαγ)
          (constructibleHierarchy_subset_succ ho)
    · have hl : IsLimitOrdinal β.val := ⟨β.ordinal, hz, hs⟩
      exact fun x hx ↦ (mem_constructibleHierarchy_limit hl).mpr ⟨α, hα, hx⟩
  exact hall ⟨β, hβ⟩ α hαβ

theorem constructibleHierarchy_mono {α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β)
    (hαβ : α ⊆ β) : constructibleHierarchy α ⊆ constructibleHierarchy β := by
  letI := hα
  letI := hβ
  rcases IsOrdinal.subset_iff.mp hαβ with he | hm
  · rw [he]
  · exact constructibleHierarchy_subset_of_mem hβ hm

/-- Each stage is itself definable over that stage, even when it is empty. -/
theorem constructibleHierarchy_mem_succ {α : V} (hα : IsOrdinal α) :
    constructibleHierarchy α ∈ constructibleHierarchy (succ α) := by
  rw [constructibleHierarchy_succ hα]
  exact mem_definablePowerSet_self _

theorem constructibleHierarchy_mem_of_mem {α β : V} (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    constructibleHierarchy α ∈ constructibleHierarchy β := by
  letI := hβ
  letI := hβ.of_mem hαβ
  exact constructibleHierarchy_mono (IsOrdinal.succ (α := α)) hβ
    (IsOrdinal.succ_subset_of_mem hαβ) _ (constructibleHierarchy_mem_succ inferInstance)

theorem constructibleHierarchy_ssubset_of_mem {α β : V} (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    constructibleHierarchy α ⊊ constructibleHierarchy β := by
  refine ⟨constructibleHierarchy_subset_of_mem hβ hαβ, ?_⟩
  intro he
  have hm := constructibleHierarchy_mem_of_mem hβ hαβ
  rw [he] at hm
  exact mem_irrefl _ hm

/-- Constructible stages never outrun the cumulative hierarchy.
The successor argument uses only Def(A) being a collection of subsets of A. -/
theorem constructibleHierarchy_subset_cumulativeHierarchy {α : V} (hα : IsOrdinal α) :
    constructibleHierarchy α ⊆ cumulativeHierarchy α := by
  have hall : ∀ α : Ordinal V,
      constructibleHierarchy α.val ⊆ cumulativeHierarchy α.val := by
    apply transfinite_induction
      (P := fun α ↦ constructibleHierarchy α ⊆ cumulativeHierarchy α) (by definability)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, constructibleHierarchy_zero, cumulativeHierarchy_zero]
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hb : β ∈ α.val := by rw [he]; simp
      have ho := α.ordinal.of_mem hb
      have hPrev := ih ⟨β, ho⟩ (Ordinal.lt_def.mpr hb)
      rw [he, constructibleHierarchy_succ ho, cumulativeHierarchy_succ ho]
      intro x hx
      exact mem_power_iff.mpr
        (subset_trans (mem_power_iff.mp (definablePowerSet_subset_power _ x hx)) hPrev)
    · have hl : IsLimitOrdinal α.val := ⟨α.ordinal, hz, hs⟩
      intro x hx
      obtain ⟨β, hb, hxβ⟩ := (mem_constructibleHierarchy_limit hl).mp hx
      exact (mem_cumulativeHierarchy_limit hl).mpr
        ⟨β, hb, ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb) x hxβ⟩
  exact hall ⟨α, hα⟩

end LO.FirstOrder.SetTheory
