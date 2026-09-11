module

public import Foundation.FirstOrder.SetTheory.RecursionLimit

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

lemma IsTransitive.subset_power {X : V} (hX : IsTransitive X) : X ⊆ ℘ X :=
  fun x hx ↦ mem_power_iff.mpr (hX.transitive x hx)

lemma IsTransitive.power {X : V} (hX : IsTransitive X) : IsTransitive (℘ X) := by
  refine ⟨?_⟩
  intro x hx y hy
  exact mem_power_iff.mpr (hX.transitive y (mem_power_iff.mp hx y hy))

/-- The cumulative hierarchy. Only its values at internal ordinals are used.
Unlike beth, the successor step is the power set itself, with no cardinalization. -/
noncomputable def cumulativeHierarchy (α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn (IsOrdinal.SuccLimitRecursionStep ∅ power) α

instance cumulativeHierarchy.definable : ℒₛₑₜ-function₁[V] cumulativeHierarchy :=
  IsOrdinal.transfiniteRecursionValueFn_definable _
    (IsOrdinal.succLimitRecursionStep_definable ∅ power power.definable)

variable [V ⊧ₘ* 𝗭𝗙]

@[simp] theorem cumulativeHierarchy_zero : cumulativeHierarchy (0 : V) = ∅ :=
  IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn ∅ power power.definable

theorem cumulativeHierarchy_succ {α : V} (hα : IsOrdinal α) :
    cumulativeHierarchy (succ α) = ℘ cumulativeHierarchy α :=
  IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn ∅ power power.definable hα

theorem mem_cumulativeHierarchy_limit {α x : V} (hα : IsLimitOrdinal α) :
    x ∈ cumulativeHierarchy α ↔ ∃ β ∈ α, x ∈ cumulativeHierarchy β :=
  IsOrdinal.mem_succLimitRecursionValue_limit ∅ power power.definable hα

theorem cumulativeHierarchy_isTransitive {α : V} (hα : IsOrdinal α) :
    IsTransitive (cumulativeHierarchy α) := by
  have hall : ∀ α : Ordinal V, IsTransitive (cumulativeHierarchy α.val) := by
    apply transfinite_induction (P := fun α ↦ IsTransitive (cumulativeHierarchy α)) (by definability)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, cumulativeHierarchy_zero]
      infer_instance
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hb : β ∈ α.val := by rw [he]; simp
      have ho := α.ordinal.of_mem hb
      rw [he, cumulativeHierarchy_succ ho]
      exact (ih ⟨β, ho⟩ (Ordinal.lt_def.mpr hb)).power
    · have hl : IsLimitOrdinal α.val := ⟨α.ordinal, hz, hs⟩
      refine ⟨?_⟩
      intro x hx y hy
      obtain ⟨β, hb, hxβ⟩ := mem_cumulativeHierarchy_limit hl |>.mp hx
      have ht := ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)
      exact (mem_cumulativeHierarchy_limit hl).mpr ⟨β, hb, ht.transitive x hxβ y hy⟩
  exact hall ⟨α, hα⟩

theorem cumulativeHierarchy_subset_succ {α : V} (hα : IsOrdinal α) :
    cumulativeHierarchy α ⊆ cumulativeHierarchy (succ α) := by
  rw [cumulativeHierarchy_succ hα]
  exact (cumulativeHierarchy_isTransitive hα).subset_power

theorem cumulativeHierarchy_subset_of_mem {α β : V} (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    cumulativeHierarchy α ⊆ cumulativeHierarchy β := by
  have hall : ∀ β : Ordinal V, ∀ α ∈ β.val, cumulativeHierarchy α ⊆ cumulativeHierarchy β.val := by
    apply transfinite_induction
      (P := fun β ↦ ∀ α ∈ β, cumulativeHierarchy α ⊆ cumulativeHierarchy β) (by definability)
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
      · exact cumulativeHierarchy_subset_succ ho
      · exact subset_trans (ih ⟨γ, ho⟩ (Ordinal.lt_def.mpr hg) α hαγ)
          (cumulativeHierarchy_subset_succ ho)
    · have hl : IsLimitOrdinal β.val := ⟨β.ordinal, hz, hs⟩
      exact fun x hx ↦ (mem_cumulativeHierarchy_limit hl).mpr ⟨α, hα, hx⟩
  exact hall ⟨β, hβ⟩ α hαβ

theorem cumulativeHierarchy_mono {α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β)
    (hαβ : α ⊆ β) : cumulativeHierarchy α ⊆ cumulativeHierarchy β := by
  letI := hα
  letI := hβ
  rcases IsOrdinal.subset_iff.mp hαβ with he | hm
  · rw [he]
  · exact cumulativeHierarchy_subset_of_mem hβ hm

theorem cumulativeHierarchy_mem_of_mem {α β : V} (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    cumulativeHierarchy α ∈ cumulativeHierarchy β := by
  letI := hβ
  letI := hβ.of_mem hαβ
  apply cumulativeHierarchy_mono (IsOrdinal.succ (α := α)) hβ
    (IsOrdinal.succ_subset_of_mem hαβ)
  rw [cumulativeHierarchy_succ (hβ.of_mem hαβ)]
  simp

theorem cumulativeHierarchy_ssubset_of_mem {α β : V} (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    cumulativeHierarchy α ⊊ cumulativeHierarchy β := by
  refine ⟨cumulativeHierarchy_subset_of_mem hβ hαβ, ?_⟩
  intro he
  have hm := cumulativeHierarchy_mem_of_mem hβ hαβ
  rw [he] at hm
  exact mem_irrefl _ hm

theorem ordinal_subset_cumulativeHierarchy {α : V} (hα : IsOrdinal α) :
    α ⊆ cumulativeHierarchy α := by
  have hall : ∀ α : Ordinal V, α.val ⊆ cumulativeHierarchy α.val := by
    apply transfinite_induction (P := fun α ↦ α ⊆ cumulativeHierarchy α) (by definability)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz]
      exact empty_subset _
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hb : β ∈ α.val := by rw [he]; simp
      have ho := α.ordinal.of_mem hb
      have hi := ih ⟨β, ho⟩ (Ordinal.lt_def.mpr hb)
      rw [he, cumulativeHierarchy_succ ho]
      intro x hx
      apply mem_power_iff.mpr
      rcases mem_succ_iff.mp hx with rfl | hxβ
      · exact hi
      · exact subset_trans (ho.transitive x hxβ) hi
    · have hl : IsLimitOrdinal α.val := ⟨α.ordinal, hz, hs⟩
      intro x hx
      have ho := α.ordinal.of_mem hx
      apply (mem_cumulativeHierarchy_limit hl).mpr
      refine ⟨succ x, hl.succ_mem hx, ?_⟩
      rw [cumulativeHierarchy_succ ho]
      exact mem_power_iff.mpr (ih ⟨x, ho⟩ (Ordinal.lt_def.mpr hx))
  exact hall ⟨α, hα⟩

end LO.FirstOrder.SetTheory
