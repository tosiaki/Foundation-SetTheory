module

public import Foundation.FirstOrder.SetTheory.IdealTerminalPartition

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A disjoint covering has an internal cell map, without making choices. -/
theorem exists_partition_cell_map {H X : V} (hsub : H ⊆ ℘ X)
    (hcover : ⋃ˢ H = X)
    (hdis : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → A ∩ B = ∅) :
    ∃ f ∈ H ^ X, ∀ A ∈ H, filterPreimage f X {A} = A := by
  classical
  let f : V := {p ∈ X ×ˢ H; kpair.π₁ p ∈ kpair.π₂ p}
  have hpair (x A : V) : ⟨x, A⟩ₖ ∈ f ↔ x ∈ X ∧ A ∈ H ∧ x ∈ A := by
    simp only [f, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    tauto
  have hf : f ∈ H ^ X := by
    apply mem_function.intro
    · intro p hp; exact (mem_sep_iff.mp hp).1
    · intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp (hcover.symm ▸ hx)
      refine ⟨A, (hpair x A).mpr ⟨hx, hA, hxA⟩, ?_⟩
      intro B hB
      obtain ⟨_, hBH, hxB⟩ := (hpair x B).mp hB
      by_contra hn
      exact not_mem_empty ((hdis B hBH A hA hn) ▸ mem_inter_iff.mpr ⟨hxB, hxA⟩)
  refine ⟨f, hf, ?_⟩
  intro A hA
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro hx
    obtain ⟨hxX, he⟩ := mem_filterPreimage.mp hx
    have heq : f ‘ x = A := mem_singleton_iff.mp he
    obtain ⟨B, _, hxB⟩ := exists_of_mem_function hf x hxX
    have hBA : B = A := (value_eq_of_kpair_mem hf hxB).symm.trans heq
    exact hBA ▸ ((hpair x B).mp hxB).2.2
  · intro hx
    have hxX := mem_power_iff.mp (hsub A hA) x hx
    have he := value_eq_of_kpair_mem hf ((hpair x A).mpr ⟨hxX, hA, hx⟩)
    exact mem_filterPreimage.mpr ⟨hxX, mem_singleton_iff.mpr he⟩

/-- The terminal cells are exactly the fibers of a null-fiber map. -/
theorem IsIdealLevelSystem.exists_terminal_map {F s I X θ : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hcc : HasCountableDisjointPositiveSets I X)
    (hθ : IsLimitOrdinal θ) (hu : ¬ θ ≤# (ω : V)) :
    ∃ f ∈ (idealTerminalFamily F I X θ) ^ X,
      ∀ A ∈ idealTerminalFamily F I X θ,
        filterPreimage f X {A} = A ∧ filterPreimage f X {A} ∈ I := by
  obtain ⟨f, hf, hfib⟩ := exists_partition_cell_map
    (fun A hA ↦ mem_power_iff.mpr (mem_idealTerminalFamily.mp hA).1)
    (h.terminal_union hs hI hcc hθ hu) (h.terminal_disjoint hs hI)
  refine ⟨f, hf, ?_⟩
  intro A hA
  exact ⟨hfib A hA, (hfib A hA).symm ▸ (mem_idealTerminalFamily.mp hA).2.2.1⟩

end LO.FirstOrder.SetTheory
