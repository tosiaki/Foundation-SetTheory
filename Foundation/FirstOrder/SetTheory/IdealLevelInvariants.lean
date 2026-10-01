module

public import Foundation.FirstOrder.SetTheory.IdealLevelRecursion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsIdealLevelSystem.level {F s I X θ : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) : ∀ i ∈ θ, IsPositiveDisjointFamily I X (F ‘ i) := by
  have hall : ∀ α : Ordinal V, α.val ∈ θ → IsPositiveDisjointFamily I X (F ‘ α.val) := by
    apply transfinite_induction (P := fun α ↦ α ∈ θ → IsPositiveDisjointFamily I X (F ‘ α)) (by definability)
    intro α ih hi
    by_cases hz : α.val = 0
    · rw [hz, h.zero (hz ▸ hi)]
      refine ⟨?_, ?_, ?_⟩
      · intro A hA; exact (mem_singleton_iff.mp hA).symm ▸ mem_power_iff.mpr (subset_refl X)
      · intro A hA; exact (mem_singleton_iff.mp hA).symm ▸ hI.space_not_mem
      · intro A hA B hB hne
        exact (hne ((mem_singleton_iff.mp hA).trans (mem_singleton_iff.mp hB).symm)).elim
    · by_cases hsucc : ∃ β, α.val = succ β
      · obtain ⟨β, he⟩ := hsucc
        have hbα : β ∈ α.val := he.symm ▸ mem_succ_self β
        have hbθ := h.1.transitive _ hi _ hbα
        have hb := ih ⟨β, α.ordinal.of_mem hbα⟩ (Ordinal.lt_def.mpr hbα) hbθ
        rw [he, h.successor (he ▸ hi)]
        exact hs.splitLevel_positiveDisjoint hb
      · rw [h.limit hi ⟨α.ordinal, hz, hsucc⟩]
        apply idealLimitPieces_positiveDisjoint
        intro β hb
        rw [restrict_value_eq_on_domain h.2.1
          (restrict_mem_function_of_subset h.2.1 (h.1.transitive _ hi)) hb]
        exact ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb) (h.1.transitive _ hi _ hb)
  exact fun i hi ↦ hall ⟨i, h.1.of_mem hi⟩ hi

theorem IsIdealLevelSystem.level_countable {F s I X θ i : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hcc : HasCountableDisjointPositiveSets I X) (hi : i ∈ θ) :
    (F ‘ i) ≤# (ω : V) := by
  have hh := h.level hs hI i hi
  exact hcc _ hh.1 hh.2.1 hh.2.2

/-- Every later positive cell is contained in a cell at each earlier level. -/
theorem IsIdealLevelSystem.refines {F s I X θ : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) :
    ∀ i ∈ θ, ∀ j ∈ i, ∀ A ∈ F ‘ i, ∃ B ∈ F ‘ j, A ⊆ B := by
  have hall : ∀ α : Ordinal V, α.val ∈ θ →
      ∀ j ∈ α.val, ∀ A ∈ F ‘ α.val, ∃ B ∈ F ‘ j, A ⊆ B := by
    apply transfinite_induction (P := fun α ↦ α ∈ θ →
      ∀ j ∈ α, ∀ A ∈ F ‘ α, ∃ B ∈ F ‘ j, A ⊆ B) (by definability)
    intro α ih hi j hj A hA
    by_cases hz : α.val = 0
    · exact (not_mem_empty (hz ▸ hj)).elim
    · by_cases hsucc : ∃ β, α.val = succ β
      · obtain ⟨β, he⟩ := hsucc
        have hbα : β ∈ α.val := he.symm ▸ mem_succ_self β
        have hbθ := h.1.transitive _ hi _ hbα
        rw [he, h.successor (he ▸ hi)] at hA
        obtain ⟨_, D, hD, had⟩ := mem_idealSplitLevel.mp hA
        have hAD : A ⊆ D := by
          rcases had with rfl | rfl
          · exact (hs.child_spec (h.level hs hI β hbθ) hD).1
          · exact fun x hx ↦ (mem_sdiff_iff.mp hx).1
        rcases mem_succ_iff.mp (he ▸ hj) with rfl | hjβ
        · exact ⟨D, hD, hAD⟩
        · obtain ⟨B, hB, hDB⟩ := ih ⟨β, α.ordinal.of_mem hbα⟩
            (Ordinal.lt_def.mpr hbα) hbθ j hjβ D hD
          exact ⟨B, hB, subset_trans hAD hDB⟩
      · rw [h.limit hi ⟨α.ordinal, hz, hsucc⟩] at hA
        obtain ⟨_, b, hb, hbl, heq⟩ := mem_idealLimitPieces.mp (mem_sdiff_iff.mp hA).1
        have hBj := hbl j hj
        rw [restrict_value_eq_on_domain h.2.1
          (restrict_mem_function_of_subset h.2.1 (h.1.transitive _ hi)) hj] at hBj
        refine ⟨b ‘ j, hBj, ?_⟩
        intro x hx
        exact (mem_intersectionWithin.mp (heq ▸ hx)).2 _ (value_mem_range hb hj)
  exact fun i hi ↦ hall ⟨i, h.1.of_mem hi⟩ hi

end LO.FirstOrder.SetTheory
