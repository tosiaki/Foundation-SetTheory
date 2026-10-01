module

public import Foundation.FirstOrder.SetTheory.IdealPathTermination

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every point first leaves the positive levels at a null limit intersection. -/
theorem IsIdealLevelSystem.exists_terminal_cell {F s I X θ x : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hcc : HasCountableDisjointPositiveSets I X)
    (hθ : IsLimitOrdinal θ) (hu : ¬ θ ≤# (ω : V)) (hx : x ∈ X) :
    ∃ i ∈ θ, IsLimitOrdinal i ∧
      (∀ j ∈ i, ∃ B ∈ F ‘ j, x ∈ B) ∧
      ∃ A ∈ idealLimitPieces X (F ↾ i) i, A ∈ I ∧ x ∈ A := by
  classical
  obtain ⟨k, hk, hmiss⟩ := h.exists_missing_level hs hI hcc hθ hu hx
  obtain ⟨i, hio, ⟨hi, hmi⟩, hleast⟩ := exists_least_ordinal_of_exists
    (fun i ↦ i ∈ θ ∧ ¬ ∃ A ∈ F ‘ i, x ∈ A) (by definability)
    ⟨k, h.1.of_mem hk, hk, hmiss⟩
  have hprev : ∀ j ∈ i, ∃ B ∈ F ‘ j, x ∈ B := by
    intro j hj
    by_contra hn
    have hsub := hleast j (hio.of_mem hj) ⟨h.1.transitive _ hi _ hj, hn⟩
    exact mem_irrefl j (hsub j hj)
  have hn : i ≠ 0 := by
    intro he
    apply hmi
    rw [he, h.zero (he ▸ hi)]
    exact ⟨X, mem_singleton_iff.mpr rfl, hx⟩
  have hns : ¬ ∃ j, i = succ j := by
    rintro ⟨j, he⟩
    have hj : j ∈ θ := h.1.transitive _ hi _ (he.symm ▸ mem_succ_self j)
    obtain ⟨B, hB, hxB⟩ := hprev j (he.symm ▸ mem_succ_self j)
    have hxU : x ∈ ⋃ˢ (F ‘ i) := by
      rw [he, h.successor (he ▸ hi), hs.splitLevel_union (h.level hs hI j hj)]
      exact mem_sUnion_iff.mpr ⟨B, hB, hxB⟩
    exact hmi (mem_sUnion_iff.mp hxU)
  have hl : IsLimitOrdinal i := ⟨hio, hn, hns⟩
  have hv (j : V) (hj : j ∈ i) : (F ↾ i) ‘ j = F ‘ j :=
    restrict_value_eq_on_domain h.2.1
      (restrict_mem_function_of_subset h.2.1 (h.1.transitive _ hi)) hj
  have hlevels : ∀ j ∈ i, IsPositiveDisjointFamily I X ((F ↾ i) ‘ j) := by
    intro j hj
    rw [hv j hj]
    exact h.level hs hI j (h.1.transitive _ hi _ hj)
  have hsurv : ∀ j ∈ i, ∃ B ∈ (F ↾ i) ‘ j, x ∈ B := by
    intro j hj
    rw [hv j hj]
    exact hprev j hj
  obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp
    ((mem_union_idealLimitPieces hlevels).mpr ⟨hx, hsurv⟩)
  refine ⟨i, hi, hl, hprev, A, hA, ?_, hxA⟩
  by_contra hAI
  apply hmi
  refine ⟨A, ?_, hxA⟩
  rw [h.limit hi hl]
  exact mem_sdiff_iff.mpr ⟨hA, hAI⟩

end LO.FirstOrder.SetTheory
