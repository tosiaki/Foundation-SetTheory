module

public import Foundation.FirstOrder.SetTheory.BorelHierarchy

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The only extra topological input needed for full nesting is that open
sets belong to the first countable-union-of-closed-sets level. -/
theorem borelSigma_mono_of_open_subset_first {T α β : V}
    (hOpen : Topology.topology T ⊆ borelSigma T (succ ∅))
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β) :
    borelSigma T α ⊆ borelSigma T β := by
  by_cases hz : α = ∅
  · rw [hz, borelSigma_zero]
    by_cases hb : β = ∅
    · rw [hb, borelSigma_zero]
    · have hzero : (∅ : V) ∈ β := by
        letI := hβ
        rcases IsOrdinal.mem_trichotomy (∅ : V) β with h | he | h
        · exact h
        · exact False.elim (hb he.symm)
        · exact False.elim (not_mem_empty h)
      have hOne : succ (∅ : V) ⊆ β := by
        letI := hβ
        exact IsOrdinal.succ_subset_of_mem hzero
      have hne : succ (∅ : V) ≠ ∅ := by
        intro he
        have hh : (∅ : V) ∈ succ (∅ : V) := by simp
        exact not_mem_empty (he ▸ hh)
      exact subset_trans hOpen
        (borelSigma_mono_of_nonzero (by infer_instance) hβ hne hOne)
  · exact borelSigma_mono_of_nonzero hα hβ hz hαβ

theorem borelPi_mono_of_open_subset_first {T α β : V}
    (hOpen : Topology.topology T ⊆ borelSigma T (succ ∅))
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β) :
    borelPi T α ⊆ borelPi T β := by
  intro A hA
  obtain ⟨hAX, hc⟩ := mem_borelPi.mp hA
  exact mem_borelPi.mpr ⟨hAX, borelSigma_mono_of_open_subset_first hOpen hα hβ hαβ _ hc⟩

/-- Once the first-level nesting condition is known, the history-based
recursion reduces at successors to countable unions of the preceding Pi level. -/
theorem borelSigma_succ_of_open_subset_first {T α : V}
    (hOpen : Topology.topology T ⊆ borelSigma T (succ ∅)) (hα : IsOrdinal α) :
    borelSigma T (succ α) = countableUnionFamily (Topology.space T) (borelPi T α) := by
  letI := hα
  have hn : succ α ≠ ∅ := by
    intro he
    have hh : α ∈ succ α := by simp
    exact not_mem_empty (he ▸ hh)
  ext A
  rw [mem_borelSigma_of_nonzero (by infer_instance) hn, mem_countableUnionFamily]
  constructor
  · rintro ⟨hAX, K, hc, he, hK⟩
    refine ⟨hAX, K, ?_, hc, he⟩
    intro B hB
    obtain ⟨β, hβ, hBp⟩ := hK B hB
    have hβo := (show IsOrdinal (succ α) from inferInstance).of_mem hβ
    letI := hβo
    have hle : β ⊆ α := IsOrdinal.subset_iff.mpr (mem_succ_iff.mp hβ)
    exact borelPi_mono_of_open_subset_first hOpen hβo hα hle B hBp
  · rintro ⟨hAX, K, hK, hc, he⟩
    exact ⟨hAX, K, hc, he, fun B hB ↦ ⟨α, by simp, hK B hB⟩⟩

end LO.FirstOrder.SetTheory
