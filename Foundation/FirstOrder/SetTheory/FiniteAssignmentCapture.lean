module

public import Foundation.FirstOrder.SetTheory.InternalFiniteAssignments
public import Foundation.FirstOrder.SetTheory.FiniteSubsetCapture

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Enlarging the carrier preserves every native finite assignment. -/
theorem internalFiniteAssignments_mono {A B : V} (hAB : A ⊆ B) :
    internalFiniteAssignments A ⊆ internalFiniteAssignments B := by
  intro t ht
  have hv := mem_internalFiniteAssignments_iff.mp ht
  exact mem_internalFiniteAssignments_iff.mpr
    ⟨hv.1,mem_function_of_mem_function_of_subset hv.2 hAB⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- The range of an internally finite assignment is internally finite;
no external standardness of its length is assumed. -/
theorem IsInternalAssignment.finite_range {A n t : V}
    (ht : IsInternalAssignment A n t) : IsFinite (range t) := by
  have he : image t n = range t := by
    ext y
    simp only [mem_image_iff,mem_range_iff]
    exact ⟨fun ⟨i,_hi,hiy⟩ ↦ ⟨i,hiy⟩,
      fun ⟨i,hiy⟩ ↦ ⟨i,(mem_of_mem_functions ht.2 hiy).1,hiy⟩⟩
  rw [← he]
  exact (IsFinite.of_mem_ω ht.1).image_of_mem_function ht.2 (subset_refl n)

/-- Every native finite assignment over a nonempty directed union is
already an assignment over one member of the family. This is the
choice-free compactness needed by all finite-parameter hull arguments. -/
theorem IsInclusionDirected.captures_internalFiniteAssignment {D t : V}
    (hD : IsInclusionDirected D) (ht : t ∈ internalFiniteAssignments (⋃ˢ D)) :
    ∃ B ∈ D, t ∈ internalFiniteAssignments B := by
  have hv := mem_internalFiniteAssignments_iff.mp ht
  obtain ⟨B,hB,hRange⟩ := hD.captures_finite hv.finite_range
    (range_subset_of_mem_function hv.2)
  letI := hv.isFunction
  exact ⟨B,hB,mem_internalFiniteAssignments_iff.mpr
    ⟨hv.1,mem_function_of_mem_function_of_subset (IsFunction.mem_function t) hRange⟩⟩

end LO.FirstOrder.SetTheory
