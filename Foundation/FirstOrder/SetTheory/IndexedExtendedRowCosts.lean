module

public import Foundation.FirstOrder.SetTheory.IndexedExtendedSums
public import Foundation.FirstOrder.SetTheory.BooleanSubalgebra

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The uniquely determined indexed sums of any internal family of rows form
an internal function. Replacement, not an axiom of choice, selects these sums. -/
theorem exists_indexedExtendedRowCosts {H B R μ : V}
    (hR : R ∈ (℘ B) ^ H) (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) :
    ∃ ν ∈ (extendedNonnegativeReals : V) ^ H,
      ∀ A ∈ H, HasIndexedExtendedSum (μ ↾ (R ‘ A)) (R ‘ A) (ν ‘ A) := by
  have hRowB : ∀ A ∈ H, R ‘ A ⊆ B := fun A hA ↦
    mem_power_iff.mp (range_subset_of_mem_function hR _ (value_mem_range hR hA))
  have hRestr : ∀ A ∈ H, μ ↾ (R ‘ A) ∈ (extendedNonnegativeReals : V) ^ (R ‘ A) :=
    fun A hA ↦ restrict_mem_function_of_mapsTo hμ (hRowB A hA) (fun D hD ↦
      range_subset_of_mem_function hμ _ (value_mem_range hμ (hRowB A hA D hD)))
  obtain ⟨ν, hFunc, hDom, hGraph⟩ := replacement_graph_exists_on_of_definableRelation H
    (fun A s ↦ HasIndexedExtendedSum (μ ↾ (R ‘ A)) (R ‘ A) s)
    (by definability) (by
      intro A hA
      obtain ⟨s, hs⟩ := exists_indexedExtendedSum (hRestr A hA)
      exact ⟨s, hs, fun t ht ↦ ht.unique hs⟩)
  have hν : ν ∈ (extendedNonnegativeReals : V) ^ H := by
    have hBase : ν ∈ range ν ^ H := by
      rw [← hDom]
      exact hFunc.mem_function
    apply mem_function_of_mem_function_of_subset hBase
    intro s hs
    obtain ⟨A, hAs⟩ := mem_range_iff.mp hs
    have hA : A ∈ H := hDom ▸ mem_domain_iff.mpr ⟨s, hAs⟩
    exact ((hGraph A hA s).mp hAs).2.1.1
  refine ⟨ν, hν, ?_⟩
  intro A hA
  obtain ⟨s, _, hAs⟩ := exists_of_mem_function hν A hA
  exact (value_eq_of_kpair_mem hν hAs).symm ▸ (hGraph A hA s).mp hAs

end LO.FirstOrder.SetTheory
