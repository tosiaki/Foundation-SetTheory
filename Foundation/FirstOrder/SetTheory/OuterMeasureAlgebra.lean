module

public import Foundation.FirstOrder.SetTheory.OuterMeasure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsOuterMeasureMeasurable.inter {μ X A C : V}
    (hμ : IsOuterMeasureOn μ X) (hA : IsOuterMeasureMeasurable μ X A)
    (hC : IsOuterMeasureMeasurable μ X C) : IsOuterMeasureMeasurable μ X (A ∩ C) := by
  apply hμ.measurable_of_split_le (fun x hx ↦ hA.1 x (mem_inter_iff.mp hx).1)
  intro E hE
  have hEA : E ∩ A ⊆ X := fun x hx ↦ hE x (mem_inter_iff.mp hx).1
  have hD : (E ∩ A) \ C ⊆ X := fun x hx ↦ hEA x (mem_sdiff_iff.mp hx).1
  have hF : E \ A ⊆ X := fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1
  have hI : (E ∩ A) ∩ C = E ∩ (A ∩ C) := by
    ext x
    simp only [mem_inter_iff]
    tauto
  have hUnion : ((E ∩ A) \ C) ∪ (E \ A) = E \ (A ∩ C) := by
    ext x
    simp only [mem_union_iff, mem_inter_iff, mem_sdiff_iff]
    tauto
  have hBound := hμ.2.2.2.1 ((E ∩ A) \ C) hD (E \ A) hF
  rw [hUnion] at hBound
  have hIR := hμ.value_mem (fun x hx ↦ hE x (mem_inter_iff.mp hx).1 : E ∩ (A ∩ C) ⊆ X)
  have hTotal : μ ‘ E = extendedNonnegativeRealAdd (μ ‘ (E ∩ (A ∩ C)))
      (extendedNonnegativeRealAdd (μ ‘ ((E ∩ A) \ C)) (μ ‘ (E \ A))) := by
    rw [hA.2 E hE, hC.2 (E ∩ A) hEA, hI]
    exact extendedNonnegativeRealAdd_assoc hIR (hμ.value_mem hD) (hμ.value_mem hF)
  rw [hTotal]
  exact extendedNonnegativeRealLE_add_left hIR hBound

theorem IsOuterMeasureMeasurable.union {μ X A C : V}
    (hμ : IsOuterMeasureOn μ X) (hA : IsOuterMeasureMeasurable μ X A)
    (hC : IsOuterMeasureMeasurable μ X C) : IsOuterMeasureMeasurable μ X (A ∪ C) := by
  have h := ((hA.complement hμ).inter hμ (hC.complement hμ)).complement hμ
  have he : X \ ((X \ A) ∩ (X \ C)) = A ∪ C := by
    ext x
    simp only [mem_sdiff_iff, mem_inter_iff, mem_union_iff]
    constructor
    · intro hx
      classical
      by_contra hn
      exact hx.2 ⟨⟨hx.1, fun ha ↦ hn (Or.inl ha)⟩, ⟨hx.1, fun hc ↦ hn (Or.inr hc)⟩⟩
    · intro hx
      rcases hx with hx | hx
      · exact ⟨hA.1 x hx, fun hh ↦ hh.1.2 hx⟩
      · exact ⟨hC.1 x hx, fun hh ↦ hh.2.2 hx⟩
  rwa [he] at h

theorem IsOuterMeasureOn.measurableSets_isAlgebra {μ X : V} (hμ : IsOuterMeasureOn μ X) :
    IsAlgebraOfSubsetsOn (outerMeasureMeasurableSets μ X) X where
  subset_space := fun A hA ↦ (mem_outerMeasureMeasurableSets.mp hA).1
  empty_mem := mem_outerMeasureMeasurableSets.mpr hμ.empty_measurable
  space_mem := mem_outerMeasureMeasurableSets.mpr hμ.space_measurable
  union_mem := fun A hA C hC ↦ mem_outerMeasureMeasurableSets.mpr
    ((mem_outerMeasureMeasurableSets.mp hA).union hμ (mem_outerMeasureMeasurableSets.mp hC))
  inter_mem := fun A hA C hC ↦ mem_outerMeasureMeasurableSets.mpr
    ((mem_outerMeasureMeasurableSets.mp hA).inter hμ (mem_outerMeasureMeasurableSets.mp hC))
  compl_mem := fun A hA ↦ mem_outerMeasureMeasurableSets.mpr
    ((mem_outerMeasureMeasurableSets.mp hA).complement hμ)

end LO.FirstOrder.SetTheory
