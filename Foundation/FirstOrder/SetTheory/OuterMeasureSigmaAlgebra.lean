module

public import Foundation.FirstOrder.SetTheory.OuterMeasureFiniteBridge

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- It suffices to check measurability in finite-mass localizations.
Infinite-mass test sets already satisfy the required split inequality. -/
theorem IsOuterMeasureOn.measurable_of_finite_localizations {μ X A : V}
    (hμ : IsOuterMeasureOn μ X) (hA : A ⊆ X)
    (hLocal : ∀ E ⊆ X, μ ‘ E ∈ (reals : V) → ∀ ν,
      IsOuterMeasureOn ν X → (∀ D ⊆ X, ν ‘ D = μ ‘ (E ∩ D)) →
      (∀ D, IsOuterMeasureMeasurable μ X D → IsOuterMeasureMeasurable ν X D) →
      IsCaratheodoryMeasurable ν X A) : IsOuterMeasureMeasurable μ X A := by
  apply hμ.measurable_of_split_le hA
  intro E hE
  rcases mem_extendedNonnegativeReals.mp (hμ.value_mem hE) with hTop | hFinite
  · rw [hTop]
    exact extendedNonnegativeRealLE_infinity (extendedNonnegativeRealAdd_mem
      (hμ.value_mem (fun x hx ↦ hE x (mem_inter_iff.mp hx).1))
      (hμ.value_mem (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1)))
  · obtain ⟨ν, hν, hVal, hTransfer⟩ := hμ.exists_localization hE
    have hMeas := hLocal E hE hFinite.2.1 ν hν hVal hTransfer
    have hEX : E ∩ X = E := by
      ext x
      exact ⟨fun hx ↦ (mem_inter_iff.mp hx).1, fun hx ↦ mem_inter_iff.mpr ⟨hx, hE x hx⟩⟩
    have hDiff : E ∩ (X \ A) = E \ A := by
      ext x
      simp only [mem_inter_iff, mem_sdiff_iff]
      exact ⟨fun hx ↦ ⟨hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1, hE x hx.1, hx.2⟩⟩
    have hh := hMeas.2 X (subset_refl X)
    rw [hVal X (subset_refl X), hEX, hVal (X ∩ A)
      (fun x hx ↦ (mem_inter_iff.mp hx).1), hVal (X \ A)
      (fun x hx ↦ (mem_sdiff_iff.mp hx).1), ← inter_assoc, hEX, hDiff] at hh
    rw [extendedNonnegativeRealAdd_eq_realAdd
      (hμ.value_real_of_subset_finite hE (fun x hx ↦ (mem_inter_iff.mp hx).1) hFinite.2.1)
      (hμ.value_real_of_subset_finite hE (fun x hx ↦ (mem_sdiff_iff.mp hx).1) hFinite.2.1), ← hh]
    exact extendedNonnegativeRealLE_refl (hμ.value_mem hE)

theorem IsOuterMeasureOn.measurableSets_isSigmaAlgebra {μ X : V}
    (hμ : IsOuterMeasureOn μ X) :
    IsSigmaAlgebraOfSubsetsOn (outerMeasureMeasurableSets μ X) X := by
  refine ⟨hμ.measurableSets_isAlgebra, ?_⟩
  intro H hH hCount
  apply mem_outerMeasureMeasurableSets.mpr
  have hHX : ⋃ˢ H ⊆ X := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact (mem_outerMeasureMeasurableSets.mp (hH A hA)).1 x hxA
  apply hμ.measurable_of_finite_localizations hHX
  intro E hE hFinite ν hν hVal hTransfer
  have hEX : E ∩ X = E := by
    ext x
    exact ⟨fun hx ↦ (mem_inter_iff.mp hx).1, fun hx ↦ mem_inter_iff.mpr ⟨hx, hE x hx⟩⟩
  have hνFinite : ν ‘ X ∈ (reals : V) := by rw [hVal X (subset_refl X), hEX]; exact hFinite
  have hB := (hν.to_finite_of_total_real hνFinite).measurableSets_isSigmaAlgebra
  apply mem_caratheodoryMeasurableSets.mp
  apply hB.2 H ?_ hCount
  intro A hA
  apply mem_caratheodoryMeasurableSets.mpr
  exact (hν.measurable_iff_finite_of_total_real hνFinite).mp
    (hTransfer A (mem_outerMeasureMeasurableSets.mp (hH A hA)))

end LO.FirstOrder.SetTheory
