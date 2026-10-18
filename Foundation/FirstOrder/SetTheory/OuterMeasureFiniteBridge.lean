module

public import Foundation.FirstOrder.SetTheory.OuterMeasureLocalization
public import Foundation.FirstOrder.SetTheory.OuterMeasureCountableUnion
public import Foundation.FirstOrder.SetTheory.ExtendedRealSeriesCompatibility

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsOuterMeasureOn.to_finite_of_total_real {μ X : V}
    (hμ : IsOuterMeasureOn μ X) (hFinite : μ ‘ X ∈ (reals : V)) : IsFiniteOuterMeasureOn μ X := by
  have hReal : ∀ A ⊆ X, μ ‘ A ∈ (reals : V) :=
    fun A hA ↦ hμ.value_real_of_subset_finite (subset_refl X) hA hFinite
  have hFun : μ ∈ (reals : V) ^ (℘ X) := by
    apply mem_function.intro
    · intro z hz
      obtain ⟨A, hA, v, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hμ.1 z hz)
      have he := value_eq_of_kpair_mem hμ.1 hz
      exact kpair_mem_iff.mpr ⟨hA, he ▸ hReal A (mem_power_iff.mp hA)⟩
    · exact exists_unique_of_mem_function hμ.1
  refine ⟨hFun, hμ.2.1, ?_, ?_, ?_⟩
  · intro A hA C hC hAC
    exact (hμ.2.2.1 A hA C hC hAC).to_realLE (hReal C hC)
  · intro A hA C hC
    have hh := hμ.2.2.2.1 A hA C hC
    rw [extendedNonnegativeRealAdd_eq_realAdd (hReal A hA) (hReal C hC)] at hh
    exact hh.to_realLE (realAdd_mem_reals (hReal A hA) (hReal C hC))
  · intro f hf a s ha hVal hSum
    exact (hμ.2.2.2.2 f hf a s (mem_extendedSequence_of_nonnegative ha hSum.1)
      hVal hSum.to_extended).to_realLE hSum.mem_reals

theorem IsOuterMeasureOn.measurable_iff_finite_of_total_real {μ X A : V}
    (hμ : IsOuterMeasureOn μ X) (hFinite : μ ‘ X ∈ (reals : V)) :
    IsOuterMeasureMeasurable μ X A ↔ IsCaratheodoryMeasurable μ X A := by
  have hReal : ∀ D ⊆ X, μ ‘ D ∈ (reals : V) :=
    fun D hD ↦ hμ.value_real_of_subset_finite (subset_refl X) hD hFinite
  have hEq : ∀ E ⊆ X,
      extendedNonnegativeRealAdd (μ ‘ (E ∩ A)) (μ ‘ (E \ A)) =
        realAdd (μ ‘ (E ∩ A)) (μ ‘ (E \ A)) := by
    intro E hE
    exact extendedNonnegativeRealAdd_eq_realAdd
      (hReal _ (fun x hx ↦ hE x (mem_inter_iff.mp hx).1))
      (hReal _ (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1))
  constructor
  · intro h
    exact ⟨h.1, fun E hE ↦ (h.2 E hE).trans (hEq E hE)⟩
  · intro h
    exact ⟨h.1, fun E hE ↦ (h.2 E hE).trans (hEq E hE).symm⟩

end LO.FirstOrder.SetTheory
