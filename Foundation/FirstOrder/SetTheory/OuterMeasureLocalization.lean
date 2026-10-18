module

public import Foundation.FirstOrder.SetTheory.OuterMeasureAlgebra

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Localize an outer measure at an arbitrary test set, not necessarily
measurable. This provides a finite-total outer measure when the test set
has finite outer measure. -/
theorem IsOuterMeasureOn.exists_localization {μ X E : V}
    (hμ : IsOuterMeasureOn μ X) (hE : E ⊆ X) :
    ∃ ν, IsOuterMeasureOn ν X ∧ (∀ A ⊆ X, ν ‘ A = μ ‘ (E ∩ A)) ∧
      ∀ A, IsOuterMeasureMeasurable μ X A → IsOuterMeasureMeasurable ν X A := by
  obtain ⟨ν, hν, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (℘ X) extendedNonnegativeReals (fun A ↦ μ ‘ (E ∩ A)) (by definability)
    (fun A _ ↦ hμ.value_mem (fun x hx ↦ hE x (mem_inter_iff.mp hx).1))
  have hVal : ∀ A ⊆ X, ν ‘ A = μ ‘ (E ∩ A) := fun A hA ↦
    value_eq_of_kpair_mem hν ((hGraph A (mem_power_iff.mpr hA) _).mpr rfl)
  have hOuter : IsOuterMeasureOn ν X := by
    refine ⟨hν, ?_, ?_, ?_, ?_⟩
    · rw [hVal ∅ (empty_subset X), inter_empty]
      exact hμ.2.1
    · intro A hA C hC hAC
      rw [hVal A hA, hVal C hC]
      apply hμ.2.2.1 _ (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)
        _ (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)
      exact fun x hx ↦ mem_inter_iff.mpr ⟨(mem_inter_iff.mp hx).1, hAC x (mem_inter_iff.mp hx).2⟩
    · intro A hA C hC
      have hAC : A ∪ C ⊆ X := fun x hx ↦ (mem_union_iff.mp hx).elim (hA x) (hC x)
      rw [hVal _ hAC, hVal A hA, hVal C hC]
      have he : E ∩ (A ∪ C) = (E ∩ A) ∪ (E ∩ C) := by
        ext x
        simp only [mem_inter_iff, mem_union_iff]
        tauto
      rw [he]
      exact hμ.2.2.2.1 _ (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)
        _ (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)
    · intro f hf a s ha hA hSum
      obtain ⟨g, hg, hgGraph⟩ := graph_exists_mem_function_of_definableFunction
        (ω : V) (℘ X) (fun n ↦ E ∩ (f ‘ n)) (by definability)
        (fun n _ ↦ mem_power_iff.mpr (fun x hx ↦ hE x (mem_inter_iff.mp hx).1))
      have hgVal : ∀ n ∈ (ω : V), g ‘ n = E ∩ (f ‘ n) := fun n hn ↦
        value_eq_of_kpair_mem hg ((hgGraph n hn _).mpr rfl)
      have hUnion : ⋃ˢ (range g) = E ∩ ⋃ˢ (range f) := by
        ext x
        constructor
        · intro hx
          obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
          obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
          have hn := (mem_of_mem_functions hg hnC).1
          rw [← value_eq_of_kpair_mem hg hnC, hgVal n hn] at hxC
          obtain ⟨hxE, hxn⟩ := mem_inter_iff.mp hxC
          exact mem_inter_iff.mpr ⟨hxE, mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn, hxn⟩⟩
        · intro hx
          obtain ⟨hxE, hxU⟩ := mem_inter_iff.mp hx
          obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hxU
          obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
          have hn := (mem_of_mem_functions hf hnC).1
          apply mem_sUnion_iff.mpr
          refine ⟨g ‘ n, value_mem_range hg hn, ?_⟩
          rw [hgVal n hn]
          exact mem_inter_iff.mpr ⟨hxE, (value_eq_of_kpair_mem hf hnC).symm ▸ hxC⟩
      have hTerms : ∀ n ∈ (ω : V), a ‘ n = μ ‘ (g ‘ n) := by
        intro n hn
        rw [hA n hn, hgVal n hn, hVal _
          (mem_power_iff.mp (range_subset_of_mem_function hf _ (value_mem_range hf hn)))]
      have hh := hμ.2.2.2.2 g hg a s ha hTerms hSum
      rw [hUnion] at hh
      rw [hVal _ (by
        intro x hx
        obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
        exact mem_power_iff.mp (range_subset_of_mem_function hf C hC) x hxC)]
      exact hh
  refine ⟨ν, hOuter, hVal, ?_⟩
  intro A hA
  refine ⟨hA.1, ?_⟩
  intro D hD
  have hED : E ∩ D ⊆ X := fun x hx ↦ hE x (mem_inter_iff.mp hx).1
  rw [hVal D hD, hVal (D ∩ A) (fun x hx ↦ hD x (mem_inter_iff.mp hx).1),
    hVal (D \ A) (fun x hx ↦ hD x (mem_sdiff_iff.mp hx).1)]
  have hFirst : E ∩ (D ∩ A) = (E ∩ D) ∩ A := by
    ext x
    simp only [mem_inter_iff]
    tauto
  have hSecond : E ∩ (D \ A) = (E ∩ D) \ A := by
    ext x
    simp only [mem_inter_iff, mem_sdiff_iff]
    tauto
  rw [hFirst, hSecond]
  exact hA.2 (E ∩ D) hED

theorem IsOuterMeasureOn.value_real_of_subset_finite {μ X E A : V}
    (hμ : IsOuterMeasureOn μ X) (hE : E ⊆ X) (hA : A ⊆ E)
    (hFinite : μ ‘ E ∈ (reals : V)) : μ ‘ A ∈ (reals : V) :=
  (hμ.2.2.1 A (subset_trans hA hE) E hE hA).finite_of_right_real hFinite

end LO.FirstOrder.SetTheory
