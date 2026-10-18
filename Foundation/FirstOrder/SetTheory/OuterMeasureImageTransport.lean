module

public import Foundation.FirstOrder.SetTheory.OuterMeasure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem image_union_eq (e A C : V) : (e “ (A ∪ C)) = (e “ A) ∪ (e “ C) := by
  ext y
  simp only [mem_image_iff, mem_union_iff]
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact hx.elim (fun hx ↦ Or.inl ⟨x, hx, hxy⟩) (fun hx ↦ Or.inr ⟨x, hx, hxy⟩)
  · rintro (⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩) <;> exact ⟨x, by tauto, hxy⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem image_inter_eq_of_injective {e A C : V} (he : Injective e) :
    (e “ (A ∩ C)) = (e “ A) ∩ (e “ C) := by
  ext y
  constructor
  · rintro hy
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
    exact mem_inter_iff.mpr ⟨mem_image_iff.mpr ⟨x, (mem_inter_iff.mp hx).1, hxy⟩,
      mem_image_iff.mpr ⟨x, (mem_inter_iff.mp hx).2, hxy⟩⟩
  · intro hy
    obtain ⟨ha, hc⟩ := mem_inter_iff.mp hy
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp ha
    obtain ⟨z, hz, hzy⟩ := mem_image_iff.mp hc
    have heq := he x z y hxy hzy
    exact mem_image_iff.mpr ⟨x, mem_inter_iff.mpr ⟨hx, heq.symm ▸ hz⟩, hxy⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem image_sdiff_eq_of_injective {e A C : V} (he : Injective e) :
    (e “ (A \ C)) = (e “ A) \ (e “ C) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
    obtain ⟨hxA, hxNot⟩ := mem_sdiff_iff.mp hx
    refine mem_sdiff_iff.mpr ⟨mem_image_iff.mpr ⟨x, hxA, hxy⟩, ?_⟩
    intro hyC
    obtain ⟨z, hz, hzy⟩ := mem_image_iff.mp hyC
    exact hxNot ((he x z y hxy hzy).symm ▸ hz)
  · intro hy
    obtain ⟨hyA, hyNot⟩ := mem_sdiff_iff.mp hy
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hyA
    exact mem_image_iff.mpr ⟨x, mem_sdiff_iff.mpr ⟨hx,
      fun hxC ↦ hyNot (mem_image_iff.mpr ⟨x, hxC, hxy⟩)⟩, hxy⟩

/-- Pull an outer measure back by taking images under an internal function.
No choice, injectivity, or surjectivity is needed for the outer axioms. -/
theorem IsOuterMeasureOn.exists_imagePullback {ν Y e X : V}
    (hν : IsOuterMeasureOn ν Y) (he : e ∈ Y ^ X) :
    ∃ ρ, IsOuterMeasureOn ρ X ∧ ∀ A ⊆ X, ρ ‘ A = ν ‘ (e “ A) := by
  obtain ⟨ρ, hρ, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (℘ X) extendedNonnegativeReals (fun A ↦ ν ‘ (e “ A)) (by definability)
    (fun A _ ↦ hν.value_mem (image_subset_of_mem_function he))
  have hVal : ∀ A ⊆ X, ρ ‘ A = ν ‘ (e “ A) := fun A hA ↦
    value_eq_of_kpair_mem hρ ((hGraph A (mem_power_iff.mpr hA) _).mpr rfl)
  refine ⟨ρ, ⟨hρ, ?_, ?_, ?_, ?_⟩, hVal⟩
  · rw [hVal ∅ (empty_subset X)]
    have hz : (e “ (∅ : V)) = ∅ := by ext y; simp only [mem_image_iff, not_mem_empty]; tauto
    rw [hz]
    exact hν.2.1
  · intro A hA C hC hAC
    rw [hVal A hA, hVal C hC]
    exact hν.2.2.1 _ (image_subset_of_mem_function he) _
      (image_subset_of_mem_function he) (image_mono hAC)
  · intro A hA C hC
    rw [hVal (A ∪ C) (fun x hx ↦ (mem_union_iff.mp hx).elim (hA x) (hC x)),
      hVal A hA, hVal C hC, image_union_eq]
    exact hν.2.2.2.1 _ (image_subset_of_mem_function he) _ (image_subset_of_mem_function he)
  · intro f hf a s ha hTerms hSum
    obtain ⟨g, hg, hgGraph⟩ := graph_exists_mem_function_of_definableFunction
      (ω : V) (℘ Y) (fun n ↦ e “ (f ‘ n)) (by definability)
      (fun _ _ ↦ mem_power_iff.mpr (image_subset_of_mem_function he))
    have hgVal : ∀ n ∈ (ω : V), g ‘ n = e “ (f ‘ n) :=
      fun n hn ↦ value_eq_of_kpair_mem hg ((hgGraph n hn _).mpr rfl)
    have hUnionX : ⋃ˢ range f ⊆ X := by
      intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      exact mem_power_iff.mp (range_subset_of_mem_function hf A hA) x hxA
    have hUnion : (e “ (⋃ˢ range f)) = ⋃ˢ range g := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
        obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
        obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
        have hn := (mem_of_mem_functions hf hnA).1
        refine mem_sUnion_iff.mpr ⟨g ‘ n, value_mem_range hg hn, ?_⟩
        rw [hgVal n hn]
        exact mem_image_iff.mpr ⟨x, (value_eq_of_kpair_mem hf hnA).symm ▸ hxA, hxy⟩
      · intro hy
        obtain ⟨D, hD, hyD⟩ := mem_sUnion_iff.mp hy
        obtain ⟨n, hnD⟩ := mem_range_iff.mp hD
        have hn := (mem_of_mem_functions hg hnD).1
        have hyImage : y ∈ e “ (f ‘ n) := by
          simpa only [(value_eq_of_kpair_mem hg hnD).symm, hgVal n hn] using hyD
        obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hyImage
        exact mem_image_iff.mpr ⟨x,
          mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn, hx⟩, hxy⟩
    rw [hVal _ hUnionX, hUnion]
    apply hν.2.2.2.2 g hg a s ha ?_ hSum
    intro n hn
    rw [hgVal n hn, ← hVal _ (mem_power_iff.mp
      (range_subset_of_mem_function hf _ (value_mem_range hf hn)))]
    exact hTerms n hn

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Images which are measurable pull back to measurable sets along an
injective map, for any outer measure with the image-value agreement. -/
theorem IsOuterMeasureOn.measurable_of_injective_image {ν ρ Y X e A : V}
    (_hρ : IsOuterMeasureOn ρ X) (he : e ∈ Y ^ X) (hInj : Injective e)
    (hVal : ∀ C ⊆ X, ρ ‘ C = ν ‘ (e “ C)) (hA : A ⊆ X)
    (hImage : IsOuterMeasureMeasurable ν Y (e “ A)) :
    IsOuterMeasureMeasurable ρ X A := by
  refine ⟨hA, ?_⟩
  intro E hE
  rw [hVal E hE, hVal (E ∩ A) (fun x hx ↦ hE x (mem_inter_iff.mp hx).1),
    hVal (E \ A) (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1),
    image_inter_eq_of_injective hInj, image_sdiff_eq_of_injective hInj]
  exact hImage.2 _ (image_subset_of_mem_function he)

end LO.FirstOrder.SetTheory
