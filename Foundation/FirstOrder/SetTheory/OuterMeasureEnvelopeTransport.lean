module

public import Foundation.FirstOrder.SetTheory.OuterMeasureImageTransport
public import Foundation.FirstOrder.SetTheory.UltrafilterPushforward

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A surjective internal function maps a bounded preimage back to the
original subset of its target. No inverse function or choice is needed. -/
theorem image_filterPreimage_eq_of_range_eq {e X Y A : V}
    (he : e ∈ Y ^ X) (hOnto : range e = Y) (hA : A ⊆ Y) :
    e “ (filterPreimage e X A) = A := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
    have hxA := (mem_sep_iff.mp hx).2
    rwa [value_eq_of_kpair_mem he hxy] at hxA
  · intro hy
    have hyRange : y ∈ range e := hOnto.symm ▸ hA y hy
    obtain ⟨x, hxy⟩ := mem_range_iff.mp hyRange
    exact mem_image_iff.mpr ⟨x, mem_sep_iff.mpr
      ⟨(mem_of_mem_functions he hxy).1, (value_eq_of_kpair_mem he hxy).symm ▸ hy⟩, hxy⟩

/-- For an image pullback along a bijection, measurability also transports
forward. Surjectivity supplies every target test set as a definable image. -/
theorem IsOuterMeasureOn.measurable_bijective_image {ν ρ X Y e A : V}
    (_hρ : IsOuterMeasureOn ρ X) (he : Bijective e X Y)
    (hVal : ∀ C ⊆ X, ρ ‘ C = ν ‘ (e “ C))
    (hA : IsOuterMeasureMeasurable ρ X A) :
    IsOuterMeasureMeasurable ν Y (e “ A) := by
  refine ⟨image_subset_of_mem_function he.1, ?_⟩
  intro E hE
  have hPre : filterPreimage e X E ⊆ X := fun x hx ↦ (mem_sep_iff.mp hx).1
  have hImage := image_filterPreimage_eq_of_range_eq he.1 he.2.2 hE
  have hSplit := hA.2 (filterPreimage e X E) hPre
  rw [hVal _ hPre,
    hVal _ (fun x hx ↦ hPre x (mem_inter_iff.mp hx).1),
    hVal _ (fun x hx ↦ hPre x (mem_sdiff_iff.mp hx).1),
    image_inter_eq_of_injective he.2.1, image_sdiff_eq_of_injective he.2.1,
    hImage] at hSplit
  exact hSplit

/-- Arbitrary-set measurable envelopes pull back along a bijective
image-value transport. Only measurable subsets of the excess are asserted
null; no measurability of the original set or the excess is assumed. -/
theorem IsOuterMeasureOn.exists_measurableEnvelope_of_bijective_image
    {ν ρ X Y e A : V} (hρ : IsOuterMeasureOn ρ X) (he : Bijective e X Y)
    (hVal : ∀ C ⊆ X, ρ ‘ C = ν ‘ (e “ C))
    (hEnvelope : ∀ C ⊆ Y, ∃ U, C ⊆ U ∧ IsOuterMeasureMeasurable ν Y U ∧
      ∀ D, IsOuterMeasureMeasurable ν Y D → D ⊆ U \ C → ν ‘ D = realZero)
    (hA : A ⊆ X) :
    ∃ U, A ⊆ U ∧ IsOuterMeasureMeasurable ρ X U ∧
      ∀ D, IsOuterMeasureMeasurable ρ X D → D ⊆ U \ A → ρ ‘ D = realZero := by
  obtain ⟨U, hAU, hUMeas, hGap⟩ := hEnvelope (e “ A) (image_subset_of_mem_function he.1)
  let W := filterPreimage e X U
  have hWX : W ⊆ X := fun x hx ↦ (mem_sep_iff.mp hx).1
  have hImage : (e “ W) = U := image_filterPreimage_eq_of_range_eq he.1 he.2.2 hUMeas.1
  have hWMeas : IsOuterMeasureMeasurable ρ X W := by
    apply hρ.measurable_of_injective_image he.1 he.2.1 hVal hWX
    rwa [hImage]
  refine ⟨W, ?_, hWMeas, ?_⟩
  · intro x hx
    obtain ⟨y, _, hxy⟩ := exists_of_mem_function he.1 x (hA x hx)
    exact mem_sep_iff.mpr ⟨hA x hx,
      (value_eq_of_kpair_mem he.1 hxy).symm ▸ hAU y (mem_image_iff.mpr ⟨x, hx, hxy⟩)⟩
  · intro D hD hDP
    rw [hVal D hD.1]
    apply hGap (e “ D) (hρ.measurable_bijective_image he hVal hD)
    have hImageSub : (e “ D) ⊆ (e “ (W \ A)) := image_mono hDP
    rw [image_sdiff_eq_of_injective he.2.1, hImage] at hImageSub
    exact hImageSub

end LO.FirstOrder.SetTheory
