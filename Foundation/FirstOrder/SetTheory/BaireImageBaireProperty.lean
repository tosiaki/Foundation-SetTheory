module

public import Foundation.FirstOrder.SetTheory.BaireEnvelope
public import Foundation.FirstOrder.SetTheory.BaireImagePrefixClosures
public import Foundation.FirstOrder.SetTheory.BaireSchemeCategory

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The canonical Baire envelopes of the prefix images, clipped by their
closures, form a definable scheme. A supplied countable basis determines
every envelope, so no family of envelope witnesses is selected. Countable
choice is used only in the category properties of those envelopes. -/
theorem IsContinuousMap.exists_baireEnvelope_prefix_scheme {f T B : V}
    (hf : IsContinuousMap f (baireSpace : V) T) (hT : IsTopologicalSpace T)
    (hCC : HasCountableChoice V) (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V)) :
    ∃ G ∈ (℘ (Topology.space T)) ^ (denseSequencePrefixParameters : V),
      (∀ p ∈ (denseSequencePrefixParameters : V), HasBaireProperty T (G ‘ p)) ∧
      (∀ p ∈ (denseSequencePrefixParameters : V), bairePrefixImage f p ⊆ G ‘ p) ∧
      (∀ p ∈ (denseSequencePrefixParameters : V),
        G ‘ p ⊆ closure T (bairePrefixImage f p)) ∧
      ∀ p ∈ (denseSequencePrefixParameters : V), ∀ D,
        D ⊆ (G ‘ p) \ bairePrefixImage f p → HasBaireProperty T D → IsMeager T D := by
  let C : V → V := fun p ↦
    baireEnvelope T B (bairePrefixImage f p) ∩ closure T (bairePrefixImage f p)
  have hCd : ℒₛₑₜ-function₁[V] C := by
    dsimp [C]
    definability
  have hImageSpace p : bairePrefixImage f p ⊆ Topology.space T :=
    image_subset_of_mem_function hf.1
  have hEnvelope p : IsBaireEnvelope T (bairePrefixImage f p)
      (baireEnvelope T B (bairePrefixImage f p)) :=
    baireEnvelope_isBaireEnvelope hT hCC hBasis hCount (hImageSpace p)
  have hCBP p : HasBaireProperty T (C p) :=
    (hEnvelope p).2.1.inter hT (hT.closure_isClosed.hasBaireProperty hT)
  obtain ⟨G, hGBP, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (denseSequencePrefixParameters : V) (bairePropertySets T) C hCd
    (fun p _hp ↦ mem_bairePropertySets.mpr (hCBP p))
  have hValue p hp : G ‘ p = C p :=
    value_eq_of_kpair_mem hGBP ((hGraph p hp _).mpr rfl)
  have hG : G ∈ (℘ (Topology.space T)) ^ (denseSequencePrefixParameters : V) :=
    mem_function_of_mem_function_of_subset hGBP (fun U hU ↦
      mem_power_iff.mpr (mem_bairePropertySets.mp hU).1)
  refine ⟨G, hG, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hValue p hp]
    exact hCBP p
  · intro p hp x hx
    rw [hValue p hp]
    exact mem_inter_iff.mpr ⟨(hEnvelope p).1 x hx,
      hT.subset_closure x (mem_inter_iff.mpr ⟨hx, hImageSpace p x hx⟩)⟩
  · intro p hp x hx
    rw [hValue p hp] at hx
    exact (mem_inter_iff.mp hx).2
  · intro p hp D hD hDBP
    apply (hEnvelope p).2.2 D ?_ hDBP
    intro x hx
    obtain ⟨hxG, hxNot⟩ := mem_sdiff_iff.mp (hD x hx)
    rw [hValue p hp] at hxG
    exact mem_sdiff_iff.mpr ⟨(mem_inter_iff.mp hxG).1, hxNot⟩

/-- A continuous Baire-space image has the Baire property in a Hausdorff
space with a supplied countable basis. The dropouts of its canonical
envelope scheme are meager, and least-child recursion covers the excess
of the root envelope by their countable union. No Baire-space or
completeness assumption is needed. -/
theorem IsContinuousMap.range_hasBaireProperty_of_countable_basis {f T B : V}
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hCC : HasCountableChoice V) (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V)) :
    HasBaireProperty T (range f) := by
  obtain ⟨G, hG, hBP, hLower, hUpper, hMinimal⟩ :=
    hf.exists_baireEnvelope_prefix_scheme hT hCC hBasis hCount
  have hFun : f ∈ (Topology.space T) ^ ((ω : V) ^ (ω : V)) := by
    simpa only [baireSpace_carrier_eq] using hf.1
  have hDrop : ∀ p ∈ (denseSequencePrefixParameters : V),
      IsMeager T (baireSchemeDropout (Topology.space T) G p) := by
    intro p hp
    apply hMinimal p hp _ ?_ (hasBaireProperty_baireSchemeDropout hT hCC hG hBP hp)
    intro x hx
    obtain ⟨hxG, hxNotChild⟩ := mem_sdiff_iff.mp hx
    exact mem_sdiff_iff.mpr ⟨hxG, fun hxImage ↦
      hxNotChild (bairePrefixImage_subset_childUnion hFun hp hLower x hxImage)⟩
  have hSuslin := hasBaireProperty_suslin_of_meager_dropouts hT hCC hG hBP hDrop
  have hEq := hf.suslinOperation_eq_range_of_prefix_images hT hHaus hG hLower hUpper
  exact hEq ▸ hSuslin

/-- Under countable choice, every continuous image of Baire space in a
second-countable Hausdorff space has the Baire property. Neither full nor
dependent choice, nor the Baire-space property of the target, is assumed. -/
theorem IsContinuousMap.range_hasBaireProperty {f T : V}
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hSecond : IsSecondCountable T) (hCC : HasCountableChoice V) :
    HasBaireProperty T (range f) := by
  obtain ⟨B, hCount, hBasis⟩ := hSecond.exists_countable_basis
  exact hf.range_hasBaireProperty_of_countable_basis hT hHaus hCC hBasis hCount

/-- The set-level form: a continuous Baire image in a second-countable
Hausdorff space belongs to its Baire-property sigma algebra. -/
theorem IsSecondCountable.hasBaireProperty_of_baireImage {T A : V}
    (hSecond : IsSecondCountable T) (hT : IsTopologicalSpace T)
    (hHaus : IsHausdorff T) (hCC : HasCountableChoice V)
    (hImage : ∃ f, IsContinuousMap f (baireSpace : V) T ∧ range f = A) :
    HasBaireProperty T A := by
  obtain ⟨f, hf, rfl⟩ := hImage
  exact hf.range_hasBaireProperty hT hHaus hSecond hCC

end LO.FirstOrder.SetTheory

