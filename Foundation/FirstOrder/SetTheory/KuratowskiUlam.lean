module

public import Foundation.FirstOrder.SetTheory.ProductMeagerSections
public import Foundation.FirstOrder.SetTheory.ProductOpenMeagerSections
public import Foundation.FirstOrder.SetTheory.BaireProperty

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Kuratowski--Ulam in its meager-section form, with a supplied countable
basis for the second factor. Countable choice is explicit, and full choice
is not assumed. The open-rectangle argument even avoids a Baire-space
assumption on either factor. The Baire property of A is essential for the
reverse implication; the forward implication holds for every meager A. -/
theorem HasBaireProperty.meager_iff_nonmeager_sections_meager_of_basis
    {S T A B : V} (hA : HasBaireProperty (binaryProductSpace S T) A)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hCC : HasCountableChoice V) (hBasis : IsBasisFor T B)
    (hCount : B ≤# (ω : V)) :
    IsMeager (binaryProductSpace S T) A ↔
      IsMeager S (nonmeagerProductSections S T A) := by
  classical
  constructor
  · intro hMeager
    exact hMeager.nonmeagerProductSections hS hT hCC hBasis hCount
  · intro hBad
    obtain ⟨O, hO, hError⟩ := hA.2
    have hBadError := hError.nonmeagerProductSections hS hT hCC hBasis hCount
    have hExceptional := hBad.union hBadError
    have hOpenMeager : IsMeager (binaryProductSpace S T) O := by
      apply open_meager_of_sections_meager_off hS hT hCC hBasis hCount hO hExceptional
      intro x hx hxE
      have hNotA : x ∉ nonmeagerProductSections S T A :=
        fun h ↦ hxE (mem_union_iff.mpr (Or.inl h))
      have hNotError : x ∉ nonmeagerProductSections S T (setSymmetricDifference A O) :=
        fun h ↦ hxE (mem_union_iff.mpr (Or.inr h))
      have hSectionA : IsMeager T (productVerticalSection T A x) := by
        by_contra hNot
        exact hNotA (mem_nonmeagerProductSections.mpr ⟨hx, hNot⟩)
      have hSectionError : IsMeager T (productVerticalSection T (setSymmetricDifference A O) x) := by
        by_contra hNot
        exact hNotError (mem_nonmeagerProductSections.mpr ⟨hx, hNot⟩)
      apply (hSectionA.union hSectionError).of_subset
      intro y hy
      obtain ⟨hyT, hxyO⟩ := mem_productVerticalSection.mp hy
      by_cases hxyA : ⟨x, y⟩ₖ ∈ A
      · exact mem_union_iff.mpr (Or.inl (mem_productVerticalSection.mpr ⟨hyT, hxyA⟩))
      · exact mem_union_iff.mpr (Or.inr (mem_productVerticalSection.mpr
          ⟨hyT, mem_setSymmetricDifference.mpr (Or.inr ⟨hxyO, hxyA⟩)⟩))
    apply (hOpenMeager.union hError).of_subset
    intro p hpA
    by_cases hpO : p ∈ O
    · exact mem_union_iff.mpr (Or.inl hpO)
    · exact mem_union_iff.mpr (Or.inr (mem_setSymmetricDifference.mpr (Or.inl ⟨hpA, hpO⟩)))

/-- A Baire-property subset of a product is meager exactly when the first
coordinates with nonmeager vertical sections form a meager set. Only the
second factor needs a countable basis. In particular this applies when the
first factor is a Baire space, without any extra Baire hypothesis on the
second factor. -/
theorem HasBaireProperty.meager_iff_nonmeager_sections_meager
    {S T A : V} (hA : HasBaireProperty (binaryProductSpace S T) A)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hSecond : IsSecondCountable T) (hCC : HasCountableChoice V) :
    IsMeager (binaryProductSpace S T) A ↔
      IsMeager S (nonmeagerProductSections S T A) := by
  obtain ⟨B, hCount, hBasis⟩ := hSecond.exists_countable_basis
  exact hA.meager_iff_nonmeager_sections_meager_of_basis hS hT hCC hBasis hCount

end LO.FirstOrder.SetTheory
