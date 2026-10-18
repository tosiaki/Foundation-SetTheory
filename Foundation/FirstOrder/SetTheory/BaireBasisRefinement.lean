module

public import Foundation.FirstOrder.SetTheory.BaireProperty

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Every open set is the union of the basis elements contained in it.
This identity uses pointwise refinement, not any selection of witnesses. -/
theorem IsBasisFor.sUnion_subfamily_eq_of_open {T B O : V}
    (hBasis : IsBasisFor T B) (hO : O ∈ Topology.topology T) :
    ⋃ˢ {U ∈ B; U ⊆ O} = O := by
  ext x
  constructor
  · intro hx
    obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp hx
    exact (mem_sep_iff.mp hU).2 x hxU
  · intro hx
    obtain ⟨U, hUB, hxU, hUO⟩ := hBasis.exists_subset_of_open hO hx
    exact mem_sUnion_iff.mpr ⟨U, mem_sep_iff.mpr ⟨hUB, hUO⟩, hxU⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- A nonmeager open set contains a nonmeager member of a countable basis.
Otherwise its contained basis subfamily would be a countable union of
meager sets. Countable-union closure uses the displayed countable choice. -/
theorem IsBasisFor.exists_nonmeager_subset_of_open {T B O : V}
    (hBasis : IsBasisFor T B) (hCC : HasCountableChoice V)
    (hCount : B ≤# (ω : V)) (hO : O ∈ Topology.topology T)
    (hNotO : ¬ IsMeager T O) :
    ∃ U ∈ B, U ⊆ O ∧ ¬ IsMeager T U := by
  classical
  let H : V := {U ∈ B; U ⊆ O}
  have hHCount : H ≤# (ω : V) :=
    (cardLE_of_subset (show H ⊆ B from sep_subset)).trans hCount
  have hCover : ⋃ˢ H = O := hBasis.sUnion_subfamily_eq_of_open hO
  by_contra hNo
  have hEach : ∀ U ∈ H, IsMeager T U := by
    intro U hU
    by_contra hNotU
    obtain ⟨hUB, hUO⟩ := mem_sep_iff.mp hU
    exact hNo ⟨U, hUB, hUO, hNotU⟩
  exact hNotO (hCover ▸ isMeager_sUnion hCC hHCount hEach)

/-- Every nonmeager set with the Baire property is comeager on a nonmeager
basis element, in the precise sense that U minus A is meager. No Baire-space
assumption is needed. The Baire-property hypothesis is essential here;
the assertion is not made for arbitrary nonmeager subsets. -/
theorem HasBaireProperty.exists_nonmeager_basis_refinement {T B A : V}
    (hA : HasBaireProperty T A) (_hT : IsTopologicalSpace T)
    (hCC : HasCountableChoice V) (hBasis : IsBasisFor T B)
    (hCount : B ≤# (ω : V)) (hNotA : ¬ IsMeager T A) :
    ∃ U ∈ B, ¬ IsMeager T U ∧ IsMeager T (U \ A) := by
  classical
  obtain ⟨O, hO, hDiff⟩ := hA.2
  have hNotO : ¬ IsMeager T O := by
    intro hMeagerO
    apply hNotA
    apply (hMeagerO.union hDiff).of_subset
    intro x hxA
    by_cases hxO : x ∈ O
    · exact mem_union_iff.mpr (Or.inl hxO)
    · exact mem_union_iff.mpr (Or.inr (mem_setSymmetricDifference.mpr (Or.inl ⟨hxA, hxO⟩)))
  obtain ⟨U, hUB, hUO, hNotU⟩ := hBasis.exists_nonmeager_subset_of_open hCC hCount hO hNotO
  refine ⟨U, hUB, hNotU, hDiff.of_subset ?_⟩
  intro x hx
  obtain ⟨hxU, hxNotA⟩ := mem_sdiff_iff.mp hx
  exact mem_setSymmetricDifference.mpr (Or.inr ⟨hUO x hxU, hxNotA⟩)

/-- Second countability supplies one countable basis that refines every
nonmeager Baire-property set modulo meager error. The basis is chosen once;
there is no choice of a refinement simultaneously for all such subsets. -/
theorem IsSecondCountable.exists_countable_nonmeager_refinement_basis {T : V}
    (hSecond : IsSecondCountable T) (hT : IsTopologicalSpace T)
    (hCC : HasCountableChoice V) :
    ∃ B, B ≤# (ω : V) ∧ IsBasisFor T B ∧
      ∀ A, HasBaireProperty T A → ¬ IsMeager T A →
        ∃ U ∈ B, ¬ IsMeager T U ∧ IsMeager T (U \ A) := by
  obtain ⟨B, hCount, hBasis⟩ := hSecond.exists_countable_basis
  exact ⟨B, hCount, hBasis, fun A hA hNotA ↦
    hA.exists_nonmeager_basis_refinement hT hCC hBasis hCount hNotA⟩

end LO.FirstOrder.SetTheory
