module

public import Foundation.FirstOrder.SetTheory.SemiringFiniteSeparation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Removing a finite union of source sets from a source set leaves a finite
disjoint union of source sets. Intermediate unions need not lie in the semiring. -/
theorem IsSemiringOfSubsetsOn.exists_finite_difference_sUnion_partition
    {B X C H : V} (hB : IsSemiringOfSubsetsOn B X) (hC : C ∈ B)
    (hH : IsFinite H) (hHB : H ⊆ B) :
    ∃ D, IsFinitePartitionIn B (C \ ⋃ˢ H) D := by
  obtain ⟨G, hG, hSep⟩ := hB.exists_finite_separating_partition hC hH hHB
  let D : V := {P ∈ G; ∀ A ∈ H, ∀ x ∈ P, x ∉ A}
  have hDG : D ⊆ G := fun P hP ↦ (mem_sep_iff.mp hP).1
  refine ⟨D, ⟨fun P hP ↦ hG.1 P (hDG P hP),
    IsFinite.of_subset hDG hG.2.1, ?_,
    fun P hP Q hQ hne ↦ hG.2.2.2 P (hDG P hP) Q (hDG Q hQ) hne⟩⟩
  ext x
  constructor
  · intro hx
    obtain ⟨P, hP, hxP⟩ := mem_sUnion_iff.mp hx
    refine mem_sdiff_iff.mpr ⟨hG.2.2.1 ▸
      mem_sUnion_iff.mpr ⟨P, hDG P hP, hxP⟩, ?_⟩
    intro hxH
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxH
    exact (mem_sep_iff.mp hP).2 A hA x hxP hxA
  · intro hx
    obtain ⟨hxC, hxH⟩ := mem_sdiff_iff.mp hx
    obtain ⟨P, hP, hxP⟩ := mem_sUnion_iff.mp (hG.2.2.1.symm ▸ hxC)
    refine mem_sUnion_iff.mpr ⟨P, mem_sep_iff.mpr ⟨hP, ?_⟩, hxP⟩
    intro A hA
    rcases hSep A hA P hP with hIn | hOut
    · exact False.elim (hxH (mem_sUnion_iff.mpr ⟨A, hA, hIn x hxP⟩))
    · exact hOut

end LO.FirstOrder.SetTheory
