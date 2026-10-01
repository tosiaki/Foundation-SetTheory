module

public import Foundation.FirstOrder.SetTheory.IdealDescendingChains
public import Foundation.FirstOrder.SetTheory.CardinalChoice

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsCardinalCompleteIdealOn.union_range_mem {I X κ D f : V}
    (h : IsCardinalCompleteIdealOn I X κ) (hAC : HasChoice V)
    (hf : f ∈ I ^ D) (hD : D <# κ) : ⋃ˢ (range f) ∈ I := by
  have hr := hAC.range_cardLE hf
  exact h.2 _ (range_subset_of_mem_function hf)
    ⟨hr.trans hD.1, fun hh ↦ hD.2 (hh.trans hr)⟩

theorem IsCardinalCompleteIdealOn.small_set_mem {I X κ A : V}
    (h : IsCardinalCompleteIdealOn I X κ) (hAC : HasChoice V)
    (hs : ∀ x ∈ X, ({x} : V) ∈ I) (hA : A ⊆ X) (hsmall : A <# κ) : A ∈ I := by
  obtain ⟨f, hf, hg⟩ := graph_exists_mem_function_of_definableFunction A I
    (fun x ↦ ({x} : V)) (by definability) (fun x hx ↦ hs x (hA x hx))
  have hu : ⋃ˢ (range f) = A := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
      obtain ⟨y, hyB⟩ := mem_range_iff.mp hB
      have hy := (mem_of_mem_functions hf hyB).1
      have he := (hg y hy B).mp hyB
      exact (mem_singleton_iff.mp (he ▸ hxB)).symm ▸ hy
    · intro hx
      have hp := (hg x hx {x}).mpr rfl
      exact mem_sUnion_iff.mpr ⟨{x}, mem_range_of_kpair_mem hp, mem_singleton_iff.mpr rfl⟩
  exact hu ▸ h.union_range_mem hAC hf hsmall

end LO.FirstOrder.SetTheory
