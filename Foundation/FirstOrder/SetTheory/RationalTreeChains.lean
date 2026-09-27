module

public import Foundation.FirstOrder.SetTheory.RationalTreePredecessors
public import Foundation.FirstOrder.SetTheory.SuslinInfiniteAntichain

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsRationalLevelSystem.chains_countable {F θ C : V} (h : IsRationalLevelSystem F θ)
    (hAC : HasChoice V) (hC : IsChainOn (inclusionOrder (⋃ˢ range F)) (⋃ˢ range F) C) :
    C ≤# (ω : V) := by
  let D := {β ∈ θ; ∃ f ∈ C, β = domain f}
  let α := ⋃ˢ D
  have hα : IsOrdinal α := IsOrdinal.sUnion (fun β hβ ↦ h.1.of_mem (mem_sep_iff.mp hβ).1)
  have hn f (hf : f ∈ C) := h.union_node (hC.1 f hf)
  have hd f (hf : f ∈ C) : domain f ∈ D := mem_sep_iff.mpr ⟨(hn f hf).2.1, f, hf, rfl⟩
  have hsub f (hf : f ∈ C) : domain f ⊆ α := subset_sUnion_of_mem (hd f hf)
  have hdir : ∀ f ∈ C, ∀ g ∈ C, ∃ a ∈ C, f ⊆ a ∧ g ⊆ a := by
    intro f hf g hg
    rcases hC.2 f hf g hg with hh | hh
    · exact ⟨g, hg, (mem_inclusionOrder.mp hh).2.2, subset_refl _⟩
    · exact ⟨f, hf, subset_refl _, (mem_inclusionOrder.mp hh).2.2⟩
  have hcover : ∀ i, i ∈ α ↔ ∃ f ∈ C, i ∈ domain f := by
    intro i
    constructor
    · intro hi
      obtain ⟨β, hβ, hiβ⟩ := mem_sUnion_iff.mp hi
      obtain ⟨_, f, hf, rfl⟩ := mem_sep_iff.mp hβ
      exact ⟨f, hf, hiβ⟩
    · rintro ⟨f, hf, hi⟩
      exact hsub f hf i hi
  have hu := increasingRationalSequence_sUnion hα (fun f hf ↦ (hn f hf).1) hdir hcover
  have hInto f (hf : f ∈ C) : domain f ∈ succ α := by
    letI := hα
    letI := (hn f hf).1.1
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (hsub f hf))
  obtain ⟨e, he, heg⟩ := graph_exists_mem_function_of_definableFunction C (succ α)
    domain (by definability) hInto
  have hi : Injective e := by
    intro f g β hfβ hgβ
    have hf := (mem_of_mem_functions he hfβ).1
    have hg := (mem_of_mem_functions he hgβ).1
    have hdEq := ((heg f hf β).mp hfβ).symm.trans ((heg g hg β).mp hgβ)
    rcases hC.2 f hf g hg with hh | hh
    · exact function_eq_of_subset (hdEq ▸ (hn f hf).1.2.1) (hn g hg).1.2.1
        (mem_inclusionOrder.mp hh).2.2
    · exact (function_eq_of_subset (hdEq.symm ▸ (hn g hg).1.2.1) (hn f hf).1.2.1
        (mem_inclusionOrder.mp hh).2.2).symm
  exact (show C ≤# succ α from ⟨e, he, hi⟩).trans (hAC.succ_countable hu.domain_countable)

end LO.FirstOrder.SetTheory
