module

public import Foundation.FirstOrder.SetTheory.ConstructibleCondensationCaptureBounds
public import Foundation.FirstOrder.SetTheory.ConstructibleElementaryHull

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every constructible subset of an infinite cardinal already appears
below its successor cardinal. Choice is used to obtain the small
elementary hull, not to collapse it or to bound the collapse height. -/
theorem HasChoice.constructibleSubset_mem_hartogsStage (hAC : HasChoice V)
    {κ x : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hxκ : x ⊆ κ) (hx : IsConstructible x) :
    x ∈ constructibleHierarchy (hartogs κ) := by
  obtain ⟨δ, H, hδ, hH, hκH, hxH, hSize⟩ :=
    exists_small_elementary_constructibleHierarchy_containing hAC hκ hω hx
  obtain ⟨β, hβ, _, he⟩ := hH.exists_collapse_stage_mem_hartogs hδ hSize
  apply constructibleHierarchy_subset_of_mem (hartogs_isOrdinal κ) hβ
  rw [← he]
  exact mem_setMembershipCollapse.mpr ⟨x, hxH,
    setMembershipCollapseMap_eq_self_of_subset_transitive hκ.1.toIsTransitive hκH hxH hxκ⟩

end LO.FirstOrder.SetTheory
