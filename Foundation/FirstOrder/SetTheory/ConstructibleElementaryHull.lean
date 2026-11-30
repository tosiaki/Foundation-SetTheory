module

public import Foundation.FirstOrder.SetTheory.ConstructibleClass
public import Foundation.FirstOrder.SetTheory.InternalSetSmallReflection

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A small set of constructible parameters is contained in a small elementary
substructure of an arbitrarily late limit stage of L.  Elementarity here is
uniform over all native formula codes, as required for condensation. -/
theorem exists_small_elementary_constructibleHierarchy_above (hAC : HasChoice V)
    {κ S α : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hS : ∀ x ∈ S, IsConstructible x) (hSize : S ≤# κ) (hα : IsOrdinal α) :
    ∃ θ H : V, IsLimitOrdinal θ ∧ α ∈ θ ∧
      IsInternalSetElementarySubset H (constructibleHierarchy θ) ∧ S ⊆ H ∧ H ≤# κ := by
  obtain ⟨θ, hθ, hαθ, hSθ, _⟩ :=
    exists_constructibleHierarchy_reflecting_formula_family_limit [] S hα hS
  obtain ⟨H, hSH, hHS, hElem⟩ := exists_internalSet_small_elementary_subset hAC hSθ
  exact ⟨θ, H, hθ, hαθ, hElem, hSH,
    hHS.trans (hAC.union_cardLE_of_bound hκ hωκ hSize (cardLE_of_subset hωκ))⟩

/-- Keep every ordinal below an infinite cardinal as well as a designated
constructible parameter in the hull, without increasing its cardinality. -/
theorem exists_small_elementary_constructibleHierarchy_containing (hAC : HasChoice V)
    {κ x : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hx : IsConstructible x) :
    ∃ θ H : V, IsLimitOrdinal θ ∧ IsInternalSetElementarySubset H (constructibleHierarchy θ) ∧
      κ ⊆ H ∧ x ∈ H ∧ H ≤# κ := by
  have hSeed : ∀ t ∈ insert x κ, IsConstructible t := by
    intro t ht
    rcases mem_insert.mp ht with heq | htκ
    · exact heq.symm ▸ hx
    · exact isConstructible_of_isOrdinal (hκ.1.of_mem htκ)
  have hSize : insert x κ ≤# κ := hAC.union_cardLE_of_bound hκ hωκ
    ((IsFinite.singleton x).cardLE_of_omega_subset hωκ) (cardLE_of_subset (subset_refl _))
  obtain ⟨θ, H, hθ, _, hElem, hSeedH, hHκ⟩ :=
    exists_small_elementary_constructibleHierarchy_above hAC hκ hωκ hSeed hSize hκ.1
  exact ⟨θ, H, hθ, hElem, fun t ht ↦ hSeedH t (mem_insert.mpr (Or.inr ht)),
    hSeedH x (mem_insert.mpr (Or.inl rfl)), hHκ⟩

end LO.FirstOrder.SetTheory
