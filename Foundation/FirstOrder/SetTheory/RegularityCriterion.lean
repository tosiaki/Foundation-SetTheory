module

public import Foundation.FirstOrder.SetTheory.Cardinal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- For a limit ordinal, regularity is exactly the absence of a cofinal
map with a smaller ordinal domain. This avoids transporting the default
value of the totalized cofinality operation. -/
theorem IsLimitOrdinal.isRegular_iff_no_short_cofinalFunction {κ : V}
    (hκ : IsLimitOrdinal κ) :
    IsRegular κ ↔ ∀ β ∈ κ, ∀ f : V, ¬ IsCofinalFunction f β κ := by
  have hHas := hasCofinalFunction_of_isLimitOrdinal hκ
  constructor
  · intro hr β hβ f hf
    have hSub := cofinality_least hHas (hκ.1.of_mem hβ) ⟨f, hf⟩
    rw [hr] at hSub
    exact mem_irrefl β (hSub β hβ)
  · intro hNo
    letI := hκ.1
    letI := cofinality_isOrdinal hHas
    rcases IsOrdinal.subset_iff.mp (cofinality_subset_of_isLimitOrdinal hκ) with he | hm
    · exact he
    · obtain ⟨f, hf⟩ := cofinality_hasFunction hHas
      exact False.elim (hNo _ hm f hf)

end LO.FirstOrder.SetTheory
