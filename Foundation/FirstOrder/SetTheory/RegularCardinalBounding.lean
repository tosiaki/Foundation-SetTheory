module

public import Foundation.FirstOrder.SetTheory.ClubIntersectionHelpers

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A family indexed by a set smaller than the cofinality has supremum
strictly below the limit ordinal. An injection of the index set into the
cofinality supplies a single well-order; no choice family is needed. -/
theorem IsLimitOrdinal.sup_range_mem_of_cardLT_cofinality {κ X f : V}
    (hκ : IsLimitOrdinal κ) (hX : X <# cofinality κ) (hf : f ∈ κ ^ X) :
    ⋃ˢ range f ∈ κ := by
  have hHas := hasCofinalFunction_of_isLimitOrdinal hκ
  obtain ⟨β, hβ, e, he⟩ :=
    exists_small_ordinal_enumeration (cofinality_isOrdinal hHas) hX
  have hg : compose e f ∈ κ ^ β := compose_function he.mem_function hf
  have hRange : range (compose e f) = range f :=
    compose_range_eq_of_range_eq he.mem_function
      (mem_function_range_of_mem_function hf) he.range_eq rfl
  have hNo := not_isCofinal_range_of_mem_function_of_mem_cofinality hκ hβ hg
  have hSupOrd : IsOrdinal (⋃ˢ range f) :=
    IsOrdinal.sUnion (fun y hy ↦ hκ.1.of_mem (range_subset_of_mem_function hf y hy))
  have hSupSub : ⋃ˢ range f ⊆ κ := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.transitive y (range_subset_of_mem_function hf y hy) x hxy
  letI := hκ.1
  letI := hSupOrd
  rcases IsOrdinal.subset_iff.mp hSupSub with heq | hmem
  · apply False.elim
    apply hNo
    exact ⟨range_subset_of_mem_function hg, by simpa only [hRange] using heq⟩
  · exact hmem

/-- The successor of the supremum bounds every value strictly, including
the values of a constant family. Empty index sets are allowed. -/
theorem IsLimitOrdinal.bounded_range_of_cardLT_cofinality {κ X f : V}
    (hκ : IsLimitOrdinal κ) (hX : X <# cofinality κ) (hf : f ∈ κ ^ X) :
    ∃ α ∈ κ, range f ⊆ α := by
  have hSup := hκ.sup_range_mem_of_cardLT_cofinality hX hf
  refine ⟨succ (⋃ˢ range f), hκ.succ_mem hSup, ?_⟩
  intro y hy
  letI := hκ.1.of_mem (range_subset_of_mem_function hf y hy)
  letI := hκ.1.of_mem hSup
  rcases IsOrdinal.subset_iff.mp (subset_sUnion_of_mem hy) with heq | hmem
  · exact mem_succ_iff.mpr (Or.inl heq)
  · exact mem_succ_iff.mpr (Or.inr hmem)

/-- The same bound expressed as a smaller native function codomain. -/
theorem IsLimitOrdinal.function_mem_smaller_base_of_cardLT_cofinality {κ X f : V}
    (hκ : IsLimitOrdinal κ) (hX : X <# cofinality κ) (hf : f ∈ κ ^ X) :
    ∃ α ∈ κ, f ∈ α ^ X := by
  obtain ⟨α, hα, hBound⟩ := hκ.bounded_range_of_cardLT_cofinality hX hf
  exact ⟨α, hα, mem_function_of_mem_function_of_subset
    (mem_function_range_of_mem_function hf) hBound⟩

/-- Regularity bounds the supremum of a family with any small, possibly
nonordinal index set. The limit assumption is explicit because
`IsRegular κ` itself is defined only as `cofinality κ = κ`. -/
theorem IsRegular.sup_range_mem_of_cardLT {κ X f : V}
    (hreg : IsRegular κ) (hκ : IsLimitOrdinal κ)
    (hX : X <# κ) (hf : f ∈ κ ^ X) : ⋃ˢ range f ∈ κ := by
  apply hκ.sup_range_mem_of_cardLT_cofinality (f := f) ?_ hf
  exact hreg.symm ▸ hX

theorem IsRegular.bounded_range_of_cardLT {κ X f : V}
    (hreg : IsRegular κ) (hκ : IsLimitOrdinal κ)
    (hX : X <# κ) (hf : f ∈ κ ^ X) :
    ∃ α ∈ κ, range f ⊆ α := by
  apply hκ.bounded_range_of_cardLT_cofinality (f := f) ?_ hf
  exact hreg.symm ▸ hX

theorem IsRegular.function_mem_smaller_base_of_cardLT {κ X f : V}
    (hreg : IsRegular κ) (hκ : IsLimitOrdinal κ)
    (hX : X <# κ) (hf : f ∈ κ ^ X) :
    ∃ α ∈ κ, f ∈ α ^ X := by
  apply hκ.function_mem_smaller_base_of_cardLT_cofinality (f := f) ?_ hf
  exact hreg.symm ▸ hX

end LO.FirstOrder.SetTheory

