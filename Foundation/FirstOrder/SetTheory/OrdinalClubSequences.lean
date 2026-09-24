module

public import Foundation.FirstOrder.SetTheory.OrdinalClub

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Enumerating A intersect delta in its inherited well-order witnesses closure.
This direction does not require regularity or choice. -/
theorem IsClosedUnderShortIncreasingSuprema.closed {A κ : V}
    (hA : IsClosedUnderShortIncreasingSuprema A κ) (hκ : IsOrdinal κ) : IsClosedInOrdinal A κ := by
  refine ⟨hκ, hA.1, ?_⟩
  intro δ hδ hLim
  let H := A ∩ δ
  have hHδ : H ⊆ δ := fun x hx ↦ (mem_inter_iff.mp hx).2
  have hHA : H ⊆ A := fun x hx ↦ (mem_inter_iff.mp hx).1
  letI := hLim.1
  let hwo : IsWellOrderOn (IsOrdinal.memRelOn H) H :=
    IsOrdinal.wellOrderOn_memRelOn_subset (α := δ) hHδ
  let β := Ordinal.wellOrderTypeVal (IsOrdinal.memRelOn H) H hwo
  have hβord : IsOrdinal β := (Ordinal.wellOrderTypeVal_spec (IsOrdinal.memRelOn H) H hwo).1
  letI := hβord
  obtain ⟨f, hf⟩ := Ordinal.wellOrderType_isOrderIso (S := IsOrdinal.memRelOn H) (Y := H) (hSwo := hwo)
  have hβδ : β ⊆ δ := wellOrderTypeVal_memRelOn_subset_subset hHδ
  have hβκ : β ∈ κ := by
    rcases IsOrdinal.subset_iff.mp hβδ with he | hm
    · exact he.symm ▸ hδ
    · exact hκ.transitive δ hδ β hm
  have hfCof : IsCofinalFunction f β δ := hf.isCofinalFunction_of_isCofinal ⟨hHδ, hLim.2.2⟩
  have hβne : β ≠ 0 := by
    intro he
    have hRange : range f = ∅ := by
      apply mem_ext
      intro y
      constructor
      · intro hy
        obtain ⟨i, hiy⟩ := mem_range_iff.mp hy
        have hi := (mem_of_mem_functions hf.mem_function hiy).1
        change i ∈ β at hi
        simpa [he, zero_def] using hi
      · intro hy
        exact (not_mem_empty hy).elim
    apply hLim.2.1
    simpa [hRange, zero_def] using hfCof.2.2.symm
  have hfA : IsStrictIncreasingFunction f β A :=
    ⟨mem_function_of_mem_function_of_subset hf.mem_function hHA, hfCof.1.2⟩
  exact hfCof.2.2 ▸ hA.2 β hβκ hβne f hfA

theorem closedInOrdinal_iff_shortIncreasingSuprema {A κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ⊆ κ) :
    IsClosedInOrdinal A κ ↔ IsClosedUnderShortIncreasingSuprema A κ :=
  ⟨fun hA ↦ hA.shortIncreasingSuprema hκ hreg hω, fun hA ↦ hA.closed hκ.1⟩

end LO.FirstOrder.SetTheory
