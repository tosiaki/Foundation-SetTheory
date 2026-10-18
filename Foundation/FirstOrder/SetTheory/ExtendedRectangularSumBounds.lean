module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteSumComparison

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every running sum is bounded by the full extended series sum. -/
theorem IsExtendedNonnegativePartialSumSequence.le_sum {a p s n : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hs : HasExtendedNonnegativeSum a s) (hn : n ∈ (ω : V)) :
    extendedNonnegativeRealLE (p ‘ n) s := by
  obtain ⟨q, hq, hSup⟩ := hs
  rw [hp.value_unique hq n hn]
  exact hSup.1.2 _ (value_mem_range hq.2.1 hn)

/-- A finite rectangle in a nonnegative double sequence is bounded by
the sum of the row costs. The witnesses P give the running sums of the
rows; the bound is valid for finite or infinite total costs. -/
theorem rectangularPartialSum_le {A P c b r s m k : V}
    (hRows : ∀ i ∈ (ω : V), IsExtendedNonnegativePartialSumSequence (A ‘ i) (P ‘ i))
    (hCosts : ∀ i ∈ (ω : V), HasExtendedNonnegativeSum (A ‘ i) (c ‘ i))
    (hTotal : HasExtendedNonnegativeSum c s)
    (hRect : IsExtendedNonnegativePartialSumSequence b r)
    (hm : m ∈ (ω : V)) (hk : k ∈ (ω : V))
    (hTerms : ∀ i ∈ m, b ‘ i = (P ‘ i) ‘ k) :
    extendedNonnegativeRealLE (r ‘ m) s := by
  obtain ⟨q, hq, hSup⟩ := hTotal
  have hBound : extendedNonnegativeRealLE (r ‘ m) (q ‘ m) := by
    apply hRect.prefix_mono hq hm
    intro i hi
    rw [hTerms i hi]
    have hiω := IsOrdinal.ω.transitive _ hm _ hi
    exact (hRows i hiω).le_sum (hCosts i hiω) hk
  exact extendedNonnegativeRealLE_trans hBound
    (hSup.1.2 _ (value_mem_range hq.2.1 hm))

/-- The finite-rectangle sums can be constructed internally in ZF.
No countable selection of partial-sum witnesses is made here: the row
running sums are explicit input data. -/
theorem exists_rectangularPartialSums {A P c s k : V}
    (hRows : ∀ i ∈ (ω : V), IsExtendedNonnegativePartialSumSequence (A ‘ i) (P ‘ i))
    (hCosts : ∀ i ∈ (ω : V), HasExtendedNonnegativeSum (A ‘ i) (c ‘ i))
    (hTotal : HasExtendedNonnegativeSum c s) (hk : k ∈ (ω : V)) :
    ∃ b r, IsExtendedNonnegativePartialSumSequence b r ∧
      (∀ i ∈ (ω : V), b ‘ i = (P ‘ i) ‘ k) ∧
      ∀ m ∈ (ω : V), extendedNonnegativeRealLE (r ‘ m) s := by
  obtain ⟨b, hb, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) extendedNonnegativeReals (fun i ↦ (P ‘ i) ‘ k)
    (Language.DefinableFunction₂.comp (F := value)
      (Language.DefinableFunction₂.comp (F := value)
        (Language.DefinableFunction.const P) (Language.DefinableFunction.projection 0))
      (Language.DefinableFunction.const k))
    (fun i hi ↦ range_subset_of_mem_function (hRows i hi).2.1 _
      (value_mem_range (hRows i hi).2.1 hk))
  have hVal : ∀ i ∈ (ω : V), b ‘ i = (P ‘ i) ‘ k :=
    fun i hi ↦ value_eq_of_kpair_mem hb ((hGraph i hi _).mpr rfl)
  obtain ⟨r, hr⟩ := exists_extendedNonnegativePartialSumSequence hb
  exact ⟨b, r, hr, hVal, fun m hm ↦ rectangularPartialSum_le hRows hCosts hTotal hr hm hk
    (fun i hi ↦ hVal i (IsOrdinal.ω.transitive _ hm _ hi))⟩

end LO.FirstOrder.SetTheory
