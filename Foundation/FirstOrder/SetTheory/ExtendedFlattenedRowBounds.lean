module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteReindexBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Extract one row of a flattened pair enumeration, padding all other
positions with zero. Its series sum is bounded by the original row sum. -/
theorem HasExtendedNonnegativeSum.flattenedRow_le {a b e row s t : V}
    (hs : HasExtendedNonnegativeSum b s) (ht : HasExtendedNonnegativeSum a t)
    (he : e ∈ ((ω : V) ×ˢ (ω : V)) ^ (ω : V)) (hInj : Injective e)
    (hOn : ∀ i ∈ (ω : V), kpair.π₁ (e ‘ i) = row → b ‘ i = a ‘ (kpair.π₂ (e ‘ i)))
    (hOff : ∀ i ∈ (ω : V), kpair.π₁ (e ‘ i) ≠ row → b ‘ i = realZero) :
    extendedNonnegativeRealLE s t := by
  classical
  have hCol : ∀ i ∈ (ω : V), kpair.π₂ (e ‘ i) ∈ (ω : V) := by
    intro i hi
    obtain ⟨n, hn, k, hk, hEq⟩ := mem_prod_iff.mp
      (range_subset_of_mem_function he _ (value_mem_range he hi))
    simpa only [hEq, kpair.π₂_kpair] using hk
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) ω (fun i ↦ kpair.π₂ (e ‘ i)) (by definability) hCol
  have hVal : ∀ i ∈ (ω : V), g ‘ i = kpair.π₂ (e ‘ i) :=
    fun i hi ↦ value_eq_of_kpair_mem hg ((hGraph i hi _).mpr rfl)
  apply hs.le_of_zeroPadded_reindexing ht hg
  · intro i hi j hj hEq
    by_cases hiRow : kpair.π₁ (e ‘ i) = row
    · by_cases hjRow : kpair.π₁ (e ‘ j) = row
      · left
        rw [hVal i hi, hVal j hj] at hEq
        obtain ⟨n, hn, k, hk, hPi⟩ := mem_prod_iff.mp
          (range_subset_of_mem_function he _ (value_mem_range he hi))
        obtain ⟨n', hn', k', hk', hPj⟩ := mem_prod_iff.mp
          (range_subset_of_mem_function he _ (value_mem_range he hj))
        have hPair : e ‘ i = e ‘ j := by
          rw [hPi, kpair.π₁_kpair] at hiRow
          rw [hPj, kpair.π₁_kpair] at hjRow
          simp only [hPi, hPj, kpair.π₂_kpair] at hEq
          rw [hPi, hPj, hiRow, hjRow, hEq]
        obtain ⟨x, _, hix⟩ := exists_of_mem_function he i hi
        obtain ⟨y, _, hjy⟩ := exists_of_mem_function he j hj
        have hxy : x = y := (value_eq_of_kpair_mem he hix).symm.trans
          (hPair.trans (value_eq_of_kpair_mem he hjy))
        exact hInj i j y (hxy ▸ hix) hjy
      · exact Or.inr (Or.inr (hOff j hj hjRow))
    · exact Or.inr (Or.inl (hOff i hi hiRow))
  · intro i hi
    rw [hVal i hi]
    by_cases hiRow : kpair.π₁ (e ‘ i) = row
    · rw [hOn i hi hiRow]
      obtain ⟨q, hq, _⟩ := ht
      exact extendedNonnegativeRealLE_refl
        (range_subset_of_mem_function hq.1 _ (value_mem_range hq.1 (hCol i hi)))
    · rw [hOff i hi hiRow]
      obtain ⟨q, hq, _⟩ := ht
      exact zero_extendedNonnegativeRealLE
        (range_subset_of_mem_function hq.1 _ (value_mem_range hq.1 (hCol i hi)))

end LO.FirstOrder.SetTheory
