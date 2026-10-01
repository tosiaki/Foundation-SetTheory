module

public import Foundation.FirstOrder.SetTheory.MeasureCountableBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsMeasureOn.positive_complement_of_lt_total {μ X A : V}
    (h : IsMeasureOn μ (℘ X) X) (hA : A ⊆ X)
    (hlt : realLT (μ ‘ A) (μ ‘ X)) : μ ‘ (X \ A) ≠ realZero := by
  have hC : X \ A ⊆ X := fun x hx ↦ (mem_sdiff_iff.mp hx).1
  have hd : A ∩ (X \ A) = ∅ := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨hxA, hxC⟩ := mem_inter_iff.mp hx
      exact ((mem_sdiff_iff.mp hxC).2 hxA).elim
    · intro hx; exact (not_mem_empty hx).elim
  have hu : A ∪ (X \ A) = X := by
    classical
    apply mem_ext_iff.mpr
    intro x
    simp only [mem_union_iff, mem_sdiff_iff]
    constructor
    · rintro (hx | hx)
      · exact hA x hx
      · exact hx.1
    · intro hx
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr ⟨hx, hxA⟩
  intro hz
  have he := h.add_disjoint (mem_power_iff.mpr hA) (mem_power_iff.mpr hC) hd
  rw [hu, hz, realAdd_zero_right (h.nonneg (mem_power_iff.mpr hA)).2.1] at he
  exact SSubset.irrefl (μ ‘ A) (he ▸ hlt).2.2

/-- A summable error budget strictly below total mass leaves a positive set. -/
theorem IsMeasureOn.positive_outside_summable_union {μ X f a s : V}
    (h : IsMeasureOn μ (℘ X) X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hs : HasNonnegativeRealSum a s)
    (hb : ∀ n ∈ (ω : V), realLE (μ ‘ (f ‘ n)) (a ‘ n))
    (hlt : realLT s (μ ‘ X)) : μ ‘ (X \ ⋃ˢ (range f)) ≠ realZero := by
  have hsub : ⋃ˢ (range f) ⊆ X := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hf A hA) x hxA
  apply h.positive_complement_of_lt_total hsub
  exact realLT_of_realLE_of_realLT (h.union_le_sum_of_bounds hf hs hb) hlt

end LO.FirstOrder.SetTheory
