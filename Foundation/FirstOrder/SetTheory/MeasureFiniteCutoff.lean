module

public import Foundation.FirstOrder.SetTheory.MeasureSummableExceptions

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsMeasureOn.add_complement {μ X A : V}
    (h : IsMeasureOn μ (℘ X) X) (hA : A ⊆ X) :
    realAdd (μ ‘ A) (μ ‘ (X \ A)) = μ ‘ X := by
  have hC : X \ A ⊆ X := fun x hx ↦ (mem_sdiff_iff.mp hx).1
  have hd : A ∩ (X \ A) = ∅ := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      exact ((mem_sdiff_iff.mp (mem_inter_iff.mp hx).2).2 (mem_inter_iff.mp hx).1).elim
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
  exact (h.add_disjoint (mem_power_iff.mpr hA) (mem_power_iff.mpr hC) hd).symm.trans (congrArg (fun A ↦ μ ‘ A) hu)

theorem IsMeasureOn.complement_lt_of_lower_bound {μ X A ε : V}
    (h : IsMeasureOn μ (℘ X) X) (hA : A ⊆ X) (hε : ε ∈ (reals : V))
    (ha : realLT (realAdd (μ ‘ X) (realNeg ε)) (μ ‘ A)) :
    realLT (μ ‘ (X \ A)) ε := by
  have hXR := (h.nonneg (mem_power_iff.mpr (subset_refl X))).2.1
  have hAR := (h.nonneg (mem_power_iff.mpr hA)).2.1
  have hCR := (h.nonneg (mem_power_iff.mpr (show X \ A ⊆ X from fun _ hx ↦ (mem_sdiff_iff.mp hx).1))).2.1
  have ht := realLT_add_right ha hε
  rw [realAdd_assoc hXR (realNeg_mem_reals hε) hε, realAdd_left_neg hε,
    realAdd_zero_right hXR] at ht
  have hbad (hc : realLE ε (μ ‘ (X \ A))) : False := by
    have hh := realLT_of_realLT_of_realLE ht (realLE_add_left hAR hc)
    rw [h.add_complement hA] at hh
    exact SSubset.irrefl _ hh.2.2
  rcases realLT_trichotomy hCR hε with he | hl | hr
  · exact (hbad (he.symm ▸ realLE_refl hε)).elim
  · exact hl
  · exact (hbad (realLE_of_realLT hr)).elim

/-- A countable cover admits finite initial unions with arbitrarily small error. -/
theorem IsMeasureOn.exists_finite_cutoff {μ X f ε : V}
    (h : IsMeasureOn μ (℘ X) X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hcover : ⋃ˢ (range f) = X) (hε : realLT realZero ε) :
    ∃ n ∈ (ω : V), realLT (μ ‘ (X \ ⋃ˢ (f “ n))) ε := by
  have hneg : realLT (realNeg ε) realZero := by
    have hh := realLT_add_right hε (realNeg_mem_reals hε.2.1)
    simpa only [realAdd_zero_left (realNeg_mem_reals hε.2.1), realAdd_right_neg hε.2.1] using hh
  have hXR := (h.nonneg (mem_power_iff.mpr (subset_refl X))).2.1
  have ht : realLT (realAdd (μ ‘ X) (realNeg ε)) (μ ‘ (⋃ˢ (range f))) := by
    rw [hcover]
    simpa only [realAdd_zero_right hXR] using realLT_add_left hXR hneg
  obtain ⟨n, hn, hlt⟩ := h.exists_finite_prefix_above hf ht
  refine ⟨n, hn, h.complement_lt_of_lower_bound ?_ hε.2.1 hlt⟩
  intro x hx
  obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
  exact mem_power_iff.mp (image_subset_of_mem_function hf A hA) x hxA

end LO.FirstOrder.SetTheory
