module

public import Foundation.FirstOrder.SetTheory.CountableCofinalityStationary

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A nondecreasing cofinal family of cardinals can be made strictly
increasing and continuous when its index is regular uncountable. -/
theorem normal_cardinal_sequence_of_nondecreasing (hAC : HasChoice V) {F μ κ : V}
    (hμ : IsCardinal μ) (hr : IsRegular μ) (hω : (ω : V) ∈ μ)
    (hκ : IsOrdinal κ) (hF : IsCardinalFamilyOn F μ)
    (hMono : IsNondecreasingFamilyOn F μ) (hBound : ∀ i ∈ μ, F ‘ i ∈ κ)
    (hSup : indexedCardinalSup F = κ) :
    ∃ c, IsNormalOrdinalFunction c μ κ ∧ IsCofinal (range c) κ ∧
      ∀ i ∈ μ, IsCardinal (c ‘ i) := by
  have hSup' : ⋃ˢ range F = κ := hSup
  have hR : range F ⊆ κ := by
    intro y hy
    obtain ⟨i, hiy⟩ := mem_range_iff.mp hy
    have hi : i ∈ μ := hF.2.1 ▸ mem_domain_of_kpair_mem hiy
    exact value_eq_of_kpair_mem (family_mem_function hF.1 hF.2.1) hiy ▸ hBound i hi
  have hf : F ∈ κ ^ μ := mem_function_of_mem_function_of_subset
    (family_mem_function hF.1 hF.2.1) hR
  obtain ⟨q, hq, hqv⟩ := hAC.select_definable_relation μ μ
    (fun i j ↦ F ‘ i ∈ F ‘ j) (by definability) (by
      intro i hi
      have hx : F ‘ i ∈ ⋃ˢ range F := hSup'.symm ▸ hBound i hi
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      obtain ⟨j, hjy⟩ := mem_range_iff.mp hy
      refine ⟨j, (mem_of_mem_functions hf hjy).1, ?_⟩
      change F ‘ i ∈ (F ‘ j)
      exact (value_eq_of_kpair_mem hf hjy).symm ▸ hxy)
  have hD := ordinalFunctionClosurePoints_club hAC hμ hr hω hq
  obtain ⟨d, hd, hiso⟩ := hD.exists_normal_enumeration hμ hr (hμ.1.transitive _ hω)
  have hdF := hd.2.2.2.1.1
  have hdμ (i : V) (hi : i ∈ μ) : d ‘ i ∈ μ :=
    range_subset_of_mem_function hdF _ (value_mem_range hdF hi)
  have hdD (i : V) (hi : i ∈ μ) : d ‘ i ∈ ordinalFunctionClosurePoints q μ :=
    hiso.range_eq ▸ value_mem_range hiso.mem_function hi
  have hAd (i : V) (hi : i ∈ μ) : IsCardinal (⋃ˢ (F “ i)) := by
    apply isCardinal_sUnion
    intro y hy
    obtain ⟨j, hj, hjy⟩ := mem_image_iff.mp hy
    exact value_eq_of_kpair_mem hf hjy ▸ hF.2.2 j (hμ.1.transitive i hi j hj)
  have hASub (i : V) (hi : i ∈ μ) : ⋃ˢ (F “ i) ⊆ F ‘ i := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    obtain ⟨j, hj, hjy⟩ := mem_image_iff.mp hy
    have hjμ := hμ.1.transitive i hi j hj
    exact hMono j hjμ i hi ((hμ.1.of_mem hi).transitive _ hj) x
      ((value_eq_of_kpair_mem hf hjy).symm ▸ hxy)
  have hAκ (i : V) (hi : i ∈ μ) : ⋃ˢ (F “ i) ∈ κ := by
    letI := (hAd i hi).1
    letI := (hF.2.2 i hi).1
    rcases IsOrdinal.subset_iff.mp (hASub i hi) with he | hm
    · exact he.symm ▸ hBound i hi
    · exact hκ.transitive _ (hBound i hi) _ hm
  obtain ⟨c, hc, hcv⟩ := graph_exists_mem_function_of_definableFunction μ κ
    (fun i ↦ ⋃ˢ (F “ (d ‘ i))) (by definability) (fun i hi ↦ hAκ _ (hdμ i hi))
  have hv (i : V) (hi : i ∈ μ) : c ‘ i = ⋃ˢ (F “ (d ‘ i)) :=
    value_eq_of_kpair_mem hc ((hcv i hi _).mpr rfl)
  have hcκ (i : V) (hi : i ∈ μ) : c ‘ i ∈ κ :=
    range_subset_of_mem_function hc _ (value_mem_range hc hi)
  have hmem (i : V) (hi : i ∈ μ) (t : V) (ht : t ∈ d ‘ i) {x : V}
      (hx : x ∈ F ‘ t) : x ∈ c ‘ i := by
    rw [hv i hi]
    exact mem_sUnion_iff.mpr ⟨F ‘ t,
      ordinal_function_value_mem_image hf (hμ.1.transitive _ (hdμ i hi) _ ht) ht, hx⟩
  have hstrict : IsStrictIncreasingFunction c μ κ := by
    refine ⟨hc, fun i hi j hj hij ↦ ?_⟩
    have hdij := hd.2.2.2.1.2 i hi j hj hij
    have hqd := (mem_ordinalFunctionClosurePoints.mp (hdD j hj)).2 _ hdij
    have hFi : F ‘ (d ‘ i) ∈ c ‘ j := hmem j hj _ hqd (hqv _ (hdμ i hi))
    have hs : c ‘ i ⊆ F ‘ (d ‘ i) := (hv i hi).symm ▸ hASub _ (hdμ i hi)
    letI := hκ.of_mem (hcκ i hi)
    letI := (hF.2.2 _ (hdμ i hi)).1
    rcases IsOrdinal.subset_iff.mp hs with he | hm
    · exact he.symm ▸ hFi
    · exact (hκ.of_mem (hcκ j hj)).transitive _ hFi _ hm
  have hn : IsNormalOrdinalFunction c μ κ := by
    refine ⟨hμ.1, hκ, hstrict, ?_⟩
    intro δ hδ hl
    apply subset_antisymm
    · intro x hx
      rw [hv δ hδ] at hx
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      obtain ⟨t, ht, hty⟩ := mem_image_iff.mp hy
      rw [hd.2.2.2.2 δ hδ hl] at ht
      obtain ⟨z, hz, htz⟩ := mem_sUnion_iff.mp ht
      obtain ⟨j, hjδ, hjz⟩ := mem_image_iff.mp hz
      have hj := hμ.1.transitive δ hδ j hjδ
      have htj : t ∈ d ‘ j := (value_eq_of_kpair_mem hdF hjz).symm ▸ htz
      have hxc := hmem j hj t htj ((value_eq_of_kpair_mem hf hty).symm ▸ hxy)
      exact mem_sUnion_iff.mpr ⟨c ‘ j, ordinal_function_value_mem_image hc hj hjδ, hxc⟩
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      obtain ⟨j, hjδ, hjy⟩ := mem_image_iff.mp hy
      have hj := hμ.1.transitive δ hδ j hjδ
      exact (hκ.of_mem (hcκ δ hδ)).transitive _ (hstrict.2 j hj δ hδ hjδ) _
        ((value_eq_of_kpair_mem hc hjy).symm ▸ hxy)
  refine ⟨c, hn, ⟨range_subset_of_mem_function hc, subset_antisymm ?_ ?_⟩,
    fun i hi ↦ (hv i hi).symm ▸ hAd _ (hdμ i hi)⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hκ.transitive y (range_subset_of_mem_function hc y hy) x hxy
  · intro x hx
    have hx' : x ∈ ⋃ˢ range F := hSup'.symm ▸ hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx'
    obtain ⟨t, hty⟩ := mem_range_iff.mp hy
    have ht := (mem_of_mem_functions hf hty).1
    have hdcof := hd.2.2.2.1.cofinal_self
      (isLimitOrdinal_of_isCardinal_of_ω_subset hμ (hμ.1.transitive _ hω))
    obtain ⟨z, hz, htz⟩ := mem_sUnion_iff.mp (hdcof.2.symm ▸ ht)
    obtain ⟨i, hiz⟩ := mem_range_iff.mp hz
    have hi := (mem_of_mem_functions hdF hiz).1
    have hti : t ∈ d ‘ i := (value_eq_of_kpair_mem hdF hiz).symm ▸ htz
    exact mem_sUnion_iff.mpr ⟨c ‘ i, value_mem_range hc hi,
      hmem i hi t hti ((value_eq_of_kpair_mem hf hty).symm ▸ hxy)⟩

theorem IsLimitCardinal.exists_normal_cofinal_cardinal_sequence
    (hAC : HasChoice V) {κ : V} (hκ : IsLimitCardinal κ)
    (hω : (ω : V) ∈ cofinality κ) :
    ∃ c, IsNormalOrdinalFunction c (cofinality κ) κ ∧ IsCofinal (range c) κ ∧
      ∀ i ∈ cofinality κ, IsCardinal (c ‘ i) := by
  obtain ⟨F, hF, hm, hb, _, hs⟩ := hκ.exists_cofinal_cardinal_family
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1
  exact normal_cardinal_sequence_of_nondecreasing hAC
    (cofinality_isCardinal_of_isLimitOrdinal hl) (cofinality_isRegular_of_isLimitOrdinal hl)
    hω hκ.1.1 hF hm hb hs

end LO.FirstOrder.SetTheory
