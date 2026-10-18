module

public import Foundation.FirstOrder.SetTheory.InseparablePrefixBranch

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Lusin separation for disjoint continuous Baire images. Only countable
choice is assumed internally; the target need only be Hausdorff. -/
theorem borelSeparated_of_disjoint_baireImages (hCC : HasCountableChoice V)
    {T f g : V} (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hg : IsContinuousMap g (baireSpace : V) T)
    (hDisjoint : range f ∩ range g = ∅) : BorelSeparated T (range f) (range g) := by
  classical
  by_contra hNot
  have hfFun : f ∈ (Topology.space T) ^ ((ω : V) ^ (ω : V)) := by
    simpa only [baireSpace_carrier_eq] using hf.1
  have hgFun : g ∈ (Topology.space T) ^ ((ω : V) ^ (ω : V)) := by
    simpa only [baireSpace_carrier_eq] using hg.1
  have hImage : ∀ u ∈ (Topology.space T) ^ ((ω : V) ^ (ω : V)),
      image u (bairePrefixNeighborhood (∅ : V) 0) = range u := by
    intro u hu
    ext x
    constructor
    · intro hx
      obtain ⟨c, _, hcx⟩ := mem_image_iff.mp hx
      exact mem_range_iff.mpr ⟨c, hcx⟩
    · intro hx
      obtain ⟨c, hcx⟩ := mem_range_iff.mp hx
      apply mem_image_iff.mpr
      refine ⟨c, mem_bairePrefixNeighborhood.mpr ⟨(mem_of_mem_functions hu hcx).1, ?_⟩, hcx⟩
      intro i hi
      simp only [zero_def] at hi
      simp at hi
  have hRoot : ⟨⟨(0 : V), ∅⟩ₖ, ⟨(0 : V), ∅⟩ₖ⟩ₖ ∈ inseparablePrefixStates T f g := by
    have hEmpty : (∅ : V) ∈ (ω : V) ^ (0 : V) := by
      simp [zero_def, mem_function_iff]
    have hParam := kpair_mem_denseSequencePrefixParameters_iff.mpr ⟨zero_mem_ω, hEmpty⟩
    apply mem_sep_iff.mpr
    refine ⟨kpair_mem_iff.mpr ⟨hParam, hParam⟩, ?_⟩
    simp only [kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨trivial, by rwa [hImage f hfFun, hImage g hgFun]⟩
  obtain ⟨r, hr, hSelect⟩ := exists_inseparablePrefixSelector hCC hfFun hgFun
  obtain ⟨b, hb, hb0, hStep⟩ := exists_inseparablePrefixIteration hRoot hr hSelect
  obtain ⟨c, hc, d, hd, hPrefixes⟩ :=
    exists_bairePoints_of_inseparablePrefixIteration hb hr hb0 hStep
  have hEq := values_eq_of_inseparable_prefix_images hT hHaus hf hg
    (by simpa only [baireSpace_carrier_eq] using hc)
    (by simpa only [baireSpace_carrier_eq] using hd) hPrefixes
  have hBoth : f ‘ c ∈ range f ∩ range g := mem_inter_iff.mpr
    ⟨value_mem_range hfFun hc, by rw [hEq]; exact value_mem_range hgFun hd⟩
  rw [hDisjoint] at hBoth
  simp at hBoth

/-- A separator of a set from its relative complement is the set itself. -/
theorem BorelSeparated.mem_borelSets_of_complement {T A : V}
    (h : BorelSeparated T A (Topology.space T \ A)) : A ∈ borelSets T := by
  classical
  obtain ⟨C, hC, hAC, hComplement⟩ := h
  have hCX := (borelSets_isSigmaAlgebra T).1.subset_space C hC
  have hCA : C ⊆ A := by
    intro x hx
    by_contra hxA
    have hxComplement := hComplement x (mem_sdiff_iff.mpr ⟨hCX x hx, hxA⟩)
    exact (mem_sdiff_iff.mp hxComplement).2 hx
  rwa [subset_antisymm hAC hCA]

/-- If a set and its complement are continuous Baire images, the set
is Borel (the analytic/coanalytic corollary of Lusin separation). -/
theorem mem_borelSets_of_complementary_baireImages (hCC : HasCountableChoice V)
    {T A f g : V} (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hg : IsContinuousMap g (baireSpace : V) T)
    (hfRange : range f = A) (hgRange : range g = Topology.space T \ A) :
    A ∈ borelSets T := by
  have hDisjoint : range f ∩ range g = ∅ := by
    rw [hfRange, hgRange]
    ext x
    simp [mem_inter_iff, mem_sdiff_iff]
    exact fun hx _ ↦ hx
  have hSep := borelSeparated_of_disjoint_baireImages hCC hT hHaus hf hg hDisjoint
  rw [hfRange, hgRange] at hSep
  exact hSep.mem_borelSets_of_complement

theorem mem_borelSets_of_exists_complementary_baireImages (hCC : HasCountableChoice V)
    {T A : V} (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hA : ∃ f, IsContinuousMap f (baireSpace : V) T ∧ range f = A)
    (hComplement : ∃ g, IsContinuousMap g (baireSpace : V) T ∧
      range g = Topology.space T \ A) : A ∈ borelSets T := by
  obtain ⟨f, hf, hfRange⟩ := hA
  obtain ⟨g, hg, hgRange⟩ := hComplement
  exact mem_borelSets_of_complementary_baireImages hCC hT hHaus hf hg hfRange hgRange

end LO.FirstOrder.SetTheory
