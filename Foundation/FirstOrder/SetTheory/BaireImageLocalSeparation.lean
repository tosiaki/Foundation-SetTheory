module

public import Foundation.FirstOrder.SetTheory.BairePrefixImageDecomposition
public import Foundation.FirstOrder.SetTheory.BairePrefixBasis
public import Foundation.FirstOrder.SetTheory.BorelContinuousPreimage

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem bairePrefixNeighborhood_antitone {c n m : V} (h : n ⊆ m) :
    bairePrefixNeighborhood c m ⊆ bairePrefixNeighborhood c n := by
  intro b hb
  obtain ⟨hbFun, hAgree⟩ := mem_bairePrefixNeighborhood.mp hb
  exact mem_bairePrefixNeighborhood.mpr ⟨hbFun, fun i hi ↦ hAgree i (h i hi)⟩

private theorem image_subset_of_subset {f A B : V} (h : A ⊆ B) : image f A ⊆ image f B := by
  intro x hx
  obtain ⟨b, hb, hbx⟩ := mem_image_iff.mp hx
  exact mem_image_iff.mpr ⟨b, h b hb, hbx⟩

/-- Continuity and Hausdorff separation force some pair of prefix images
to have an open separator. No choice principle is used. -/
theorem exists_borelSeparated_prefix_images {T f g c d : V}
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hg : IsContinuousMap g (baireSpace : V) T)
    (hc : c ∈ Topology.space (baireSpace : V))
    (hd : d ∈ Topology.space (baireSpace : V)) (hNe : f ‘ c ≠ g ‘ d) :
    ∃ n ∈ (ω : V), ∃ m ∈ (ω : V),
      BorelSeparated T (image f (bairePrefixNeighborhood c n))
        (image g (bairePrefixNeighborhood d m)) := by
  have hfc := range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hc)
  have hgd := range_subset_of_mem_function hg.1 _ (value_mem_range hg.1 hd)
  obtain ⟨U, hU, hfcU, W, hW, hgdW, hUW⟩ := hHaus.exists_disjoint_open hfc hgd hNe
  obtain ⟨n, hn, hPrefixC⟩ := bairePrefixNeighborhood_refines_open (hf.2 U hU)
    (mem_filterPreimage.mpr ⟨hc, hfcU⟩)
  obtain ⟨m, hm, hPrefixD⟩ := bairePrefixNeighborhood_refines_open (hg.2 W hW)
    (mem_filterPreimage.mpr ⟨hd, hgdW⟩)
  refine ⟨n, hn, m, hm, hT.borelSeparated_of_open hU ?_ ?_⟩
  · intro x hx
    obtain ⟨b, hb, hbx⟩ := mem_image_iff.mp hx
    have hxU := (mem_filterPreimage.mp (hPrefixC b hb)).2
    rwa [value_eq_of_kpair_mem hf.1 hbx] at hxU
  · intro x hx
    obtain ⟨b, hb, hbx⟩ := mem_image_iff.mp hx
    have hxW := (mem_filterPreimage.mp (hPrefixD b hb)).2
    rw [value_eq_of_kpair_mem hg.1 hbx] at hxW
    refine mem_sdiff_iff.mpr ⟨hT.member_subset_space hW x hxW, ?_⟩
    intro hxU
    have hxEmpty : x ∈ (∅ : V) := hUW ▸ mem_inter_iff.mpr ⟨hxU, hxW⟩
    exact not_mem_empty hxEmpty

theorem exists_borelSeparated_equal_length_prefix_images {T f g c d : V}
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hg : IsContinuousMap g (baireSpace : V) T)
    (hc : c ∈ Topology.space (baireSpace : V))
    (hd : d ∈ Topology.space (baireSpace : V)) (hNe : f ‘ c ≠ g ‘ d) :
    ∃ n ∈ (ω : V), BorelSeparated T (image f (bairePrefixNeighborhood c n))
      (image g (bairePrefixNeighborhood d n)) := by
  obtain ⟨n, hn, m, hm, hSep⟩ := exists_borelSeparated_prefix_images hT hHaus hf hg hc hd hNe
  letI : IsOrdinal n := IsOrdinal.of_mem hn
  letI : IsOrdinal m := IsOrdinal.of_mem hm
  rcases IsOrdinal.subset_or_supset n m with hnm | hmn
  · exact ⟨m, hm, hSep.mono
      (image_subset_of_subset (bairePrefixNeighborhood_antitone hnm)) (subset_refl _)⟩
  · exact ⟨n, hn, hSep.mono (subset_refl _)
      (image_subset_of_subset (bairePrefixNeighborhood_antitone hmn))⟩

/-- Everywhere-inseparable prefix images force the limiting function
values to coincide, giving the final contradiction for disjoint ranges. -/
theorem values_eq_of_inseparable_prefix_images {T f g c d : V}
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hg : IsContinuousMap g (baireSpace : V) T)
    (hc : c ∈ Topology.space (baireSpace : V))
    (hd : d ∈ Topology.space (baireSpace : V))
    (hNot : ∀ n ∈ (ω : V), ¬ BorelSeparated T (image f (bairePrefixNeighborhood c n))
      (image g (bairePrefixNeighborhood d n))) : f ‘ c = g ‘ d := by
  classical
  by_contra hNe
  obtain ⟨n, hn, hSep⟩ := exists_borelSeparated_equal_length_prefix_images hT hHaus hf hg hc hd hNe
  exact hNot n hn hSep

end LO.FirstOrder.SetTheory
