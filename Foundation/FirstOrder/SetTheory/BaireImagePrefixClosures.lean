module

public import Foundation.FirstOrder.SetTheory.BairePrefixBasis

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The image of the cylinder specified by a length-tagged finite prefix. -/
noncomputable def bairePrefixImage (f p : V) : V :=
  image f (bairePrefixNeighborhood (kpair.π₂ p) (kpair.π₁ p))

instance bairePrefixImage.definable : ℒₛₑₜ-function₂[V] bairePrefixImage := by
  unfold bairePrefixImage
  definability

theorem bairePrefixNeighborhood_restricted_parameter {c n : V}
    (hc : c ∈ (ω : V) ^ (ω : V)) (hn : n ∈ (ω : V)) :
    bairePrefixNeighborhood (c ↾ n) n = bairePrefixNeighborhood c n := by
  ext b
  simp only [mem_bairePrefixNeighborhood]
  have hVal : ∀ i ∈ n, (c ↾ n) ‘ i = c ‘ i :=
    fun i hi ↦ restrict_value_eq_of_mem_function hc (IsOrdinal.ω.transitive _ hn) hi
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨hb, fun i hi ↦ (h i hi).trans (hVal i hi)⟩
  · rintro ⟨hb, h⟩
    exact ⟨hb, fun i hi ↦ (h i hi).trans (hVal i hi).symm⟩

/-- In a Hausdorff target, the closures of the images of all cylinders
along one Baire point have no common point other than that point's image.
This uses continuity and separation, not an internal choice principle. -/
theorem IsContinuousMap.eq_value_of_mem_closure_prefix_images {f T c x : V}
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hc : c ∈ (ω : V) ^ (ω : V))
    (hAll : ∀ n ∈ (ω : V), x ∈ closure T (image f (bairePrefixNeighborhood c n))) :
    x = f ‘ c := by
  classical
  have hxT := hT.closure_isClosed.subset_space x (hAll 0 zero_mem_ω)
  have hcS : c ∈ Topology.space (baireSpace : V) := by rwa [baireSpace_carrier_eq]
  have hfc := range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hcS)
  by_contra hne
  obtain ⟨U, hU, hxU, W, hW, hfcW, hUW⟩ := hHaus.exists_disjoint_open hxT hfc hne
  obtain ⟨n, hn, hPrefix⟩ := bairePrefixNeighborhood_refines_open (hf.2 W hW)
    (mem_filterPreimage.mpr ⟨hcS, hfcW⟩)
  obtain ⟨y, hy⟩ := ((hT.mem_closure_iff.mp (hAll n hn)).2 U
    (IsNeighborhood.of_open hT hU hxU))
  obtain ⟨hyU, hyImage⟩ := mem_inter_iff.mp hy
  obtain ⟨b, hb, hby⟩ := mem_image_iff.mp hyImage
  have hfbW := (mem_filterPreimage.mp (hPrefix b hb)).2
  rw [value_eq_of_kpair_mem hf.1 hby] at hfbW
  have hyEmpty : y ∈ U ∩ W := mem_inter_iff.mpr ⟨hyU, hfbW⟩
  rw [hUW] at hyEmpty
  exact not_mem_empty hyEmpty

/-- Any scheme between the finite-cylinder images of a continuous Baire
map and their closures has Suslin operation exactly the range. The scheme
need not be monotone or closed. -/
theorem IsContinuousMap.suslinOperation_eq_range_of_prefix_images {f T G : V}
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (_hG : G ∈ (℘ (Topology.space T)) ^ (denseSequencePrefixParameters : V))
    (hLower : ∀ p ∈ (denseSequencePrefixParameters : V),
      image f (bairePrefixNeighborhood (kpair.π₂ p) (kpair.π₁ p)) ⊆ G ‘ p)
    (hUpper : ∀ p ∈ (denseSequencePrefixParameters : V),
      G ‘ p ⊆ closure T (image f (bairePrefixNeighborhood (kpair.π₂ p) (kpair.π₁ p)))) :
    suslinOperation (Topology.space T) G = range f := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨_, c, hc, hAlong⟩ := mem_sep_iff.mp hx
    have hAll : ∀ n ∈ (ω : V), x ∈ closure T (image f (bairePrefixNeighborhood c n)) := by
      intro n hn
      have hp := kpair_mem_denseSequencePrefixParameters_iff.mpr
        ⟨hn, restrict_mem_function_of_subset hc (IsOrdinal.ω.transitive _ hn)⟩
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair,
        bairePrefixNeighborhood_restricted_parameter hc hn] using hUpper _ hp x (hAlong n hn)
    rw [hf.eq_value_of_mem_closure_prefix_images hT hHaus hc hAll]
    exact value_mem_range hf.1 (by rwa [baireSpace_carrier_eq])
  · intro x hx
    obtain ⟨c, hcx⟩ := mem_range_iff.mp hx
    obtain ⟨hcS, hxT⟩ := mem_of_mem_functions hf.1 hcx
    have hc : c ∈ (ω : V) ^ (ω : V) := by rwa [← baireSpace_carrier_eq]
    refine mem_sep_iff.mpr ⟨hxT, c, hc, ?_⟩
    intro n hn
    have hp := kpair_mem_denseSequencePrefixParameters_iff.mpr
      ⟨hn, restrict_mem_function_of_subset hc (IsOrdinal.ω.transitive _ hn)⟩
    have hImage : x ∈ image f (bairePrefixNeighborhood c n) :=
      mem_image_iff.mpr ⟨c, mem_bairePrefixNeighborhood.mpr ⟨hc, fun _ _ ↦ rfl⟩, hcx⟩
    have hLower' := hLower _ hp
    simp only [kpair.π₁_kpair, kpair.π₂_kpair,
      bairePrefixNeighborhood_restricted_parameter hc hn] at hLower'
    exact hLower' x hImage

end LO.FirstOrder.SetTheory
