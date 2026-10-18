module

public import Foundation.FirstOrder.SetTheory.RealBoxSupportedGrids
public import Foundation.FirstOrder.SetTheory.ExtendedFiniteSumSupport

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem HasRealBoxEndpointSupport.cell_subset_of_intersects {n K A G D x : V}
    (hSupport : HasRealBoxEndpointSupport n K A)
    (hSep : ∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G)
    (hD : D ∈ G) (hSpace : D ⊆ realCoordinateSpace n)
    (hxD : x ∈ D) (hxA : x ∈ A) : D ⊆ A := by
  rcases hSupport with hEmpty | ⟨a, ha, b, hb, hBox, haK, hbK⟩
  · rw [hEmpty] at hxA
    exact False.elim (not_mem_empty hxA)
  · have hCuts : ∀ f ∈ realCoordinateSpace n, f ⊆ K →
        ∀ k ∈ n, IsRealBoxCutSeparated k (f ‘ k) G := by
      intro f hf hfK k hk
      obtain ⟨y, _, hky⟩ := exists_of_mem_function hf k hk
      have hPair : ⟨k, f ‘ k⟩ₖ ∈ f := by
        simpa only [value_eq_of_kpair_mem hf hky] using hky
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hSep _ (hfK _ hPair)
    rw [hBox] at hxA ⊢
    exact realBox_grid_cell_subset_of_intersects hD hSpace
      (hCuts a ha haK) (hCuts b hb hbK) hxD hxA

/-- Supported and fully separated grids of the same set have exactly the same
nonempty cells. The only possible difference is an empty cell. -/
theorem realBox_supported_grids_same_nonempty_cells {n K C G F : V}
    (hG : IsFinitePartitionIn (realHalfOpenBoxes n) C G)
    (hF : IsFinitePartitionIn (realHalfOpenBoxes n) C F)
    (hGS : ∀ D ∈ G, HasRealBoxEndpointSupport n K D)
    (hFS : ∀ D ∈ F, HasRealBoxEndpointSupport n K D)
    (hGSep : ∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G)
    (hFSep : ∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) F) :
    ∀ D, IsNonempty D → (D ∈ G ↔ D ∈ F) := by
  have hOneWay : ∀ J L,
      IsFinitePartitionIn (realHalfOpenBoxes n) C J →
      IsFinitePartitionIn (realHalfOpenBoxes n) C L →
      (∀ A ∈ J, HasRealBoxEndpointSupport n K A) →
      (∀ A ∈ L, HasRealBoxEndpointSupport n K A) →
      (∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) J) →
      (∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) L) →
      ∀ D ∈ J, IsNonempty D → D ∈ L := by
    intro J L hJ hL hJS hLS hJSep hLSep D hD hne
    obtain ⟨x, hxD⟩ := hne
    have hxC : x ∈ C := hJ.2.2.1 ▸ mem_sUnion_iff.mpr ⟨D, hD, hxD⟩
    rw [← hL.2.2.1] at hxC
    obtain ⟨E, hE, hxE⟩ := mem_sUnion_iff.mp hxC
    have hDSpace : D ⊆ realCoordinateSpace n :=
      mem_power_iff.mp (mem_sep_iff.mp (hJ.1 D hD)).1
    have hESpace : E ⊆ realCoordinateSpace n :=
      mem_power_iff.mp (mem_sep_iff.mp (hL.1 E hE)).1
    have hDE := (hLS E hE).cell_subset_of_intersects hJSep hD hDSpace hxD hxE
    have hED := (hJS D hD).cell_subset_of_intersects hLSep hE hESpace hxE hxD
    exact (subset_antisymm hDE hED).symm ▸ hE
  intro D hne
  exact ⟨fun hD ↦ hOneWay G F hG hF hGS hFS hGSep hFSep D hD hne,
    fun hD ↦ hOneWay F G hF hG hFS hGS hFSep hGSep D hD hne⟩

/-- Comparing supported grids preserves their indexed volume sums, including
the case where one grid retains an empty cell and the other does not. -/
theorem realBox_supported_grids_sum_eq {n K C G F μ s t : V}
    (hG : IsFinitePartitionIn (realHalfOpenBoxes n) C G)
    (hF : IsFinitePartitionIn (realHalfOpenBoxes n) C F)
    (hGS : ∀ D ∈ G, HasRealBoxEndpointSupport n K D)
    (hFS : ∀ D ∈ F, HasRealBoxEndpointSupport n K D)
    (hGSep : ∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G)
    (hFSep : ∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) F)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hs : HasIndexedExtendedSum (μ ↾ G) G s)
    (ht : HasIndexedExtendedSum (μ ↾ F) F t) : s = t := by
  have hSame := realBox_supported_grids_same_nonempty_cells hG hF hGS hFS hGSep hFSep
  apply hs.eq_of_finite_support_congr ht hG.2.1 hF.2.1
  · intro D hDG hDF
    rw [restrict_value_eq_on_domain hμ hs.1 hDG,
      restrict_value_eq_on_domain hμ ht.1 hDF]
  · intro D hDG hDF
    have hDEmpty : D = ∅ := by
      by_contra hne
      exact hDF ((hSame D (ne_empty_iff_isNonempty.mp hne)).mp hDG)
    rw [restrict_value_eq_on_domain hμ hs.1 hDG, hDEmpty, hEmpty]
  · intro D hDF hDG
    have hDEmpty : D = ∅ := by
      by_contra hne
      exact hDG ((hSame D (ne_empty_iff_isNonempty.mp hne)).mpr hDF)
    rw [restrict_value_eq_on_domain hμ ht.1 hDF, hDEmpty, hEmpty]

end LO.FirstOrder.SetTheory
