module

public import Foundation.FirstOrder.SetTheory.RealBoxSupportedCutRefinement

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Refining at a finite set of supported cuts preserves volume, endpoint
support, and separation at every cut. -/
theorem exists_realBox_supported_volume_grid_refinement {n C H K μ s : V}
    (hn : n ∈ (ω : V)) (hH : IsFinitePartitionIn (realHalfOpenBoxes n) C H)
    (hK : IsFinite K) (hCuts : K ⊆ n ×ˢ (reals : V))
    (hSupport : ∀ A ∈ H, HasRealBoxEndpointSupport n K A)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b)
    (hs : HasIndexedExtendedSum (μ ↾ H) H s) :
    ∃ G, IsFinitePartitionIn (realHalfOpenBoxes n) C G ∧
      (∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G) ∧
      HasIndexedExtendedSum (μ ↾ G) G s ∧
      ∀ D ∈ G, HasRealBoxEndpointSupport n K D := by
  have h := finiteSet_induction
    (P := fun J : V ↦ J ⊆ K →
      ∃ G, IsFinitePartitionIn (realHalfOpenBoxes n) C G ∧
        (∀ z ∈ J, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G) ∧
        HasIndexedExtendedSum (μ ↾ G) G s ∧
        ∀ D ∈ G, HasRealBoxEndpointSupport n K D)
    (by definability) ?_ ?_ hK
  · exact h (fun _ hz ↦ hz)
  · intro _
    exact ⟨H, hH, (fun z hz ↦ False.elim (not_mem_empty hz)), hs, hSupport⟩
  · intro z J ih hJK
    have hJsub : J ⊆ K := fun w hw ↦ hJK w (mem_insert.mpr (Or.inr hw))
    obtain ⟨G, hG, hSeparated, hSum, hGSupport⟩ := ih hJsub
    have hzK := hJK z (mem_insert.mpr (Or.inl rfl))
    obtain ⟨k, hk, t, ht, rfl⟩ := mem_prod_iff.mp (hCuts z hzK)
    obtain ⟨R, hR, hRows, hNew, hNewCut, hNewSum, hNewSupport⟩ :=
      exists_realBox_supported_volume_cut_refinement hn hk ht hG hGSupport hzK
        hμ hEmpty hMass hSum
    refine ⟨⋃ˢ (R “ G), hNew, ?_, hNewSum, hNewSupport⟩
    intro w hw
    rcases mem_insert.mp hw with rfl | hwJ
    · simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hNewCut
    · exact (hSeparated w hwJ).refinement hR hRows

/-- A supported box has a supported grid whose sum is its volume. -/
theorem exists_realBox_supported_volume_grid_partition {n C K μ : V}
    (hn : n ∈ (ω : V)) (hC : C ∈ realHalfOpenBoxes n)
    (hK : IsFinite K) (hCuts : K ⊆ n ×ˢ (reals : V))
    (hSupport : HasRealBoxEndpointSupport n K C)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) :
    ∃ G, IsFinitePartitionIn (realHalfOpenBoxes n) C G ∧
      (∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G) ∧
      HasIndexedExtendedSum (μ ↾ G) G (μ ‘ C) ∧
      ∀ D ∈ G, HasRealBoxEndpointSupport n K D := by
  have hH : IsFinitePartitionIn (realHalfOpenBoxes n) C ({C} : V) := by
    refine ⟨fun D hD ↦ (mem_singleton_iff.mp hD).symm ▸ hC,
      IsFinite.singleton C, sUnion_singleton_eq C, ?_⟩
    intro D hD E hE hDE
    exact False.elim (hDE ((mem_singleton_iff.mp hD).trans (mem_singleton_iff.mp hE).symm))
  exact exists_realBox_supported_volume_grid_refinement hn hH hK hCuts
    (fun A hA ↦ (mem_singleton_iff.mp hA).symm ▸ hSupport) hμ hEmpty hMass
    (hasIndexedExtendedSum_restrict_singleton hμ hC)

end LO.FirstOrder.SetTheory
