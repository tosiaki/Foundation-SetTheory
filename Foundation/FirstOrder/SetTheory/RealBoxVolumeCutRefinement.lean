module

public import Foundation.FirstOrder.SetTheory.RealBoxFiniteCutRefinement
public import Foundation.FirstOrder.SetTheory.ExtendedFinitePartitionSums
public import Foundation.FirstOrder.SetTheory.ExtendedFiniteRefinementSums
public import Foundation.FirstOrder.SetTheory.ExtendedRealSeriesCompatibility

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem HasRealBoxCutPartitionData.indexed_sum {n C J μ : V}
    (hData : HasRealBoxCutPartitionData n C J) (hn : n ∈ (ω : V))
    (hC : C ∈ realHalfOpenBoxes n)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) :
    HasIndexedExtendedSum (μ ↾ J) J (μ ‘ C) := by
  rcases hData with hJ | ⟨a, ha, b, hb, u, hu, l, hl, rfl, rfl, hDisjoint, hVolume⟩
  · simpa only [hJ] using hasIndexedExtendedSum_restrict_singleton hμ hC
  · have hSum := hasIndexedExtendedSum_disjoint_pair hμ
      (mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, u, hu, rfl⟩))
      (mem_realHalfOpenBoxes.mpr (Or.inr ⟨l, hl, b, hb, rfl⟩)) hDisjoint hEmpty
    rwa [hMass a ha u hu, hMass l hl b hb,
      extendedNonnegativeRealAdd_eq_realAdd
        (realBoxVolume_mem_reals hn ha hu) (realBoxVolume_mem_reals hn hl hb),
      ← hVolume, ← hMass a ha b hb] at hSum

/-- Each coordinate cut has a separated, volume-preserving finite partition. -/
theorem exists_realBox_volume_cut_partition {n k t C μ : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n) (ht : t ∈ (reals : V))
    (hC : C ∈ realHalfOpenBoxes n)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) :
    ∃ J, IsFinitePartitionIn (realHalfOpenBoxes n) C J ∧
      IsRealBoxCutSeparated k t J ∧ HasIndexedExtendedSum (μ ↾ J) J (μ ‘ C) := by
  obtain ⟨J, hJ, hSeparated, hData⟩ := exists_realBox_cut_partition_data hn hk ht hC
  exact ⟨J, hJ, hSeparated, hData.indexed_sum hn hC hμ hEmpty hMass⟩

/-- Simultaneous cutting preserves the indexed volume sum of the whole
finite partition, as well as its disjointness and union. -/
theorem exists_realBox_volume_cut_refinement {n k t C H μ s : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n) (ht : t ∈ (reals : V))
    (hH : IsFinitePartitionIn (realHalfOpenBoxes n) C H)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b)
    (hs : HasIndexedExtendedSum (μ ↾ H) H s) :
    ∃ R ∈ (℘ (realHalfOpenBoxes n)) ^ H,
      (∀ A ∈ H, IsFinitePartitionIn (realHalfOpenBoxes n) A (R ‘ A) ∧
        IsRealBoxCutSeparated k t (R ‘ A) ∧
        HasIndexedExtendedSum (μ ↾ (R ‘ A)) (R ‘ A) (μ ‘ A)) ∧
      IsFinitePartitionIn (realHalfOpenBoxes n) C (⋃ˢ (R “ H)) ∧
      IsRealBoxCutSeparated k t (⋃ˢ (R “ H)) ∧
      HasIndexedExtendedSum (μ ↾ (⋃ˢ (R “ H))) (⋃ˢ (R “ H)) s := by
  have hP : ℒₛₑₜ-relation[V] (fun A J ↦ IsRealBoxCutSeparated k t J ∧
      HasIndexedExtendedSum (μ ↾ J) J (μ ‘ A)) := by definability
  obtain ⟨R, hR, hRows, hPartition, _⟩ :=
    exists_finite_partition_assembly_of_definableRelation hH hP (fun A hA ↦
      exists_realBox_volume_cut_partition hn hk ht (hH.1 A hA) hμ hEmpty hMass)
  refine ⟨R, hR, hRows, hPartition, ?_, ?_⟩
  · intro D hD
    obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
    obtain ⟨A, hA, hAJ⟩ := mem_image_iff.mp hJ
    exact (hRows A hA).2.1 D ((value_eq_of_kpair_mem hR hAJ).symm ▸ hDJ)
  · exact finite_partition_refinement_indexed_sum hH hR (fun A hA ↦ (hRows A hA).1)
      hμ hEmpty hs (fun A hA ↦ (hRows A hA).2.2)

/-- An arbitrary finite family of coordinate cuts has a finite disjoint grid
refinement preserving the initial partition's indexed volume sum, in ZF. -/
theorem exists_realBox_volume_grid_refinement {n C H K μ s : V}
    (hn : n ∈ (ω : V)) (hH : IsFinitePartitionIn (realHalfOpenBoxes n) C H)
    (hK : IsFinite K) (hCuts : K ⊆ n ×ˢ (reals : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b)
    (hs : HasIndexedExtendedSum (μ ↾ H) H s) :
    ∃ G, IsFinitePartitionIn (realHalfOpenBoxes n) C G ∧
      (∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G) ∧
      HasIndexedExtendedSum (μ ↾ G) G s := by
  have h := finiteSet_induction
    (P := fun J : V ↦ J ⊆ n ×ˢ (reals : V) →
      ∃ G, IsFinitePartitionIn (realHalfOpenBoxes n) C G ∧
        (∀ z ∈ J, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G) ∧
        HasIndexedExtendedSum (μ ↾ G) G s)
    (by definability) ?_ ?_ hK
  · exact h hCuts
  · intro _
    exact ⟨H, hH, (fun z hz ↦ False.elim (not_mem_empty hz)), hs⟩
  · intro z J ih hJ
    have hJsub : J ⊆ n ×ˢ (reals : V) := fun w hw ↦ hJ w (mem_insert.mpr (Or.inr hw))
    obtain ⟨G, hG, hSeparated, hSum⟩ := ih hJsub
    obtain ⟨k, hk, t, ht, rfl⟩ := mem_prod_iff.mp (hJ z (mem_insert.mpr (Or.inl rfl)))
    obtain ⟨R, hR, hRows, hNew, hNewCut, hNewSum⟩ :=
      exists_realBox_volume_cut_refinement hn hk ht hG hμ hEmpty hMass hSum
    refine ⟨⋃ˢ (R “ G), hNew, ?_, hNewSum⟩
    intro w hw
    rcases mem_insert.mp hw with rfl | hwJ
    · simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hNewCut
    · exact (hSeparated w hwJ).refinement hR (fun A hA ↦ (hRows A hA).1)

/-- Starting from a single box gives a grid partition whose total weight is
that box's volume, for any finite family of coordinate cuts. -/
theorem exists_realBox_volume_grid_partition {n C K μ : V}
    (hn : n ∈ (ω : V)) (hC : C ∈ realHalfOpenBoxes n)
    (hK : IsFinite K) (hCuts : K ⊆ n ×ˢ (reals : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) :
    ∃ G, IsFinitePartitionIn (realHalfOpenBoxes n) C G ∧
      (∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G) ∧
      HasIndexedExtendedSum (μ ↾ G) G (μ ‘ C) := by
  have hH : IsFinitePartitionIn (realHalfOpenBoxes n) C ({C} : V) := by
    refine ⟨fun D hD ↦ (mem_singleton_iff.mp hD).symm ▸ hC,
      IsFinite.singleton C, sUnion_singleton_eq C, ?_⟩
    intro D hD E hE hDE
    exact False.elim (hDE ((mem_singleton_iff.mp hD).trans (mem_singleton_iff.mp hE).symm))
  exact exists_realBox_volume_grid_refinement hn hH hK hCuts hμ hEmpty hMass
    (hasIndexedExtendedSum_restrict_singleton hμ hC)

end LO.FirstOrder.SetTheory
