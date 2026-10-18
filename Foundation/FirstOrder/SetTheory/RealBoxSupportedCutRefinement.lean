module

public import Foundation.FirstOrder.SetTheory.RealBoxEndpointSupport

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A supported coordinate cut preserves endpoint support and volume. -/
theorem exists_realBox_supported_volume_cut_partition {n K k t C μ : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n) (ht : t ∈ (reals : V))
    (hC : C ∈ realHalfOpenBoxes n) (hSupport : HasRealBoxEndpointSupport n K C)
    (hCut : ⟨k, t⟩ₖ ∈ K)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) :
    ∃ J, IsFinitePartitionIn (realHalfOpenBoxes n) C J ∧
      IsRealBoxCutSeparated k t J ∧ HasIndexedExtendedSum (μ ↾ J) J (μ ‘ C) ∧
      ∀ D ∈ J, HasRealBoxEndpointSupport n K D := by
  classical
  obtain ⟨J, hJ, hSep, hData, hEndpoints⟩ :=
    exists_realBox_cut_partition_endpoint_data hn hk ht hC
  refine ⟨J, hJ, hSep, hData.indexed_sum hn hC hμ hEmpty hMass, ?_⟩
  intro D hD
  by_cases hCEmpty : C = ∅
  · left
    apply subset_antisymm
    · intro x hx
      have hxC := hJ.2.2.1 ▸ mem_sUnion_iff.mpr ⟨D, hD, hx⟩
      rw [hCEmpty] at hxC
      exact False.elim (not_mem_empty hxC)
    · exact empty_subset _
  rcases hEndpoints with hSingle | ⟨a, ha, b, hb, u, hu, l, hl, hBox, hPair, hut, hlt, hOff⟩
  · have hDC : D = C := mem_singleton_iff.mp (hSingle ▸ hD)
    exact hDC.symm ▸ hSupport
  · obtain ⟨haK, hbK⟩ := hSupport.endpoints hCEmpty ha hb hBox
    have huK := realCoordinateReplacement_endpoint_support hb hu hbK hCut hut
      (fun i hi hne ↦ (hOff i hi hne).1)
    have hlK := realCoordinateReplacement_endpoint_support ha hl haK hCut hlt
      (fun i hi hne ↦ (hOff i hi hne).2)
    rw [hPair] at hD
    rcases mem_union_iff.mp hD with hD | hD
    · exact Or.inr ⟨a, ha, u, hu, mem_singleton_iff.mp hD, haK, huK⟩
    · exact Or.inr ⟨l, hl, b, hb, mem_singleton_iff.mp hD, hlK, hbK⟩

/-- Cutting all parents retains a fixed endpoint support set. -/
theorem exists_realBox_supported_volume_cut_refinement {n K k t C H μ s : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n) (ht : t ∈ (reals : V))
    (hH : IsFinitePartitionIn (realHalfOpenBoxes n) C H)
    (hSupport : ∀ A ∈ H, HasRealBoxEndpointSupport n K A) (hCut : ⟨k, t⟩ₖ ∈ K)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b)
    (hs : HasIndexedExtendedSum (μ ↾ H) H s) :
    ∃ R ∈ (℘ (realHalfOpenBoxes n)) ^ H,
      (∀ A ∈ H, IsFinitePartitionIn (realHalfOpenBoxes n) A (R ‘ A)) ∧
      IsFinitePartitionIn (realHalfOpenBoxes n) C (⋃ˢ (R “ H)) ∧
      IsRealBoxCutSeparated k t (⋃ˢ (R “ H)) ∧
      HasIndexedExtendedSum (μ ↾ (⋃ˢ (R “ H))) (⋃ˢ (R “ H)) s ∧
      ∀ D ∈ ⋃ˢ (R “ H), HasRealBoxEndpointSupport n K D := by
  have hP : ℒₛₑₜ-relation[V] (fun A J ↦ IsRealBoxCutSeparated k t J ∧
      HasIndexedExtendedSum (μ ↾ J) J (μ ‘ A) ∧
      ∀ D ∈ J, HasRealBoxEndpointSupport n K D) := by definability
  obtain ⟨R, hR, hRows, hPartition, _⟩ :=
    exists_finite_partition_assembly_of_definableRelation hH hP (fun A hA ↦
      exists_realBox_supported_volume_cut_partition hn hk ht (hH.1 A hA)
        (hSupport A hA) hCut hμ hEmpty hMass)
  have hPart := fun A hA ↦ (hRows A hA).1
  have hSum := finite_partition_refinement_indexed_sum hH hR hPart hμ hEmpty hs
    (fun A hA ↦ (hRows A hA).2.2.1)
  have hChild : ∀ D ∈ ⋃ˢ (R “ H),
      (∀ x ∈ D, realLT (x ‘ k) t) ∨ (∀ x ∈ D, realLE t (x ‘ k)) := by
    intro D hD
    obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
    obtain ⟨A, hA, hAJ⟩ := mem_image_iff.mp hJ
    exact (hRows A hA).2.1 D ((value_eq_of_kpair_mem hR hAJ).symm ▸ hDJ)
  refine ⟨R, hR, hPart, hPartition, hChild, hSum, ?_⟩
  intro D hD
  obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
  obtain ⟨A, hA, hAJ⟩ := mem_image_iff.mp hJ
  exact (hRows A hA).2.2.2 D ((value_eq_of_kpair_mem hR hAJ).symm ▸ hDJ)

end LO.FirstOrder.SetTheory
