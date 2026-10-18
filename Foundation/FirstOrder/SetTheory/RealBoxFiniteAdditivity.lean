module

public import Foundation.FirstOrder.SetTheory.RealBoxGridComparison
public import Foundation.FirstOrder.SetTheory.SemiringSourceMonotonicity
public import Foundation.FirstOrder.SetTheory.RealBoxSemiring

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Half-open box volume is additive on arbitrary finite disjoint partitions,
not only on partitions obtained by successive coordinate cuts. This is ZF. -/
theorem realBox_finite_partition_volume_sum {n C H μ : V}
    (hn : n ∈ (ω : V)) (hC : C ∈ realHalfOpenBoxes n)
    (hH : IsFinitePartitionIn (realHalfOpenBoxes n) C H)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) :
    HasIndexedExtendedSum (μ ↾ H) H (μ ‘ C) := by
  have hRestriction := restrict_mem_function_of_mapsTo hμ hH.1 (fun D hD ↦
    range_subset_of_mem_function hμ _ (value_mem_range hμ (hH.1 D hD)))
  obtain ⟨s, hs⟩ := exists_indexedExtendedSum hRestriction
  have hAll : insert C H ⊆ realHalfOpenBoxes n := by
    intro A hA
    rcases mem_insert.mp hA with rfl | hA
    · exact hC
    · exact hH.1 A hA
  obtain ⟨K, hKF, hCuts, hEndpoints⟩ := exists_realBox_partition_endpoint_cuts hn
    (by change IsFinite (({C} : V) ∪ H); exact (IsFinite.singleton C).union hH.2.1) hAll
  have hCS : HasRealBoxEndpointSupport n K C :=
    hEndpoints C (mem_insert.mpr (Or.inl rfl))
  have hHS : ∀ A ∈ H, HasRealBoxEndpointSupport n K A :=
    fun A hA ↦ hEndpoints A (mem_insert.mpr (Or.inr hA))
  obtain ⟨G, hG, hGSep, hGSum, hGS⟩ :=
    exists_realBox_supported_volume_grid_partition hn hC hKF hCuts hCS hμ hEmpty hMass
  obtain ⟨F, hF, hFSep, hFSum, hFS⟩ :=
    exists_realBox_supported_volume_grid_refinement hn hH hKF hCuts hHS hμ hEmpty hMass hs
  have hEq := realBox_supported_grids_sum_eq hG hF hGS hFS hGSep hFSep
    hμ hEmpty hGSum hFSum
  exact hEq.symm ▸ hs

/-- The volume assignment satisfies the finite-additivity contract used by
the semiring-generated outer-measure construction. -/
theorem realBox_volume_isExtendedFinitePartitionAdditiveOn {n μ : V}
    (hn : n ∈ (ω : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) :
    IsExtendedFinitePartitionAdditiveOn μ (realHalfOpenBoxes n) := by
  refine ⟨hEmpty, ?_⟩
  intro C hC H hHB hHF hHU hHD
  exact realBox_finite_partition_volume_sum hn hC ⟨hHB, hHF, hHU, hHD⟩ hμ hEmpty hMass

/-- Volume is monotone between half-open boxes, by finite additivity on their
semiring rather than by a coordinate-specific comparison. -/
theorem realBox_volume_mono {n μ C A : V}
    (hn : n ∈ (ω : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b)
    (hC : C ∈ realHalfOpenBoxes n) (hA : A ∈ realHalfOpenBoxes n)
    (hCA : C ⊆ A) : extendedNonnegativeRealLE (μ ‘ C) (μ ‘ A) :=
  (realBox_volume_isExtendedFinitePartitionAdditiveOn hn hμ hEmpty hMass).source_mono
    (realHalfOpenBoxes_isSemiring hn) hμ hC hA hCA

/-- There is an internal, finite-valued, nonnegative volume function on the
box semiring satisfying arbitrary finite-partition additivity. -/
theorem exists_finitelyAdditive_realHalfOpenBoxVolumeFunction {n : V}
    (hn : n ∈ (ω : V)) :
    ∃ μ, μ ∈ (reals : V) ^ realHalfOpenBoxes n ∧
      μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n ∧
      (∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
        μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) ∧
      IsExtendedFinitePartitionAdditiveOn μ (realHalfOpenBoxes n) := by
  obtain ⟨μ, hμ, hEmpty, hMass, hNonneg⟩ := exists_realHalfOpenBoxVolumeFunction hn
  have hExtended : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n := by
    apply mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function hμ)
    intro r hr
    obtain ⟨C, hC, hValue⟩ := function_range_preimage hμ hr
    exact mem_extendedNonnegativeReals.mpr (Or.inr (hValue ▸ hNonneg C hC))
  exact ⟨μ, hμ, hExtended, hMass,
    realBox_volume_isExtendedFinitePartitionAdditiveOn hn hExtended hEmpty hMass⟩

end LO.FirstOrder.SetTheory
