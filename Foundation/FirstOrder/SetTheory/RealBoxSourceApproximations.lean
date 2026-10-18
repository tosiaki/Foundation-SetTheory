module

public import Foundation.FirstOrder.SetTheory.RealBoxApproximation
public import Foundation.FirstOrder.SetTheory.SemiringApproximationSubadditivity

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem finite_mass_le_add_error {x y ε : V}
    (hx : x ∈ (extendedNonnegativeReals : V))
    (hy : y ∈ (extendedNonnegativeReals : V)) (hyR : y ∈ (reals : V))
    (hε : realLT realZero ε) (hBound : realLT x (realAdd y ε)) :
    extendedNonnegativeRealLE x (extendedNonnegativeRealAdd y ε) := by
  have hεE : ε ∈ (extendedNonnegativeReals : V) :=
    mem_extendedNonnegativeReals.mpr (Or.inr (realLE_of_realLT hε))
  refine ⟨hx, extendedNonnegativeRealAdd_mem hy hεE, ?_⟩
  rw [extendedNonnegativeRealAdd_eq_realAdd hyR hε.2.1]
  exact (realLE_of_realLT hBound).2.2

/-- Any extended-valued source agreeing with real box volume has compact
inner approximations. The compact intermediary is a closed box, not a
member of the half-open box semiring. The empty source uses the empty set. -/
theorem realBox_volume_hasCompactInnerApproximations {μ n : V}
    (hn : n ∈ (ω : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) :
    HasCompactInnerApproximations μ (realHalfOpenBoxes n)
      (topologicalPower (realMetricTopologicalSpace : V) n) := by
  classical
  intro C hC ε hε
  by_cases hCe : C = ∅
  · subst C
    refine ⟨∅, realHalfOpenBoxes_empty_mem n, ∅, IsCompactSubset.empty _,
      empty_subset _, empty_subset _, ?_⟩
    have hZero := range_subset_of_mem_function hμ _
      (value_mem_range hμ (realHalfOpenBoxes_empty_mem n))
    have hZeroR : μ ‘ (∅ : V) ∈ (reals : V) := by
      rw [hEmpty]
      exact realZero_mem_reals
    apply finite_mass_le_add_error hZero hZero hZeroR hε
    rw [hEmpty, realAdd_zero_left hε.2.1]
    exact hε
  · rcases mem_realHalfOpenBoxes.mp hC with hEmptyC | ⟨a, ha, b, hb, rfl⟩
    · exact False.elim (hCe hEmptyC)
    obtain ⟨u, hu, hInner, hInside, hVolume⟩ :=
      exists_realHalfOpenBox_inner_volume_approximation hn ha hb hCe hε
    have hE : realHalfOpenBox n a u ∈ realHalfOpenBoxes n :=
      mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, u, hu, rfl⟩)
    refine ⟨realHalfOpenBox n a u, hE, realClosedBox n a u,
      realClosedBox_isCompactSubset hn ha hu, hInner, hInside, ?_⟩
    have hOld := range_subset_of_mem_function hμ _ (value_mem_range hμ hC)
    have hNew := range_subset_of_mem_function hμ _ (value_mem_range hμ hE)
    have hNewR : μ ‘ (realHalfOpenBox n a u) ∈ (reals : V) := by
      rw [hMass a ha u hu]
      exact realBoxVolume_mem_reals hn ha hu
    apply finite_mass_le_add_error hOld hNew hNewR hε
    rw [hMass a ha b hb, hMass a ha u hu]
    exact hVolume

/-- Any source agreeing with real box volume has open outer approximations.
The open intermediary is contained in an enlarged half-open source box.
The empty source uses the ambient open empty set. No choice is required. -/
theorem realBox_volume_hasOpenOuterApproximations {μ n : V}
    (hn : n ∈ (ω : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) :
    HasOpenOuterApproximations μ (realHalfOpenBoxes n)
      (topologicalPower (realMetricTopologicalSpace : V) n) := by
  classical
  intro C hC ε hε
  by_cases hCe : C = ∅
  · subst C
    refine ⟨∅, realHalfOpenBoxes_empty_mem n, ∅,
      (topologicalPower_isTopologicalSpace (realMetricTopologicalSpace : V) n).empty_mem_topology,
      empty_subset _, empty_subset _, ?_⟩
    have hZero := range_subset_of_mem_function hμ _
      (value_mem_range hμ (realHalfOpenBoxes_empty_mem n))
    have hZeroR : μ ‘ (∅ : V) ∈ (reals : V) := by
      rw [hEmpty]
      exact realZero_mem_reals
    apply finite_mass_le_add_error hZero hZero hZeroR hε
    rw [hEmpty, realAdd_zero_left hε.2.1]
    exact hε
  · rcases mem_realHalfOpenBoxes.mp hC with hEmptyC | ⟨a, ha, b, hb, rfl⟩
    · exact False.elim (hCe hEmptyC)
    obtain ⟨l, hl, hInside, hOuter, hVolume⟩ :=
      exists_realHalfOpenBox_outer_volume_approximation hn ha hb hCe hε
    have hF : realHalfOpenBox n l b ∈ realHalfOpenBoxes n :=
      mem_realHalfOpenBoxes.mpr (Or.inr ⟨l, hl, b, hb, rfl⟩)
    refine ⟨realHalfOpenBox n l b, hF, realOpenBox n l b,
      realOpenBox_mem_topology hn, hInside, hOuter, ?_⟩
    have hOld := range_subset_of_mem_function hμ _ (value_mem_range hμ hC)
    have hNew := range_subset_of_mem_function hμ _ (value_mem_range hμ hF)
    have hOldR : μ ‘ (realHalfOpenBox n a b) ∈ (reals : V) := by
      rw [hMass a ha b hb]
      exact realBoxVolume_mem_reals hn ha hb
    apply finite_mass_le_add_error hNew hOld hOldR hε
    rw [hMass l hl b hb, hMass a ha b hb]
    exact hVolume

end LO.FirstOrder.SetTheory
