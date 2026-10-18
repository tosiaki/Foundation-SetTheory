module

public import Foundation.FirstOrder.SetTheory.RealClosedBoxes
public import Foundation.FirstOrder.SetTheory.RealBoxFiniteAdditivity
public import Foundation.FirstOrder.SetTheory.SemiringCompactCoverBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A half-open source box inside a closed box is bounded by a countable
box-cover cost whenever open subsets of the cover members cover the closed
box. This is the compactness step in the volume subadditivity argument;
the necessary inner/outer volume approximations are separate hypotheses. -/
theorem realBox_compact_cover_volume_le {n μ a b E f g c s : V}
    (hn : n ∈ (ω : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ l ∈ realCoordinateSpace n, ∀ u ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n l u) = realBoxVolume n l u)
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n)
    (hE : E ∈ realHalfOpenBoxes n) (hInside : E ⊆ realClosedBox n a b)
    (hf : f ∈ (realHalfOpenBoxes n) ^ (ω : V))
    (hg : g ∈ (Topology.topology
      (topologicalPower (realMetricTopologicalSpace : V) n)) ^ (ω : V))
    (hContain : ∀ i ∈ (ω : V), g ‘ i ⊆ f ‘ i)
    (hCover : realClosedBox n a b ⊆ ⋃ˢ range g)
    (hs : HasExtendedNonnegativeSum c s)
    (hTerms : ∀ i ∈ (ω : V), c ‘ i = μ ‘ (f ‘ i)) :
    extendedNonnegativeRealLE (μ ‘ E) s :=
  (realBox_volume_isExtendedFinitePartitionAdditiveOn hn hμ hEmpty hMass).compact_cover_le
    (realHalfOpenBoxes_isSemiring hn) hμ hE
    (realClosedBox_isCompactSubset hn ha hb) hInside hf hg hContain hCover hs hTerms

end LO.FirstOrder.SetTheory
