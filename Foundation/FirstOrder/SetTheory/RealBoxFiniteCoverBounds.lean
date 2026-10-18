module

public import Foundation.FirstOrder.SetTheory.RealBoxFiniteAdditivity
public import Foundation.FirstOrder.SetTheory.SemiringFiniteSourceBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite, possibly overlapping box cover bounds the volume of a box. -/
theorem realBox_finite_cover_volume_le {n μ C H t : V}
    (hn : n ∈ (ω : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b)
    (hC : C ∈ realHalfOpenBoxes n) (hH : IsFinite H)
    (hHB : H ⊆ realHalfOpenBoxes n) (hCover : C ⊆ ⋃ˢ H)
    (ht : HasIndexedExtendedSum (μ ↾ H) H t) :
    extendedNonnegativeRealLE (μ ‘ C) t :=
  (realBox_volume_isExtendedFinitePartitionAdditiveOn hn hμ hEmpty hMass).finite_cover_le
    (realHalfOpenBoxes_isSemiring hn) hμ hC hH hHB hCover ht

/-- The same inequality for finitely many terms of a box-cover sequence,
with all repeated boxes counted in the partial sum. -/
theorem realBox_finite_cover_volume_le_partialSum {n μ C f a p N : V}
    (hn : n ∈ (ω : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ l ∈ realCoordinateSpace n, ∀ u ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n l u) = realBoxVolume n l u)
    (hC : C ∈ realHalfOpenBoxes n) (hf : f ∈ realHalfOpenBoxes n ^ (ω : V))
    (hp : IsExtendedNonnegativePartialSumSequence a p) (hN : N ∈ (ω : V))
    (hTerms : ∀ i ∈ N, a ‘ i = μ ‘ (f ‘ i)) (hCover : C ⊆ ⋃ˢ (f “ N)) :
    extendedNonnegativeRealLE (μ ‘ C) (p ‘ N) :=
  (realBox_volume_isExtendedFinitePartitionAdditiveOn hn hμ hEmpty hMass).finite_cover_le_partialSum
    (realHalfOpenBoxes_isSemiring hn) hμ hC hf hp hN hTerms hCover

end LO.FirstOrder.SetTheory
