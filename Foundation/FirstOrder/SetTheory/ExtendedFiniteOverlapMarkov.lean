module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteMeasureMarkov
public import Foundation.FirstOrder.SetTheory.RealFiniteSumExchange

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Finite overlap accounting followed by elementary Markov. The cells f
are disjoint. Matrix entries distribute the original costs c among these
cells; checked row and column running sums show that the weighted cell
cost d and the original cost c have the same total. No cost inequality,
integration result, or choice principle is assumed. -/
theorem IsOuterMeasureOn.finite_matrix_weighted_subfamily_markov
    {μ X f a d q c p T P U Q K N J r : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V))
    (hd : IsRealPartialSumSequence d q) (hc : IsRealPartialSumSequence c p)
    (hK : K ∈ (ω : V)) (hN : N ∈ (ω : V))
    (hMeas : ∀ i ∈ K, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ K, μ ‘ (f ‘ i) ∈ (reals : V))
    (hNonneg : ∀ i ∈ K, realLE realZero (a ‘ i))
    (hCellCosts : ∀ i ∈ K, d ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i)))
    (hRows : ∀ i ∈ K, IsRealPartialSumSequence (T ‘ i) (P ‘ i))
    (hCols : ∀ j ∈ N, IsRealPartialSumSequence (U ‘ j) (Q ‘ j))
    (hTranspose : ∀ i ∈ K, ∀ j ∈ N, (T ‘ i) ‘ j = (U ‘ j) ‘ i)
    (hRowTotals : ∀ i ∈ K, d ‘ i = (P ‘ i) ‘ N)
    (hColTotals : ∀ j ∈ N, c ‘ j = (Q ‘ j) ‘ K)
    (hr : realLT realZero r) (hJK : J ⊆ K)
    (hThreshold : ∀ i ∈ J, realLE r (a ‘ i)) :
    realLE (realMul r (μ ‘ (⋃ˢ (f “ J)))) (p ‘ N) := by
  have hAccounting := real_finite_sum_exchange hd hc hK hN
    hRows hCols hTranspose hRowTotals hColTotals
  have hBound := hμ.finite_weighted_subfamily_le_partialSum hf hd hK hMeas
    hDisjoint hFinite hNonneg hCellCosts hr hJK hThreshold
  simpa only [hAccounting] using hBound

/-- The threshold-selected form of finite matrix overlap accounting. -/
theorem IsOuterMeasureOn.finite_matrix_simple_markov
    {μ X f a d q c p T P U Q K N r : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V))
    (hd : IsRealPartialSumSequence d q) (hc : IsRealPartialSumSequence c p)
    (hK : K ∈ (ω : V)) (hN : N ∈ (ω : V))
    (hMeas : ∀ i ∈ K, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ K, μ ‘ (f ‘ i) ∈ (reals : V))
    (hNonneg : ∀ i ∈ K, realLE realZero (a ‘ i))
    (hCellCosts : ∀ i ∈ K, d ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i)))
    (hRows : ∀ i ∈ K, IsRealPartialSumSequence (T ‘ i) (P ‘ i))
    (hCols : ∀ j ∈ N, IsRealPartialSumSequence (U ‘ j) (Q ‘ j))
    (hTranspose : ∀ i ∈ K, ∀ j ∈ N, (T ‘ i) ‘ j = (U ‘ j) ‘ i)
    (hRowTotals : ∀ i ∈ K, d ‘ i = (P ‘ i) ‘ N)
    (hColTotals : ∀ j ∈ N, c ‘ j = (Q ‘ j) ‘ K)
    (hr : realLT realZero r) :
    realLE (realMul r (μ ‘ (⋃ˢ (f “ {i ∈ K; realLE r (a ‘ i)})))) (p ‘ N) :=
  hμ.finite_matrix_weighted_subfamily_markov hf hd hc hK hN hMeas hDisjoint
    hFinite hNonneg hCellCosts hRows hCols hTranspose hRowTotals hColTotals hr
    sep_subset (fun _ hi ↦ (mem_sep_iff.mp hi).2)

/-- A finite-mass Markov estimate descends to an arbitrary subset of its
selected support, without requiring that subset to be measurable. -/
theorem IsOuterMeasureOn.realMass_mul_le_of_subset
    {μ X A C r t : V} (hμ : IsOuterMeasureOn μ X)
    (hA : A ⊆ X) (hC : C ⊆ X) (hAC : A ⊆ C)
    (hCR : μ ‘ C ∈ (reals : V)) (hr : realLT realZero r)
    (hBound : realLE (realMul r (μ ‘ C)) t) :
    μ ‘ A ∈ (reals : V) ∧ realLE (realMul r (μ ‘ A)) t := by
  have hMass := hμ.2.2.1 A hA C hC hAC
  exact ⟨hMass.finite_of_right_real hCR,
    realLE_trans (realLE_mul_left_of_pos hr (hMass.to_realLE hCR)) hBound⟩

end LO.FirstOrder.SetTheory
