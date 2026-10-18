module

public import Foundation.FirstOrder.SetTheory.RealBoxVolumeSumSequences
public import Foundation.FirstOrder.SetTheory.RealFiniteIndexedSums
public import Foundation.FirstOrder.SetTheory.IndexedExtendedSumInvariance

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsRealBoxVolumeSumSequence.prefix_to_indexed {n A B s p N f : V}
    (hs : IsRealBoxVolumeSumSequence n A B s p)
    (hn : n ∈ (ω : V)) (hN : N ∈ (ω : V))
    (hA : A ∈ realCoordinateSpace n ^ (ω : V))
    (hB : B ∈ realCoordinateSpace n ^ (ω : V))
    (hf : f ∈ (extendedNonnegativeReals : V) ^ N)
    (hTerms : ∀ i ∈ N, f ‘ i = realBoxVolume n (A ‘ i) (B ‘ i)) :
    HasIndexedExtendedSum f N (p ‘ N) := by
  refine hs.1.prefix_to_indexed ?_ hN hf ?_
  · intro i hi
    rw [hs.2 i hi]
    exact realBoxVolume_nonnegative hn
      (range_subset_of_mem_function hA _ (value_mem_range hA hi))
      (range_subset_of_mem_function hB _ (value_mem_range hB hi))
  · intro i hi
    rw [hTerms i hi, hs.2 i (IsOrdinal.ω.transitive _ hN _ hi)]

/-- A bijective enumeration of a finite box family transports the enumerated
volume sum to its set-indexed sum, with no dependence on the enumeration order. -/
theorem IsRealBoxVolumeSumSequence.relabelled_indexed {n A B s p N H e μ : V}
    (hs : IsRealBoxVolumeSumSequence n A B s p)
    (hn : n ∈ (ω : V)) (hN : N ∈ (ω : V))
    (hA : A ∈ realCoordinateSpace n ^ (ω : V))
    (hB : B ∈ realCoordinateSpace n ^ (ω : V))
    (he : Bijective e N H) (hμ : μ ∈ (extendedNonnegativeReals : V) ^ H)
    (hTerms : ∀ i ∈ N, μ ‘ (e ‘ i) = realBoxVolume n (A ‘ i) (B ‘ i)) :
    HasIndexedExtendedSum μ H (p ‘ N) := by
  have hF : ℒₛₑₜ-function₁[V] (fun i ↦ μ ‘ (e ‘ i)) :=
    Language.DefinableFunction₂.comp (F := value) (.const μ)
      (Language.DefinableFunction₂.comp (F := value) (.const e) (.projection 0))
  obtain ⟨f, hf, hfg⟩ := graph_exists_mem_function_of_definableFunction N
    extendedNonnegativeReals (fun i ↦ μ ‘ (e ‘ i)) hF (fun i hi ↦
      range_subset_of_mem_function hμ _ (value_mem_range hμ
        (range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi))))
  have hfv : ∀ i ∈ N, f ‘ i = μ ‘ (e ‘ i) := fun i hi ↦
    value_eq_of_kpair_mem hf ((hfg i hi _).mpr rfl)
  have hSum := hs.prefix_to_indexed hn hN hA hB hf
    (fun i hi ↦ (hfv i hi).trans (hTerms i hi))
  refine ⟨hμ, ?_⟩
  have hSup := hSum.2
  rw [finiteExtendedSubsums_eq_of_bijective_relabelling he hfv] at hSup
  exact hSup

end LO.FirstOrder.SetTheory
