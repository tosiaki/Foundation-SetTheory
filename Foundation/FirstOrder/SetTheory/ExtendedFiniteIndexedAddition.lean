module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteIndexedSums
public import Foundation.FirstOrder.SetTheory.ExtendedFiniteSumAddition
public import Foundation.FirstOrder.SetTheory.IndexedExtendedSumInvariance
public import Foundation.FirstOrder.SetTheory.FiniteSetInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Any prescribed enumeration of a finite index set has an internal padded
sequence whose finite partial sum is the indexed sum. -/
theorem exists_extendedFiniteSumSequence_of_bijective {μ I e N : V}
    (hN : N ∈ (ω : V)) (he : Bijective e N I)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ I) :
    ∃ a p, IsExtendedNonnegativePartialSumSequence a p ∧
      (∀ i ∈ N, a ‘ i = μ ‘ (e ‘ i)) ∧
      (∀ i ∈ (ω : V), i ∉ N → a ‘ i = realZero) ∧
      HasIndexedExtendedSum μ I (p ‘ N) := by
  classical
  let F := fun i : V ↦ if i ∈ N then μ ‘ (e ‘ i) else realZero
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ N ∧ z = μ ‘ (e ‘ i)) ∨ (i ∉ N ∧ z = realZero)) := by
      unfold realZero
      definability
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split <;> simp_all
  have hInto : ∀ i ∈ (ω : V), F i ∈ (extendedNonnegativeReals : V) := by
    intro i _
    dsimp [F]
    split
    · next hi =>
        exact range_subset_of_mem_function hμ _ (value_mem_range hμ
          (range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi)))
    · exact zero_mem_extendedNonnegativeReals
  obtain ⟨a, ha, hag⟩ := graph_exists_mem_function_of_definableFunction ω
    extendedNonnegativeReals F hF hInto
  have hav : ∀ i ∈ (ω : V), a ‘ i = F i := fun i hi ↦
    value_eq_of_kpair_mem ha ((hag i hi _).mpr rfl)
  obtain ⟨v, hv, hvg⟩ := graph_exists_mem_function_of_definableFunction N
    extendedNonnegativeReals F hF (fun i hi ↦ hInto i (IsOrdinal.ω.transitive _ hN _ hi))
  have hvv : ∀ i ∈ N, v ‘ i = F i := fun i hi ↦
    value_eq_of_kpair_mem hv ((hvg i hi _).mpr rfl)
  obtain ⟨p, hp⟩ := exists_extendedNonnegativePartialSumSequence ha
  have hIndex := hp.prefix_to_indexed hN hv (fun i hi ↦
    (hvv i hi).trans (hav i (IsOrdinal.ω.transitive _ hN _ hi)).symm)
  have hSets : finiteExtendedSubsums v N = finiteExtendedSubsums μ I :=
    finiteExtendedSubsums_eq_of_bijective_relabelling he (by
      intro i hi
      rw [hvv i hi]
      simp only [F, if_pos hi])
  refine ⟨a, p, hp, ?_, ?_, hμ, ?_⟩
  · intro i hi
    rw [hav i (IsOrdinal.ω.transitive _ hN _ hi)]
    simp only [F, if_pos hi]
  · intro i hi hnot
    rw [hav i hi]
    simp only [F, if_neg hnot]
  · rw [← hSets]
    exact hIndex.2

/-- Pointwise addition commutes with an indexed sum on a finite set,
including infinite terms. -/
theorem HasIndexedExtendedSum.finite_add {μ ν ρ I s t : V}
    (hs : HasIndexedExtendedSum μ I s) (ht : HasIndexedExtendedSum ν I t)
    (hI : IsFinite I) (hρ : ρ ∈ (extendedNonnegativeReals : V) ^ I)
    (hTerms : ∀ i ∈ I, ρ ‘ i = extendedNonnegativeRealAdd (μ ‘ i) (ν ‘ i)) :
    HasIndexedExtendedSum ρ I (extendedNonnegativeRealAdd s t) := by
  obtain ⟨N, hN, hCard⟩ := hI
  obtain ⟨e, he⟩ := hCard.symm.exists_bijective
  obtain ⟨a, p, hp, hav, _, hps⟩ := exists_extendedFiniteSumSequence_of_bijective hN he hs.1
  obtain ⟨b, q, hq, hbv, _, hqt⟩ := exists_extendedFiniteSumSequence_of_bijective hN he ht.1
  obtain ⟨c, r, hr, hcv, _, hrt⟩ := exists_extendedFiniteSumSequence_of_bijective hN he hρ
  have hsum : r ‘ N = extendedNonnegativeRealAdd (p ‘ N) (q ‘ N) := by
    apply hp.prefix_add hq hr hN
    intro i hi
    rw [hcv i hi, hav i hi, hbv i hi]
    exact hTerms _ (range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi))
  rwa [hsum, hps.unique hs, hqt.unique ht] at hrt

end LO.FirstOrder.SetTheory
