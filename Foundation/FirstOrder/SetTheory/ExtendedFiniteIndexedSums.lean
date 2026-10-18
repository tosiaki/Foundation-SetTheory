module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteReindexBounds
public import Foundation.FirstOrder.SetTheory.IndexedExtendedSums

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The indexed sum over a finite ordinal is its sequential partial sum.
The infinite sequence need only agree with the finite function before N. -/
theorem IsExtendedNonnegativePartialSumSequence.prefix_to_indexed {a p b N : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p) (hN : N ∈ (ω : V))
    (hb : b ∈ (extendedNonnegativeReals : V) ^ N)
    (hTerms : ∀ i ∈ N, b ‘ i = a ‘ i) : HasIndexedExtendedSum b N (p ‘ N) := by
  classical
  have hpN := range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hN)
  have hFull : p ‘ N ∈ finiteExtendedSubsums b N := by
    have hid : Bijective (identity N) N N := by
      refine ⟨identity_mem_function N, identity_injective N, ?_⟩
      ext y
      simp only [mem_range_iff, kpair_mem_identity_iff]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨y, hy, rfl⟩⟩
    refine mem_finiteExtendedSubsums.mpr ⟨hpN, N, subset_refl N, N, hN,
      identity N, hid, a, p, hp, ?_, rfl⟩
    intro i hi
    have hId : (identity N) ‘ i = i :=
      value_eq_of_kpair_mem hid.mem_function (kpair_mem_identity_iff.mpr ⟨hi, rfl⟩)
    rw [hId, hTerms i hi]
  refine ⟨hb, ⟨hpN, ?_⟩, fun u hu ↦ hu.2 _ hFull⟩
  intro s hs
  obtain ⟨J, hJN, M, hM, e, he, t, q, hq, ht, rfl⟩ := (mem_finiteExtendedSubsums.mp hs).2
  let F := fun i : V ↦ if i ∈ M then e ‘ i else 0
  have hFd : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ M ∧ z = e ‘ i) ∨ (i ∉ M ∧ z = 0)) := by definability
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split <;> simp_all
  obtain ⟨f, hf, hfg⟩ := graph_exists_mem_function_of_definableFunction ω ω F hFd (by
    intro i _
    dsimp [F]
    split
    · next hi =>
      exact IsOrdinal.ω.transitive _ hN _ (hJN _
        (range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi)))
    · exact zero_mem_ω)
  have hfv : ∀ i ∈ M, f ‘ i = e ‘ i := by
    intro i hi
    have hv := value_eq_of_kpair_mem hf
      ((hfg i (IsOrdinal.ω.transitive _ hM _ hi) _).mpr rfl)
    simpa only [F, if_pos hi] using hv
  have hBound : ∀ i ∈ M, f ‘ i ∈ N := by
    intro i hi
    rw [hfv i hi]
    exact hJN _ (range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi))
  have hInj : ∀ i ∈ M, ∀ j ∈ M, f ‘ i = f ‘ j → i = j := by
    intro i hi j hj hij
    rw [hfv i hi, hfv j hj] at hij
    obtain ⟨x, _, hix⟩ := exists_of_mem_function he.mem_function i hi
    obtain ⟨y, _, hjy⟩ := exists_of_mem_function he.mem_function j hj
    have hxy : x = y := (value_eq_of_kpair_mem he.mem_function hix).symm.trans
      (hij.trans (value_eq_of_kpair_mem he.mem_function hjy))
    exact he.injective i j y (hxy ▸ hix) hjy
  apply finite_reindexedPartialSum_le hM hN hq hp hf hBound hInj
  intro i hi
  rw [hfv i hi, ht i hi, hTerms _ (hJN _
    (range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi)))]

end LO.FirstOrder.SetTheory
