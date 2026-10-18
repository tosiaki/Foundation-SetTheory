module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteReindexBounds
public import Foundation.FirstOrder.SetTheory.FinitePairPrefixBounds
public import Foundation.FirstOrder.SetTheory.IndexedExtendedSums

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Arbitrary finite subsums of a nonnegative sequence are bounded by
its sequential sum, independently of the order of the finite enumeration. -/
theorem IsFiniteIndexedExtendedSubsum.le_sequentialSum {a s u : V}
    (h : IsFiniteIndexedExtendedSubsum a ω s) (hu : HasExtendedNonnegativeSum a u) :
    extendedNonnegativeRealLE s u := by
  classical
  obtain ⟨J, hJ, n, hn, f, hf, b, p, hp, hTerms, rfl⟩ := h
  obtain ⟨q, hq, hSup⟩ := hu
  let F : V → V := fun i ↦ if i ∈ n then f ‘ i else 0
  have hDef : ℒₛₑₜ-function₁[V] F := by
    have hR : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ n ∧ z = f ‘ i) ∨ (i ∉ n ∧ z = 0)) := by definability
    apply hR.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split_ifs <;> simp_all
  obtain ⟨e, he, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) ω F hDef (by
      intro i hi
      dsimp [F]
      split_ifs with hin
      · exact hJ _ (range_subset_of_mem_function hf.mem_function _
          (value_mem_range hf.mem_function hin))
      · exact zero_mem_ω)
  have hVal : ∀ i ∈ n, e ‘ i = f ‘ i := by
    intro i hi
    have hEq := value_eq_of_kpair_mem he
      ((hGraph i (IsOrdinal.ω.transitive _ hn _ hi) _).mpr rfl)
    simpa only [F, if_pos hi] using hEq
  obtain ⟨K, hK, hBound⟩ := finite_prefix_bounded he n hn
  have hInj : ∀ i ∈ n, ∀ j ∈ n, e ‘ i = e ‘ j → i = j := by
    intro i hi j hj hEq
    rw [hVal i hi, hVal j hj] at hEq
    obtain ⟨x, _, hix⟩ := exists_of_mem_function hf.mem_function i hi
    obtain ⟨y, _, hjy⟩ := exists_of_mem_function hf.mem_function j hj
    have hxy : x = y := (value_eq_of_kpair_mem hf.mem_function hix).symm.trans
      (hEq.trans (value_eq_of_kpair_mem hf.mem_function hjy))
    exact hf.injective i j y (hxy ▸ hix) hjy
  have hFinite := finite_reindexedPartialSum_le hn hK hp hq he hBound hInj
    (fun i hi ↦ by rw [hVal i hi]; exact hTerms i hi)
  exact extendedNonnegativeRealLE_trans hFinite
    (hSup.1.2 _ (value_mem_range hq.2.1 hK))

theorem HasExtendedNonnegativeSum.to_indexed {a s : V}
    (hs : HasExtendedNonnegativeSum a s) : HasIndexedExtendedSum a ω s := by
  obtain ⟨p, hp, hSup⟩ := hs
  have hs : HasExtendedNonnegativeSum a s := ⟨p, hp, hSup⟩
  refine ⟨hp.1, ⟨hSup.1.1, ?_⟩, ?_⟩
  · intro x hx
    exact (mem_finiteExtendedSubsums.mp hx).2.le_sequentialSum hs
  · intro u hu
    apply hSup.2
    refine ⟨hu.1, ?_⟩
    intro x hx
    obtain ⟨n, hnx⟩ := mem_range_iff.mp hx
    have hn := (mem_of_mem_functions hp.2.1 hnx).1
    exact hu.2 x ((value_eq_of_kpair_mem hp.2.1 hnx) ▸
      hp.partialSum_mem_finiteExtendedSubsums hn)

theorem hasIndexedExtendedSum_omega_iff {a s : V} :
    HasIndexedExtendedSum a ω s ↔ HasExtendedNonnegativeSum a s := by
  constructor
  · intro hs
    obtain ⟨t, ht⟩ := exists_extendedNonnegativeSum hs.1
    have hEq := hs.unique ht.to_indexed
    exact hEq.symm ▸ ht
  · exact HasExtendedNonnegativeSum.to_indexed

end LO.FirstOrder.SetTheory
