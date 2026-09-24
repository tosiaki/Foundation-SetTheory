module

public import Foundation.FirstOrder.SetTheory.SmallSubsetClub

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsSubsetIncreasingFunction.mono {f α Y i j : V}
    (hf : IsSubsetIncreasingFunction f α Y) (hα : IsOrdinal α)
    (hi : i ∈ α) (hj : j ∈ α) (hij : i ⊆ j) : f ‘ i ⊆ f ‘ j := by
  letI := hα.of_mem hi
  letI := hα.of_mem hj
  rcases IsOrdinal.subset_iff.mp hij with he | hm
  · rw [he]
  · exact hf.2 i hi j hj hm

/-- A tail of an increasing sequence has the same union. Clamping the earlier
indices to the first tail index avoids choosing a new enumeration of the tail.
This lemma needs no choice or regularity. -/
theorem IsClosedInSmallSubsets.union_mem_of_eventually_mem {C X κ f α Y n : V}
    (hC : IsClosedInSmallSubsets C X κ) (hκ : IsOrdinal κ) (hακ : α ∈ κ)
    (hf : IsSubsetIncreasingFunction f α Y) (hn : n ∈ α)
    (hTail : ∀ i ∈ α, n ⊆ i → f ‘ i ∈ C) : ⋃ˢ range f ∈ C := by
  have hα := hκ.of_mem hακ
  letI := hα
  letI := hα.of_mem hn
  have hMax (i : V) (hi : i ∈ α) : n ∪ i ∈ α := by
    letI := hα.of_mem hi
    rcases IsOrdinal.subset_or_supset (α := n) (β := i) with h | h
    · exact (union_eq_iff_left.mpr h).symm ▸ hi
    · exact (union_eq_iff_right.mpr h).symm ▸ hn
  obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction α C
    (fun i ↦ f ‘ (n ∪ i)) (by definability)
    (fun i hi ↦ hTail _ (hMax i hi) (subset_union_left _ _))
  have hgv (i : V) (hi : i ∈ α) : g ‘ i = f ‘ (n ∪ i) :=
    value_eq_of_kpair_mem hg ((hgg i hi _).mpr rfl)
  have hgInc : IsSubsetIncreasingFunction g α C := by
    refine ⟨hg, fun i hi j hj hij ↦ ?_⟩
    rw [hgv i hi, hgv j hj]
    apply hf.mono hα (hMax i hi) (hMax j hj)
    intro x hx
    rcases mem_union_iff.mp hx with hx | hx
    · exact mem_union_iff.mpr (Or.inl hx)
    · exact mem_union_iff.mpr (Or.inr ((hα.of_mem hj).transitive i hij x hx))
  have hEq : ⋃ˢ range g = ⋃ˢ range f := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hiy⟩ := mem_range_iff.mp hy
      have hi := (mem_of_mem_functions hg hiy).1
      have he := (value_eq_of_kpair_mem hg hiy).symm.trans (hgv i hi)
      exact mem_sUnion_iff.mpr ⟨f ‘ (n ∪ i), value_mem_range hf.1 (hMax i hi), he ▸ hxy⟩
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hiy⟩ := mem_range_iff.mp hy
      have hi := (mem_of_mem_functions hf.1 hiy).1
      have hxf : x ∈ f ‘ i := (value_eq_of_kpair_mem hf.1 hiy).symm ▸ hxy
      have hxg : x ∈ g ‘ i := (hgv i hi).symm ▸
        hf.mono hα hi (hMax i hi) (subset_union_right _ _) x hxf
      exact mem_sUnion_iff.mpr ⟨g ‘ i, value_mem_range hg hi, hxg⟩
  exact hEq ▸ hC.2 α hακ (by intro he; exact not_mem_empty (he ▸ hn)) g hgInc

/-- Shifting an increasing omega sequence by one preserves its union. -/
theorem IsSubsetIncreasingFunction.exists_successor_shift {f Y : V}
    (hf : IsSubsetIncreasingFunction f ω Y) :
    ∃ g, IsSubsetIncreasingFunction g ω Y ∧
      (∀ n ∈ (ω : V), g ‘ n = f ‘ (succ n)) ∧ ⋃ˢ range g = ⋃ˢ range f := by
  obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction (ω : V) Y
    (fun n ↦ f ‘ (succ n)) (by definability) (fun n hn ↦
      range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 (ω_succ_closed hn)))
  have hgv (n : V) (hn : n ∈ (ω : V)) : g ‘ n = f ‘ (succ n) :=
    value_eq_of_kpair_mem hg ((hgg n hn _).mpr rfl)
  have hs (n : V) (hn : n ∈ (ω : V)) : f ‘ n ⊆ f ‘ (succ n) :=
    hf.2 n hn (succ n) (ω_succ_closed hn) (mem_succ_self n)
  refine ⟨g, subsetIncreasing_omega_of_successor hg (fun n hn ↦ ?_), hgv, ?_⟩
  · rw [hgv n hn, hgv (succ n) (ω_succ_closed hn)]
    exact hs (succ n) (ω_succ_closed hn)
  · apply subset_antisymm
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hny⟩ := mem_range_iff.mp hy
      have hn := (mem_of_mem_functions hg hny).1
      have he := (value_eq_of_kpair_mem hg hny).symm.trans (hgv n hn)
      exact mem_sUnion_iff.mpr ⟨f ‘ (succ n), value_mem_range hf.1 (ω_succ_closed hn), he ▸ hxy⟩
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hny⟩ := mem_range_iff.mp hy
      have hn := (mem_of_mem_functions hf.1 hny).1
      have hxf := (value_eq_of_kpair_mem hf.1 hny).symm ▸ hxy
      exact mem_sUnion_iff.mpr ⟨g ‘ n, value_mem_range hg hn,
        (hgv n hn).symm ▸ hs n hn x hxf⟩

end LO.FirstOrder.SetTheory
