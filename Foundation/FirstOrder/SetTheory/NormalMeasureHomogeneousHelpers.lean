module

public import Foundation.FirstOrder.SetTheory.NormalUltrafilterPressingDown
public import Foundation.FirstOrder.SetTheory.FilterCompleteness
public import Foundation.FirstOrder.SetTheory.FiniteSubsetTransport
public import Foundation.FirstOrder.SetTheory.RamseyCardinal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A coloring of a filter member with fewer than kappa colors has a fiber
in a kappa-complete ultrafilter. The color set need not be an ordinal. -/
theorem IsUltrafilterOn.small_coloring_fiber {U κ S C f : V}
    (hU : IsUltrafilterOn U κ) (hc : IsCardinalCompleteFilterOn U κ κ)
    (hAC : HasChoice V) (hS : S ∈ U) (hC : C <# κ) (hf : f ∈ C ^ S) :
    ∃ c ∈ C, functionLevelSet f S c ∈ U := by
  by_contra hn
  push_neg at hn
  have hSκ := hU.1.subset_space S hS
  obtain ⟨D, hD, hg⟩ := graph_exists_mem_function_of_definableFunction C U
    (fun c ↦ κ \ functionLevelSet f S c) (by definability) (fun c hc ↦
      (hU.complement_mem_iff (subset_trans sep_subset hSκ)).mpr (hn c hc))
  have hle := hAC.range_cardLE hD
  have hi := hc.2 (range D) (range_subset_of_mem_function hD)
    ⟨hle.trans hC.1, fun hh ↦ hC.2 (hh.trans hle)⟩
  obtain ⟨x, hx⟩ := hU.1.member_nonempty (hU.1.inter_mem _ hS _ hi)
  obtain ⟨hxS, hxI⟩ := mem_inter_iff.mp hx
  have hfx := range_subset_of_mem_function hf _ (value_mem_range hf hxS)
  have hh := (mem_intersectionWithin.mp hxI).2 _
    (mem_range_of_kpair_mem ((hg _ hfx _).mpr rfl))
  exact (mem_sdiff_iff.mp hh).2 (mem_functionLevelSet.mpr ⟨hxS, rfl⟩)

/-- Split off the least point of a finite nonempty subset of an ordinal. -/
theorem finite_ordinal_subset_split_first {q κ n : V} (hκ : IsOrdinal κ)
    (hn : n ∈ (ω : V)) (hqκ : q ⊆ κ) (hq : q ≋ succ n) :
    ∃ x ∈ q, ∃ s, s ⊆ q ∧ (∀ y ∈ s, x ∈ y) ∧ s ≋ n ∧ q = insert x s := by
  have hne : IsNonempty q := by
    obtain ⟨e, he, _⟩ := hq.ge
    obtain ⟨x, hx, _⟩ := exists_of_mem_function he n (mem_succ_self n)
    exact ⟨x, hx⟩
  letI := hne
  let x := ⋂ˢ q
  have hx : x ∈ q := IsOrdinal.sInter_mem (fun y hy ↦ hκ.of_mem (hqκ y hy))
  refine ⟨x, hx, q \ {x}, fun y hy ↦ (mem_sdiff_iff.mp hy).1, ?_,
    sdiff_singleton_cardEQ_of_finite_succ hn hq hx, ?_⟩
  · intro y hy
    have hyq := (mem_sdiff_iff.mp hy).1
    letI := hκ.of_mem (hqκ x hx)
    letI := hκ.of_mem (hqκ y hyq)
    have hsub : x ⊆ y := sInter_subset_of_mem_of_nonempty hyq
    rcases IsOrdinal.subset_iff.mp hsub with he | hm
    · exact ((mem_sdiff_iff.mp hy).2 (mem_singleton_iff.mpr he.symm)).elim
    · exact hm
  · ext y
    simp only [mem_insert, mem_sdiff_iff, mem_singleton_iff]
    constructor
    · intro hy
      by_cases he : y = x
      · exact Or.inl he
      · exact Or.inr ⟨hy, he⟩
    · rintro (rfl | hy)
      · exact hx
      · exact hy.1

end LO.FirstOrder.SetTheory
