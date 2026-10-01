module

public import Foundation.FirstOrder.SetTheory.CardinalTreeCones
public import Foundation.FirstOrder.SetTheory.TreeCuts
public import Foundation.FirstOrder.SetTheory.FilterCompleteness

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Completeness forces one cone at each small level to belong to the ultrafilter. -/
theorem IsCardinalTree.ultrafilter_cone_at_level {R T κ U α : V}
    (h : IsCardinalTree R T κ) (hAC : HasChoice V) (hr : IsRegular κ)
    (hω : (ω : V) ∈ κ) (hU : IsUltrafilterOn U T)
    (hc : IsCardinalCompleteFilterOn U T κ) (hu : ∀ A ∈ U, κ ≤# A)
    (hα : α ∈ κ) : ∃ x ∈ treeLevel R T α, treeConeWithin R T x ∈ U := by
  by_contra hn
  have hcom (x : V) (hx : x ∈ treeLevel R T α) : T \ treeConeWithin R T x ∈ U :=
    (hU.complement_mem_iff (show treeConeWithin R T x ⊆ T from sep_subset)).mpr
      (fun hh ↦ hn ⟨x, hx, hh⟩)
  obtain ⟨q, hq, hg⟩ := graph_exists_mem_function_of_definableFunction (treeLevel R T α) U
    (fun x ↦ T \ treeConeWithin R T x) (by definability) hcom
  have hL := h.2.2.2 α hα
  have hle := hAC.range_cardLE hq
  have hi := hc.2 (range q) (range_subset_of_mem_function hq)
    ⟨hle.trans hL.1, fun hh ↦ hL.2 (hh.trans hle)⟩
  have hsub : intersectionWithin T (range q) ⊆ treeBelowHeight R T α := by
    intro y hy
    obtain ⟨hyT, hyAll⟩ := mem_intersectionWithin.mp hy
    have hnot (x : V) (hx : x ∈ treeLevel R T α) : ⟨x,y⟩ₖ ∉ R := by
      have hh := hyAll _ (mem_range_of_kpair_mem ((hg x hx _).mpr rfl))
      exact fun hxy ↦ (mem_sdiff_iff.mp hh).2 (mem_treeConeWithin.mpr ⟨hyT, hxy⟩)
    refine mem_treeBelowHeight.mpr ⟨hyT, ?_⟩
    letI := (h.2.1.nodeHeight_spec hyT).1
    letI := h.1.1.of_mem hα
    rcases IsOrdinal.mem_trichotomy (treeNodeHeight R T y) α with hlt | he | hgt
    · exact hlt
    · exact (hnot y (mem_treeLevel.mpr ⟨hyT, he⟩) (h.2.1.1.2.1 y hyT)).elim
    · obtain ⟨x, hx, _⟩ := h.2.1.existsUnique_predecessor_at_height hyT hgt
      have hp := mem_treePredecessors.mp hx.1
      exact (hnot x (mem_treeLevel.mpr ⟨hp.1, hx.2⟩) hp.2.1).elim
  exact (h.belowHeight_small hAC hr hω hα).2 ((hu _ hi).trans (cardLE_of_subset hsub))

/-- The roots of ultrafilter-large cones form a chain meeting every level. -/
theorem IsCardinalTree.chain_of_complete_uniform_ultrafilter {R T κ U : V}
    (h : IsCardinalTree R T κ) (hAC : HasChoice V) (hr : IsRegular κ)
    (hω : (ω : V) ∈ κ) (hU : IsUltrafilterOn U T)
    (hc : IsCardinalCompleteFilterOn U T κ) (hu : ∀ A ∈ U, κ ≤# A) :
    ∃ C, IsChainOn R T C ∧ C ≋ κ := by
  let C := {x ∈ T; treeConeWithin R T x ∈ U}
  have hCT : C ⊆ T := sep_subset
  have hchain : IsChainOn R T C := by
    refine ⟨hCT, ?_⟩
    intro x hx y hy
    obtain ⟨z, hz⟩ := hU.1.member_nonempty
      (hU.1.inter_mem _ (mem_sep_iff.mp hx).2 _ (mem_sep_iff.mp hy).2)
    obtain ⟨hzx, hzy⟩ := mem_inter_iff.mp hz
    obtain ⟨hzT, hxz⟩ := mem_treeConeWithin.mp hzx
    have hyz := (mem_treeConeWithin.mp hzy).2
    exact (h.2.1.closedPredecessors_chain hzT).2 x
      ((mem_treeClosedPredecessors h.2.1 hzT).mpr ⟨hCT x hx, hxz⟩) y
      ((mem_treeClosedPredecessors h.2.1 hzT).mpr ⟨hCT y hy, hyz⟩)
  obtain ⟨q, hq, hg⟩ := graph_exists_mem_function_of_definableFunction C κ
    (treeNodeHeight R T) (by definability) (fun x hx ↦ h.height_mem (hCT x hx))
  have honto : range q = κ := by
    apply subset_antisymm (range_subset_of_mem_function hq)
    intro α hα
    obtain ⟨x, hx, hxU⟩ := h.ultrafilter_cone_at_level hAC hr hω hU hc hu hα
    obtain ⟨hxT, hxα⟩ := mem_treeLevel.mp hx
    exact mem_range_of_kpair_mem ((hg x (mem_sep_iff.mpr ⟨hxT, hxU⟩) α).mpr hxα.symm)
  exact ⟨C, hchain,
    (cardLE_of_subset hCT).trans (h.carrier_cardEQ hAC (h.1.1.transitive _ hω)).le,
    hAC.cardLE_of_surjective hq honto⟩

end LO.FirstOrder.SetTheory
