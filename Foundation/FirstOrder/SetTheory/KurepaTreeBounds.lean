module

public import Foundation.FirstOrder.SetTheory.UncountableTreeBranches

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsKurepaTree.nodeHeight_subset {R T x : V} (h : IsKurepaTree R T) (hx : x ∈ T) :
    treeNodeHeight R T x ⊆ hartogs (ω : V) := by
  rw [← h.2.1]
  exact subset_sUnion_of_mem (mem_treeHeightSpectrum.mpr ⟨x, hx, rfl⟩)

/-- The height-supremum convention permits a final level at omega-one;
including it still leaves at most omega-one nodes. -/
theorem IsKurepaTree.carrier_cardLE (hAC : HasChoice V) {R T : V} (h : IsKurepaTree R T) :
    T ≤# hartogs (ω : V) := by
  let κ := hartogs (ω : V)
  letI : IsOrdinal κ := hartogs_isOrdinal _
  have hκ : IsCardinal κ := hartogs_isCardinal _
  have hω : (ω : V) ⊆ κ := hκ.1.transitive _
    (hartogs_least_cardinal_above_of_isCardinal isCardinal_ω).2.1
  obtain ⟨q, hq, hs⟩ := graph_exists_mem_function_of_definableFunction (succ κ) (℘ T)
    (treeLevel R T) (by definability) (fun _ _ ↦ mem_power_iff.mpr sep_subset)
  have hv α (hα : α ∈ succ κ) : q ‘ α = treeLevel R T α :=
    value_eq_of_kpair_mem hq ((hs α hα _).mpr rfl)
  have hc : ⋃ˢ range q ≤# κ := hAC.sUnion_cardLE_of_bound hκ hω
    ((hAC.range_cardLE hq).trans (succ_cardEQ_self_of_ω_subset hω).le) (by
      intro A hA
      obtain ⟨α, hαA⟩ := mem_range_iff.mp hA
      have hα := (mem_of_mem_functions hq hαA).1
      have he := (value_eq_of_kpair_mem hq hαA).symm.trans (hv α hα)
      exact he ▸ ((h.2.2.1 α).trans (cardLE_of_subset hω)))
  apply (cardLE_of_subset (Y := ⋃ˢ range q) ?_).trans hc
  intro x hx
  letI := (h.1.nodeHeight_spec hx).1
  have hm : treeNodeHeight R T x ∈ succ κ :=
    mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (h.nodeHeight_subset hx))
  exact mem_sUnion_iff.mpr ⟨q ‘ (treeNodeHeight R T x), value_mem_range hq hm,
    (hv _ hm).symm ▸ mem_treeLevel.mpr ⟨hx, rfl⟩⟩

/-- Countably many nodes of countable height have a common countable strict height bound. -/
theorem IsSetTree.countable_strict_height_bound {R T X : V} (h : IsSetTree R T)
    (hAC : HasChoice V) (hX : X ⊆ T) (hc : X ≤# (ω : V))
    (hSmall : ∀ x ∈ X, treeNodeHeight R T x ∈ hartogs (ω : V)) :
    ∃ β ∈ hartogs (ω : V), ∀ x ∈ X, treeNodeHeight R T x ∈ β := by
  obtain ⟨q, hq, hs⟩ := graph_exists_mem_function_of_definableFunction X (treeHeightSpectrum R T)
    (treeNodeHeight R T) (by definability)
    (fun x hx ↦ mem_treeHeightSpectrum.mpr ⟨x, hX x hx, rfl⟩)
  have hv x (hx : x ∈ X) : q ‘ x = treeNodeHeight R T x :=
    value_eq_of_kpair_mem hq ((hs x hx _).mpr rfl)
  have hSpec α (hα : α ∈ range q) : ∃ x ∈ X, α = treeNodeHeight R T x := by
    obtain ⟨x, hxα⟩ := mem_range_iff.mp hα
    have hx := (mem_of_mem_functions hq hxα).1
    exact ⟨x, hx, (value_eq_of_kpair_mem hq hxα).symm.trans (hv x hx)⟩
  have ho : IsOrdinal (⋃ˢ range q) := IsOrdinal.sUnion (by
    intro α hα
    obtain ⟨x, hx, rfl⟩ := hSpec α hα
    exact (h.nodeHeight_spec (hX x hx)).1)
  have hu : ⋃ˢ range q ≤# (ω : V) := hAC.sUnion_cardLE_of_bound isCardinal_ω
    (subset_refl _) ((hAC.range_cardLE hq).trans hc) (by
      intro α hα
      obtain ⟨x, hx, rfl⟩ := hSpec α hα
      exact cardLE_of_mem_hartogs (hSmall x hx))
  have hκ := hartogs_isCardinal (ω : V)
  have hω : (ω : V) ∈ hartogs (ω : V) :=
    (hartogs_least_cardinal_above_of_isCardinal isCardinal_ω).2.1
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)
  refine ⟨succ (⋃ˢ range q), hl.succ_mem (ho.mem_hartogs_of_cardLE hu), ?_⟩
  intro x hx
  letI := ho
  letI := (h.nodeHeight_spec (hX x hx)).1
  apply mem_succ_iff.mpr
  apply IsOrdinal.subset_iff.mp
  rw [← hv x hx]
  exact subset_sUnion_of_mem (value_mem_range hq hx)

/-- A maximal chain containing a node at the height supremum ends at that node. -/
theorem IsKurepaTree.branch_eq_closedPredecessors {R T B y : V} (h : IsKurepaTree R T)
    (hB : IsMaximalChainOn R T B) (hy : y ∈ B)
    (hh : treeNodeHeight R T y = hartogs (ω : V)) :
    B = treeClosedPredecessors R T y := by
  apply mem_ext_iff.mpr
  intro x
  rw [mem_treeClosedPredecessors h.1 (hB.1.1 y hy)]
  constructor
  · intro hx
    refine ⟨hB.1.1 x hx, ?_⟩
    rcases hB.1.2 x hx y hy with hr | hr
    · exact hr
    · by_cases he : y = x
      · exact he ▸ h.1.1.2.1 y (hB.1.1 y hy)
      have hm := h.1.nodeHeight_mem (hB.1.1 x hx)
        (mem_treePredecessors.mpr ⟨hB.1.1 y hy, hr, he⟩)
      rw [hh] at hm
      exact (mem_irrefl _ (h.nodeHeight_subset (hB.1.1 x hx) _ hm)).elim
  · rintro ⟨hx, hr⟩
    exact hB.mem_of_below h.1 hy hx hr

end LO.FirstOrder.SetTheory
