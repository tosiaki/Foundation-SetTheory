module

public import Foundation.FirstOrder.SetTheory.KurepaTreeBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def treeBranchTraces (R T X : V) : V :=
  {a ∈ ℘ X; ∃ B ∈ uncountableTreeBranches R T, a = B ∩ X}

@[simp] theorem mem_treeBranchTraces {R T X a : V} :
    a ∈ treeBranchTraces R T X ↔ ∃ B ∈ uncountableTreeBranches R T, a = B ∩ X := by
  constructor
  · exact fun h ↦ (mem_sep_iff.mp h).2
  · rintro ⟨B, hB, rfl⟩
    exact mem_sep_iff.mpr ⟨mem_power_iff.mpr (fun _ hx ↦ (mem_inter_iff.mp hx).2), B, hB, rfl⟩

instance treeBranchTraces.definable : ℒₛₑₜ-function₃[V] treeBranchTraces := by
  have hd : ℒₛₑₜ-relation₄[V] (fun H R T X ↦ ∀ a, a ∈ H ↔
    ∃ B ∈ uncountableTreeBranches R T, a = B ∩ X) := by definability
  apply hd.of_iff
  intro v
  change v 0 = treeBranchTraces (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_treeBranchTraces]

theorem IsKurepaTree.branch_trace_candidate {R T X B β : V} (h : IsKurepaTree R T)
    (hAC : HasChoice V) (hB : B ∈ uncountableTreeBranches R T)
    (hβ : β ∈ hartogs (ω : V))
    (hBound : ∀ x ∈ X, treeNodeHeight R T x ∈ hartogs (ω : V) → treeNodeHeight R T x ∈ β) :
    (∃ y ∈ treeLevel R T β, B ∩ X = treePredecessors R T y ∩ X) ∨
    (∃ y ∈ treeLevel R T (hartogs (ω : V)), B ∩ X = treeClosedPredecessors R T y ∩ X) := by
  obtain ⟨hB, hUn⟩ := mem_uncountableTreeBranches.mp hB
  by_cases ht : ∃ y ∈ B, treeNodeHeight R T y = hartogs (ω : V)
  · obtain ⟨y, hy, hh⟩ := ht
    exact Or.inr ⟨y, mem_treeLevel.mpr ⟨hB.1.1 y hy, hh⟩,
      congrArg (fun C : V ↦ C ∩ X) (h.branch_eq_closedPredecessors hB hy hh)⟩
  · obtain ⟨y, hy, hh⟩ := hB.meets_countable_height h.1 h.2.2.1 hAC hUn hβ
    refine Or.inl ⟨y, mem_treeLevel.mpr ⟨hB.1.1 y hy, hh⟩, ?_⟩
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨hxB, hxX⟩ := mem_inter_iff.mp hx
      letI := (h.1.nodeHeight_spec (hB.1.1 x hxB)).1
      letI := hartogs_isOrdinal (ω : V)
      have hs : treeNodeHeight R T x ∈ hartogs (ω : V) := by
        rcases IsOrdinal.subset_iff.mp (h.nodeHeight_subset (hB.1.1 x hxB)) with he | hm
        · exact (ht ⟨x, hxB, he⟩).elim
        · exact hm
      have hl : treeNodeHeight R T x ∈ treeNodeHeight R T y := hh.symm ▸ hBound x hxX hs
      have hn : x ≠ y := by
        intro he
        exact mem_irrefl _ (he ▸ hl)
      have hr : ⟨x,y⟩ₖ ∈ R := by
        rcases hB.1.2 x hxB y hy with hr | hr
        · exact hr
        · have hrh := h.1.nodeHeight_mem (hB.1.1 x hxB)
            (mem_treePredecessors.mpr ⟨hB.1.1 y hy, hr, hn.symm⟩)
          exact (mem_irrefl _ ((h.1.nodeHeight_spec (hB.1.1 y hy)).1.transitive _ hl _ hrh)).elim
      exact mem_inter_iff.mpr ⟨mem_treePredecessors.mpr ⟨hB.1.1 x hxB, hr, hn⟩, hxX⟩
    · intro hx
      obtain ⟨hxP, hxX⟩ := mem_inter_iff.mp hx
      exact mem_inter_iff.mpr ⟨(hB.downwardClosed h.1).2 y hy x hxP, hxX⟩

/-- On every countable set of nodes, uncountable branches have only countably many traces. -/
theorem IsKurepaTree.branchTraces_countable {R T X : V} (h : IsKurepaTree R T)
    (hAC : HasChoice V) (hX : X ⊆ T) (hc : X ≤# (ω : V)) :
    treeBranchTraces R T X ≤# (ω : V) := by
  let L := {x ∈ X; treeNodeHeight R T x ∈ hartogs (ω : V)}
  have hLX : L ⊆ X := sep_subset
  obtain ⟨β, hβ, hb⟩ := h.1.countable_strict_height_bound hAC (subset_trans hLX hX)
    ((cardLE_of_subset hLX).trans hc) (fun _ hx ↦ (mem_sep_iff.mp hx).2)
  have hBound x (hx : x ∈ X) (hh : treeNodeHeight R T x ∈ hartogs (ω : V)) :
      treeNodeHeight R T x ∈ β := hb x (mem_sep_iff.mpr ⟨hx, hh⟩)
  obtain ⟨q, hq, hqg⟩ := graph_exists_mem_function_of_definableFunction (treeLevel R T β) (℘ X)
    (fun y ↦ treePredecessors R T y ∩ X) (by definability)
    (fun _ _ ↦ mem_power_iff.mpr (fun _ hx ↦ (mem_inter_iff.mp hx).2))
  obtain ⟨r, hr, hrg⟩ := graph_exists_mem_function_of_definableFunction
    (treeLevel R T (hartogs (ω : V))) (℘ X)
    (fun y ↦ treeClosedPredecessors R T y ∩ X) (by definability)
    (fun _ _ ↦ mem_power_iff.mpr (fun _ hx ↦ (mem_inter_iff.mp hx).2))
  have hCount := hAC.union_cardLE_of_bound isCardinal_ω (subset_refl (ω : V))
    ((hAC.range_cardLE hq).trans (h.2.2.1 β))
    ((hAC.range_cardLE hr).trans (h.2.2.1 (hartogs (ω : V))))
  apply (cardLE_of_subset (Y := range q ∪ range r) ?_).trans hCount
  intro a ha
  obtain ⟨B, hB, rfl⟩ := mem_treeBranchTraces.mp ha
  rcases h.branch_trace_candidate hAC hB hβ hBound with ⟨y, hy, he⟩ | ⟨y, hy, he⟩
  · exact mem_union_iff.mpr (Or.inl (mem_range_of_kpair_mem ((hqg y hy _).mpr he)))
  · exact mem_union_iff.mpr (Or.inr (mem_range_of_kpair_mem ((hrg y hy _).mpr he)))

end LO.FirstOrder.SetTheory
