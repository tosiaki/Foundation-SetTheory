module

public import Foundation.FirstOrder.SetTheory.CardinalTrees

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The members of H extending x, including x itself when it belongs to H. -/
noncomputable def treeConeWithin (R H x : V) : V := {y ∈ H; ⟨x,y⟩ₖ ∈ R}

@[simp] theorem mem_treeConeWithin {R H x y : V} :
    y ∈ treeConeWithin R H x ↔ y ∈ H ∧ ⟨x,y⟩ₖ ∈ R := mem_sep_iff

instance treeConeWithin.definable : ℒₛₑₜ-function₃[V] treeConeWithin := by
  have hd : ℒₛₑₜ-relation₄[V] (fun C R H x ↦ ∀ y, y ∈ C ↔ y ∈ H ∧ ⟨x,y⟩ₖ ∈ R) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = treeConeWithin (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_treeConeWithin]

noncomputable def largeTreeCones (R T H κ : V) : V :=
  {x ∈ T; κ ≤# treeConeWithin R H x}

@[simp] theorem mem_largeTreeCones {R T H κ x : V} :
    x ∈ largeTreeCones R T H κ ↔ x ∈ T ∧ κ ≤# treeConeWithin R H x := mem_sep_iff

instance largeTreeCones.definable : ℒₛₑₜ-function₄[V] largeTreeCones := by
  have hd : ℒₛₑₜ-relation₅[V] (fun D R T H κ ↦ ∀ x, x ∈ D ↔ x ∈ T ∧ κ ≤# treeConeWithin R H x) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = largeTreeCones (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_largeTreeCones]

theorem IsCardinalTree.largeCone_at_level {R T H κ α : V} (h : IsCardinalTree R T κ)
    (hAC : HasChoice V) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hH : H ⊆ T) (hSize : H ≋ κ) (hα : α ∈ κ) :
    ∃ x ∈ treeLevel R T α, κ ≤# treeConeWithin R H x := by
  by_contra hn
  obtain ⟨q, hq, hg⟩ := graph_exists_mem_function_of_definableFunction (treeLevel R T α) (℘ H)
    (treeConeWithin R H) (by definability) (fun _ _ ↦ mem_power_iff.mpr sep_subset)
  have hL := h.2.2.2 α hα
  have hqc := hAC.range_cardLE hq
  have hU := hAC.sUnion_cardLT_of_regular h.1 hr hω (H := range q)
    ⟨hqc.trans hL.1, fun hc ↦ hL.2 (hc.trans hqc)⟩ (by
      intro A hA
      obtain ⟨x, hxA⟩ := mem_range_iff.mp hA
      have hx := (mem_of_mem_functions hq hxA).1
      have he := (hg x hx A).mp hxA
      rw [he]
      exact ⟨(cardLE_of_subset (show treeConeWithin R H x ⊆ H from sep_subset)).trans hSize.le,
        fun hc ↦ hn ⟨x, hx, hc⟩⟩)
  have hSmall := hAC.union_cardLT (h.1.1.transitive _ hω)
    (h.belowHeight_small hAC hr hω hα) hU
  have hCover : H ⊆ treeBelowHeight R T α ∪ ⋃ˢ range q := by
    intro y hy
    letI := (h.2.1.nodeHeight_spec (hH y hy)).1
    letI := h.1.1.of_mem hα
    rcases IsOrdinal.mem_trichotomy (treeNodeHeight R T y) α with hlt | he | hgt
    · exact mem_union_iff.mpr (Or.inl (mem_treeBelowHeight.mpr ⟨hH y hy, hlt⟩))
    · have hyL := mem_treeLevel.mpr ⟨hH y hy, he⟩
      exact mem_union_iff.mpr (Or.inr (mem_sUnion_iff.mpr ⟨treeConeWithin R H y,
        mem_range_of_kpair_mem ((hg y hyL _).mpr rfl),
        mem_treeConeWithin.mpr ⟨hy, h.2.1.1.2.1 y (hH y hy)⟩⟩))
    · obtain ⟨x, hx, _⟩ := h.2.1.existsUnique_predecessor_at_height (hH y hy) hgt
      have hxP := mem_treePredecessors.mp hx.1
      have hxL := mem_treeLevel.mpr ⟨hxP.1, hx.2⟩
      exact mem_union_iff.mpr (Or.inr (mem_sUnion_iff.mpr ⟨treeConeWithin R H x,
        mem_range_of_kpair_mem ((hg x hxL _).mpr rfl), mem_treeConeWithin.mpr ⟨hy, hxP.2.1⟩⟩))
  exact hSmall.2 (hSize.ge.trans (cardLE_of_subset hCover))

theorem IsCardinalTree.largeCones_cardEQ {R T H κ : V} (h : IsCardinalTree R T κ)
    (hAC : HasChoice V) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hH : H ⊆ T) (hSize : H ≋ κ) : largeTreeCones R T H κ ≋ κ := by
  let D := largeTreeCones R T H κ
  have hD : D ⊆ T := sep_subset
  obtain ⟨q, hq, hg⟩ := graph_exists_mem_function_of_definableFunction D κ
    (treeNodeHeight R T) (by definability) (fun x hx ↦ h.height_mem (hD x hx))
  have hrange : range q = κ := by
    apply subset_antisymm (range_subset_of_mem_function hq)
    intro α hα
    obtain ⟨x, hx, hc⟩ := h.largeCone_at_level hAC hr hω hH hSize hα
    have hx' := mem_treeLevel.mp hx
    have hxD : x ∈ D := mem_largeTreeCones.mpr ⟨hx'.1, hc⟩
    exact mem_range_of_kpair_mem ((hg x hxD α).mpr hx'.2.symm)
  exact ⟨(cardLE_of_subset hD).trans (h.carrier_cardEQ hAC (h.1.1.transitive _ hω)).le,
    hAC.cardLE_of_surjective hq hrange⟩

/-- Thus only comparability of the large-cone nodes remains in the homogeneous-set argument. -/
theorem IsCardinalTree.chain_of_largeCones_comparable {R T H κ : V} (h : IsCardinalTree R T κ)
    (hAC : HasChoice V) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hH : H ⊆ T) (hSize : H ≋ κ)
    (hComp : ∀ x ∈ largeTreeCones R T H κ, ∀ y ∈ largeTreeCones R T H κ,
      ⟨x,y⟩ₖ ∈ R ∨ ⟨y,x⟩ₖ ∈ R) :
    ∃ C, IsChainOn R T C ∧ C ≋ κ :=
  ⟨largeTreeCones R T H κ, ⟨sep_subset, hComp⟩, h.largeCones_cardEQ hAC hr hω hH hSize⟩

end LO.FirstOrder.SetTheory
