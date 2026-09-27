module

public import Foundation.FirstOrder.SetTheory.TreeHeights
public import Foundation.FirstOrder.SetTheory.WeaklyCompact
public import Foundation.FirstOrder.SetTheory.SmallSubsetUnions

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A kappa-tree has exactly the levels indexed below kappa, each of size below kappa. -/
def IsCardinalTree (R T κ : V) : Prop :=
  IsCardinal κ ∧ IsSetTree R T ∧ treeHeightSpectrum R T = κ ∧
    ∀ α ∈ κ, treeLevel R T α <# κ

instance IsCardinalTree.definable : ℒₛₑₜ-relation₃[V] IsCardinalTree := by
  unfold IsCardinalTree
  definability

theorem IsCardinalTree.height_mem {R T κ x : V} (h : IsCardinalTree R T κ) (hx : x ∈ T) :
    treeNodeHeight R T x ∈ κ :=
  h.2.2.1 ▸ mem_treeHeightSpectrum.mpr ⟨x, hx, rfl⟩

theorem IsCardinalTree.level_nonempty {R T κ α : V} (h : IsCardinalTree R T κ) (hα : α ∈ κ) :
    IsNonempty (treeLevel R T α) := by
  obtain ⟨x, hx, he⟩ := mem_treeHeightSpectrum.mp (h.2.2.1.symm ▸ hα)
  exact ⟨x, mem_treeLevel.mpr ⟨hx, he.symm⟩⟩

/-- The carrier bound uses AC but not regularity of kappa. -/
theorem IsCardinalTree.carrier_cardEQ {R T κ : V} (h : IsCardinalTree R T κ)
    (hAC : HasChoice V) (hω : (ω : V) ⊆ κ) : T ≋ κ := by
  obtain ⟨q, hq, hg⟩ := graph_exists_mem_function_of_definableFunction κ (℘ T)
    (treeLevel R T) (by definability) (fun _ _ ↦ mem_power_iff.mpr sep_subset)
  have hv α (hα : α ∈ κ) : q ‘ α = treeLevel R T α :=
    value_eq_of_kpair_mem hq ((hg α hα _).mpr rfl)
  have hU : ⋃ˢ range q ≤# κ := hAC.sUnion_cardLE_of_bound h.1 hω (hAC.range_cardLE hq) (by
    intro A hA
    obtain ⟨α, hαA⟩ := mem_range_iff.mp hA
    have hα := (mem_of_mem_functions hq hαA).1
    exact ((hg α hα A).mp hαA).symm ▸ (h.2.2.2 α hα).1)
  have hUpper : T ≤# κ := (cardLE_of_subset (Y := ⋃ˢ range q) (by
    intro x hx
    have hm := h.height_mem hx
    exact mem_sUnion_iff.mpr ⟨q ‘ (treeNodeHeight R T x), value_mem_range hq hm,
      (hv _ hm).symm ▸ mem_treeLevel.mpr ⟨hx, rfl⟩⟩)).trans hU
  obtain ⟨e, he, heg⟩ := graph_exists_mem_function_of_definableFunction T κ
    (treeNodeHeight R T) (by definability) (fun _ hx ↦ h.height_mem hx)
  have hr : range e = κ := by
    apply subset_antisymm (range_subset_of_mem_function he)
    intro α hα
    obtain ⟨x, hx⟩ := h.level_nonempty hα
    have hh := mem_treeLevel.mp hx
    exact mem_range_of_kpair_mem ((heg x hh.1 α).mpr hh.2.symm)
  exact ⟨hUpper, hAC.cardLE_of_surjective he hr⟩

noncomputable def treeBelowHeight (R T α : V) : V :=
  {x ∈ T; treeNodeHeight R T x ∈ α}

@[simp] theorem mem_treeBelowHeight {R T α x : V} :
    x ∈ treeBelowHeight R T α ↔ x ∈ T ∧ treeNodeHeight R T x ∈ α := mem_sep_iff

instance treeBelowHeight.definable : ℒₛₑₜ-function₃[V] treeBelowHeight := by
  have hd : ℒₛₑₜ-relation₄[V] (fun B R T α ↦ ∀ x, x ∈ B ↔ x ∈ T ∧ treeNodeHeight R T x ∈ α) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = treeBelowHeight (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_treeBelowHeight]

theorem IsCardinalTree.belowHeight_small {R T κ α : V} (h : IsCardinalTree R T κ)
    (hAC : HasChoice V) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) (hα : α ∈ κ) :
    treeBelowHeight R T α <# κ := by
  have hαs : α <# κ := ⟨cardLE_of_subset (h.1.1.transitive _ hα),
    fun hc ↦ h.1.2 α hα ⟨cardLE_of_subset (h.1.1.transitive _ hα), hc⟩⟩
  obtain ⟨q, hq, hg⟩ := graph_exists_mem_function_of_definableFunction α (℘ T)
    (treeLevel R T) (by definability) (fun _ _ ↦ mem_power_iff.mpr sep_subset)
  have hqc := hAC.range_cardLE hq
  have hU := hAC.sUnion_cardLT_of_regular h.1 hr hω
    (H := range q) ⟨hqc.trans hαs.1, fun hc ↦ hαs.2 (hc.trans hqc)⟩ (by
      intro A hA
      obtain ⟨β, hβA⟩ := mem_range_iff.mp hA
      have hβ := (mem_of_mem_functions hq hβA).1
      exact ((hg β hβ A).mp hβA).symm ▸ h.2.2.2 β (h.1.1.transitive _ hα _ hβ))
  have hs : treeBelowHeight R T α ⊆ ⋃ˢ range q := by
    intro x hx
    obtain ⟨hx, hh⟩ := mem_treeBelowHeight.mp hx
    exact mem_sUnion_iff.mpr ⟨treeLevel R T (treeNodeHeight R T x),
      mem_range_of_kpair_mem ((hg _ hh _).mpr rfl), mem_treeLevel.mpr ⟨hx, rfl⟩⟩
  exact ⟨(cardLE_of_subset hs).trans hU.1, fun hc ↦ hU.2 (hc.trans (cardLE_of_subset hs))⟩

/-- Weak compactness transfers its pair partition property to the tree carrier. -/
theorem IsWeaklyCompact.tree_partition_relation {κ R T : V} (hw : IsWeaklyCompact κ)
    (h : IsCardinalTree R T κ) (hAC : HasChoice V) :
    HasAsymmetricPairPartitionRelation T κ κ :=
  hw.2.2.of_cardLE (h.carrier_cardEQ hAC (hw.1.1.transitive _ hw.2.1)).ge

end LO.FirstOrder.SetTheory
