module

public import Foundation.FirstOrder.SetTheory.TreeCutCountability
public import Foundation.FirstOrder.SetTheory.TreeCutSeparation
public import Foundation.FirstOrder.SetTheory.SuslinTreePruned

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsOrdinal.mem_hartogs_of_cardLE {α X : V} (hα : IsOrdinal α) (hc : α ≤# X) :
    α ∈ hartogs X := by
  letI : IsOrdinal α := hα
  letI : IsOrdinal (hartogs X) := hartogs_isOrdinal X
  rcases IsOrdinal.mem_trichotomy α (hartogs X) with hm | he | hm
  · exact hm
  · exact (hartogs_not_cardLE X (he ▸ hc)).elim
  · exact (hartogs_not_cardLE X ((cardLE_of_subset (hα.transitive _ hm)).trans hc)).elim

theorem IsSuslinTree.heightSpectrum_eq_hartogs {R T : V} (h : IsSuslinTree R T) :
    treeHeightSpectrum R T = hartogs (ω : V) := by
  apply mem_ext
  intro α
  constructor
  · intro hα
    obtain ⟨x,hx,rfl⟩ := mem_treeHeightSpectrum.mp hα
    exact (h.1.nodeHeight_spec hx).1.mem_hartogs_of_cardLE (h.nodeHeight_countable hx)
  · intro hα
    rw [← h.2.1] at hα
    obtain ⟨β,hβ,hαβ⟩ := mem_sUnion_iff.mp hα
    obtain ⟨x,hx,rfl⟩ := mem_treeHeightSpectrum.mp hβ
    obtain ⟨y,⟨hy,he⟩,_⟩ := h.1.existsUnique_predecessor_at_height hx hαβ
    exact mem_treeHeightSpectrum.mpr ⟨y,(mem_treePredecessors.mp hy).1,he.symm⟩

theorem IsSuslinTree.carrier_nonempty {R T : V} (h : IsSuslinTree R T) : T ≠ ∅ := by
  intro he
  apply hartogs_not_cardLE (ω : V)
  apply cardLE_of_subset
  rw [← h.2.1]
  intro α hα
  obtain ⟨β,hβ,_⟩ := mem_sUnion_iff.mp hα
  obtain ⟨x,hx,_⟩ := mem_treeHeightSpectrum.mp hβ
  rw [he] at hx
  simp at hx

/-- Open chains preserve the original height exactly. -/
theorem IsSetTree.cut_open_height {R T x : V} (h : IsSetTree R T) (hx : x ∈ T) :
    treeNodeHeight (treeCutOrder R T) (treeCutCarrier R T) (treePredecessors R T x) =
      treeNodeHeight R T x := by
  obtain ⟨ho,f,hf⟩ := h.nodeHeight_spec hx
  have hp := h.predecessors_mem_cuts hx
  obtain ⟨g,hg⟩ := h.cut_predecessor_iso hp
  have hi : IsOrderIso (IsOrdinal.memRelOn (treeNodeHeight R T x)) (treeNodeHeight R T x)
      (treePredecessorOrder (treeCutOrder R T) (treeCutCarrier R T) (treePredecessors R T x))
      (treePredecessors (treeCutOrder R T) (treeCutCarrier R T) (treePredecessors R T x))
      (compose f g) := hf.comp hg
  have hw := h.cut_isSetTree.2 _ hp
  have he := (Ordinal.wellOrderTypeVal_eq_iff_isOrderIso hw).mpr ⟨ho,⟨_,hi⟩⟩
  simpa only [treeNodeHeight,Ordinal.wellOrderTypeValTotal_of_wellOrderOn hw] using he.symm

/-- The shared-chain construction preserves the Suslin property under AC. -/
theorem IsSuslinTree.cut_isSuslinTree {R T : V} (h : IsSuslinTree R T) (hAC : HasChoice V) :
    IsSuslinTree (treeCutOrder R T) (treeCutCarrier R T) := by
  refine ⟨h.1.cut_isSetTree,?_,fun _ hc ↦ h.cut_chain_countable hAC hc,
    fun _ ha ↦ h.cut_antichain_countable hAC ha⟩
  apply subset_antisymm
  · intro α hα
    obtain ⟨β,hβ,hαβ⟩ := mem_sUnion_iff.mp hα
    obtain ⟨C,hC,rfl⟩ := mem_treeHeightSpectrum.mp hβ
    obtain ⟨ho,f,hf⟩ := h.1.cut_isSetTree.nodeHeight_spec hC
    have hc := h.cut_chain_countable hAC (h.1.cut_isSetTree.predecessors_chain hC)
    have hh := ho.mem_hartogs_of_cardLE ((CardEQ.of_bijective hf.bijective).le.trans hc)
    exact (hartogs_isOrdinal (ω : V)).transitive _ hh _ hαβ
  · rw [← h.2.1]
    intro α hα
    obtain ⟨β,hβ,hαβ⟩ := mem_sUnion_iff.mp hα
    obtain ⟨x,hx,rfl⟩ := mem_treeHeightSpectrum.mp hβ
    exact mem_sUnion_iff.mpr ⟨treeNodeHeight (treeCutOrder R T) (treeCutCarrier R T)
      (treePredecessors R T x),mem_treeHeightSpectrum.mpr
        ⟨treePredecessors R T x,h.1.predecessors_mem_cuts hx,rfl⟩,
      (h.1.cut_open_height hx).symm ▸ hαβ⟩

/-- Level extensions survive passage to shared predecessor chains. -/
theorem IsSuslinTree.cut_levelExtensions {R T : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hext : HasTreeLevelExtensions R T) :
    HasTreeLevelExtensions (treeCutOrder R T) (treeCutCarrier R T) := by
  have hNew := h.cut_isSuslinTree hAC
  intro C hC α hα hlt
  have hακ : α ∈ hartogs (ω : V) := hNew.heightSpectrum_eq_hartogs ▸ hα
  have hαord := (hartogs_isOrdinal (ω : V)).of_mem hακ
  have hαOld : α ∈ treeHeightSpectrum R T := h.heightSpectrum_eq_hartogs.symm ▸ hακ
  obtain ⟨x,hx,hCode⟩ := h.1.cut_cases hC
  have hxα : treeNodeHeight R T x ∈ α := by
    rcases hCode with he | he
    · rw [he,h.1.cut_open_height hx] at hlt
      exact hlt
    · have hh := hNew.1.nodeHeight_mem (h.1.closedPredecessors_mem_cuts hx)
        (h.1.cut_closed_immediate hx).2.2.1
      rw [h.1.cut_open_height hx,← he] at hh
      exact hαord.transitive _ hlt _ hh
  obtain ⟨y,hy,hxy⟩ := hext x hx α hαOld hxα
  have hy' := mem_treeLevel.mp hy
  have hP := h.1.predecessors_mem_cuts hy'.1
  have hPHeight : treeNodeHeight (treeCutOrder R T) (treeCutCarrier R T)
      (treePredecessors R T y) = α := (h.1.cut_open_height hy'.1).trans hy'.2
  have hSub : C ⊆ treePredecessors R T y := by
    rcases hCode with rfl | rfl
    · exact h.1.predecessors_subset hy'.1 hxy
    · intro z hz
      rcases mem_insert.mp hz with he | hzP
      · exact he.symm ▸ hxy
      · exact h.1.predecessors_subset hy'.1 hxy z hzP
  have hNe : C ≠ treePredecessors R T y := by
    intro he
    rw [he,hPHeight] at hlt
    exact mem_irrefl α hlt
  exact ⟨treePredecessors R T y,mem_treeLevel.mpr ⟨hP,hPHeight⟩,
    (mem_treeCutPredecessors hP).mpr ⟨hC,hSub,hNe⟩⟩

/-- Second normalization stage: rooted and limit-separated, with Suslinness
and all higher-level extensions. Infinite immediate splitting is not asserted. -/
theorem IsSuslinTree.exists_rooted_separated_substitute {R T : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) :
    ∃ S U : V, IsSuslinTree S U ∧ HasUniqueTreeRoot S U ∧ HasCountableTreeLevels S U ∧
      HasTreeLevelExtensions S U ∧ HasTreeLimitSeparation S U := by
  have hp := h.uncountableCore_isSuslinTree hAC
  have hn := hp.cut_isSuslinTree hAC
  exact ⟨_,_,hn,hp.1.cut_uniqueRoot hp.carrier_nonempty,hn.countable_levels,
    hp.cut_levelExtensions hAC (h.uncountableCore_levelExtensions hAC),hp.1.cut_limitSeparation⟩

end LO.FirstOrder.SetTheory
