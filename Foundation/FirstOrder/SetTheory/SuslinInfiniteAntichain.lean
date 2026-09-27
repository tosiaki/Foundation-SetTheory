module

public import Foundation.FirstOrder.SetTheory.SuslinTreeCuts
public import Foundation.FirstOrder.SetTheory.DushnikMiller
public import Foundation.FirstOrder.SetTheory.PairPartitionObstructions

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsPartialOrderOn.pair_chain_iff {R T x y : V} (h : IsPartialOrderOn R T)
    (hx : x ∈ T) (hy : y ∈ T) :
    IsChainOn R T (insert x ({y} : V)) ↔ ⟨x,y⟩ₖ ∈ R ∨ ⟨y,x⟩ₖ ∈ R := by
  constructor
  · intro hc
    exact hc.2 x (by simp) y (by simp)
  · intro hr
    refine ⟨?_,?_⟩
    · intro z hz
      rcases (show z = x ∨ z = y by simpa only [mem_insert,mem_singleton_iff] using hz) with rfl | rfl
      · exact hx
      · exact hy
    · intro u hu v hv
      have hu' : u = x ∨ u = y := by simpa only [mem_insert,mem_singleton_iff] using hu
      have hv' : v = x ∨ v = y := by simpa only [mem_insert,mem_singleton_iff] using hv
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact Or.inl (h.2.1 _ hx)
      · exact hr
      · exact hr.symm
      · exact Or.inl (h.2.1 _ hy)

/-- Dushnik--Miller applied to comparability produces a countably infinite
antichain in any uncountable subset of a Suslin tree. -/
theorem IsSuslinTree.exists_omega_antichain {R T A : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hA : A ⊆ T) (hn : ¬ A ≤# (ω : V)) :
    ∃ H, H ⊆ A ∧ H ≋ (ω : V) ∧ IsTreeAntichain R T H := by
  have hInf : ¬ IsFinite A := fun hf ↦ hn (hf.cardLE_of_omega_subset (subset_refl _))
  let C := {p ∈ subsetsOfCardinality A 2 ; IsChainOn R T p}
  have hp : IsTwoColorPairPartition A C (subsetsOfCardinality A 2 \ C) :=
    IsTwoColorPairPartition.of_subset sep_subset
  rcases hAC.asymmetric_pair_partition_of_infinite hInf C _ hp with
    ⟨H,hH,hSize,hHom⟩ | ⟨H,hH,hSize,hHom⟩
  · have hc : IsChainOn R T H := by
      refine ⟨subset_trans hH hA,?_⟩
      intro x hx y hy
      by_cases he : x = y
      · subst y
        exact Or.inl (h.1.1.2.1 x (hA _ (hH _ hx)))
      have hpair := hHom _ (pair_mem_subsetsOfCardinality_two hx hy he)
      exact (h.1.1.pair_chain_iff (hA _ (hH _ hx)) (hA _ (hH _ hy))).mp
        (mem_sep_iff.mp hpair).2
    exact (hn (hSize.ge.trans (h.chain_countable hc))).elim
  · refine ⟨H,hH,hSize,subset_trans hH hA,?_⟩
    intro x hx y hy hne
    have hpH := pair_mem_subsetsOfCardinality_two hx hy hne
    have hnot := (mem_sdiff_iff.mp (hHom _ hpH)).2
    have hnotChain : ¬ IsChainOn R T (insert x ({y} : V)) := fun hc ↦
      hnot (mem_sep_iff.mpr ⟨pair_mem_subsetsOfCardinality_two (hH _ hx) (hH _ hy) hne,hc⟩)
    have hi := h.1.1.pair_chain_iff (hA _ (hH _ hx)) (hA _ (hH _ hy))
    exact ⟨fun hr ↦ hnotChain (hi.mpr (Or.inl hr)),fun hr ↦ hnotChain (hi.mpr (Or.inr hr))⟩

theorem HasChoice.succ_countable (hAC : HasChoice V) {α : V} (hc : α ≤# (ω : V)) :
    succ α ≤# (ω : V) := by
  rw [show succ α = {α} ∪ α from rfl]
  exact hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _)
    ((IsFinite.singleton α).cardLE_of_omega_subset (subset_refl _)) hc

/-- Higher-level extensions force every upper cone to be uncountable. -/
theorem IsSuslinTree.upperCone_uncountable_of_levelExtensions {R T x : V}
    (h : IsSuslinTree R T) (hAC : HasChoice V) (hext : HasTreeLevelExtensions R T)
    (hx : x ∈ T) : ¬ treeUpperCone R T x ≤# (ω : V) := by
  intro hc
  obtain ⟨β,hβ,hβc,hBound⟩ := h.countable_height_bound hAC
    (fun _ hy ↦ (mem_treeUpperCone.mp hy).1) hc
  letI : IsOrdinal β := hβ
  letI : IsOrdinal (treeNodeHeight R T x) := (h.1.nodeHeight_spec hx).1
  have hsκ := (IsOrdinal.succ (α := β)).mem_hartogs_of_cardLE (hAC.succ_countable hβc)
  have hSpec : succ β ∈ treeHeightSpectrum R T := h.heightSpectrum_eq_hartogs.symm ▸ hsκ
  have hxβ := hBound x (mem_treeUpperCone.mpr ⟨hx,h.1.1.2.1 x hx⟩)
  have hxs : treeNodeHeight R T x ∈ succ β := mem_succ_iff.mpr (IsOrdinal.subset_iff.mp hxβ)
  obtain ⟨y,hy,hxy⟩ := hext x hx _ hSpec hxs
  have hy' := mem_treeLevel.mp hy
  have hyB := hBound y (mem_treeUpperCone.mpr ⟨hy'.1,(mem_treePredecessors.mp hxy).2.1⟩)
  rw [hy'.2] at hyB
  exact mem_irrefl β (hyB _ (mem_succ_self β))

end LO.FirstOrder.SetTheory
