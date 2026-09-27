module

public import Foundation.FirstOrder.SetTheory.OrdinalTraceHeights

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem ordinalTrace_treeLevel_eq {F θ α : V} (hθ : IsOrdinal θ) :
    treeLevel (ordinalTraceOrder F θ) (ordinalTraceNodes F θ) α = ordinalTraceSlice F θ α := by
  apply mem_ext_iff.mpr
  intro p
  simp only [mem_treeLevel, ordinalTraceSlice, mem_sep_iff]
  exact ⟨fun h ↦ ⟨h.1, (ordinalTrace_nodeHeight hθ h.1).symm.trans h.2⟩,
    fun h ↦ ⟨h.1, (ordinalTrace_nodeHeight hθ h.1).trans h.2⟩⟩

theorem ordinalTrace_heightSpectrum {F θ : V} (hθ : IsOrdinal θ) (hF : IsNonempty F) :
    treeHeightSpectrum (ordinalTraceOrder F θ) (ordinalTraceNodes F θ) = θ := by
  apply mem_ext_iff.mpr
  intro α
  constructor
  · intro hα
    obtain ⟨p, hp, rfl⟩ := mem_treeHeightSpectrum.mp hα
    rw [ordinalTrace_nodeHeight hθ hp]
    obtain ⟨β, hβ, a, ha, rfl⟩ := ordinalTraceNode_components hp
    simpa only [kpair.π₁_kpair] using hβ
  · intro hα
    obtain ⟨A, hA⟩ := hF
    have hp := (kpair_mem_ordinalTraceNodes hθ).mpr
      ⟨hα, mem_ordinalTraces.mpr ⟨A, hA, rfl⟩⟩
    refine mem_treeHeightSpectrum.mpr ⟨⟨α,A ∩ α⟩ₖ, hp, ?_⟩
    simp only [ordinalTrace_nodeHeight hθ hp, kpair.π₁_kpair]

/-- A Kurepa trace family yields a Kurepa tree already over ZF. -/
theorem IsKurepaFamily.isKurepaTree {F : V} (h : IsKurepaFamily F) :
    IsKurepaTree (ordinalTraceOrder F (hartogs (ω : V)))
      (ordinalTraceNodes F (hartogs (ω : V))) := by
  have hκ := hartogs_isCardinal (ω : V)
  have hω : (ω : V) ∈ hartogs (ω : V) :=
    (hartogs_least_cardinal_above_of_isCardinal isCardinal_ω).2.1
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)
  have hF : IsNonempty F := by
    obtain ⟨e, he, _⟩ := h.2.1
    have hm := (hartogs_least_cardinal_above_of_isCardinal hκ).2.1
    exact ⟨e ‘ (hartogs (ω : V)), range_subset_of_mem_function he _ (value_mem_range he hm)⟩
  refine ⟨ordinalTrace_isSetTree hκ.1, ?_, ?_, h.many_traceBranches⟩
  · rw [treePredecessorHeightSup, ordinalTrace_heightSpectrum hκ.1 hF, hl.sUnion_eq]
  · intro α
    by_cases hα : α ∈ hartogs (ω : V)
    · rw [ordinalTrace_treeLevel_eq hκ.1]
      exact h.traceSlices_countable hα
    · apply cardLE_of_subset
      intro p hp
      obtain ⟨hp, hh⟩ := mem_treeLevel.mp hp
      rw [ordinalTrace_nodeHeight hκ.1 hp] at hh
      obtain ⟨β, hβ, a, ha, rfl⟩ := ordinalTraceNode_components hp
      simp only [kpair.π₁_kpair] at hh
      exact (hα (hh ▸ hβ)).elim

theorem exists_kurepaTree_of_exists_kurepaFamily (h : ∃ F : V, IsKurepaFamily F) :
    ∃ R T : V, IsKurepaTree R T := by
  obtain ⟨F, hF⟩ := h
  exact ⟨_, _, hF.isKurepaTree⟩

end LO.FirstOrder.SetTheory
