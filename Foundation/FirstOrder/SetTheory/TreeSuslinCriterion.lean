module

public import Foundation.FirstOrder.SetTheory.SuslinTreeCuts

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The countable-level union bound needs no prior Suslin-height assumption. -/
theorem HasCountableTreeLevels.countable_of_bounded_height_range {R T A I : V}
    (h : HasCountableTreeLevels R T) (hAC : HasChoice V) (hA : A ⊆ T)
    (hI : I ≤# (ω : V)) (hRange : ∀ x ∈ A, treeNodeHeight R T x ∈ I) :
    A ≤# (ω : V) := by
  obtain ⟨q, hq, hs⟩ := graph_exists_mem_function_of_definableFunction I (℘ T)
    (treeLevel R T) (by definability) (fun _ _ ↦ mem_power_iff.mpr sep_subset)
  have hv α (hα : α ∈ I) : q ‘ α = treeLevel R T α :=
    value_eq_of_kpair_mem hq ((hs α hα _).mpr rfl)
  have hU : ⋃ˢ range q ≤# (ω : V) := hAC.sUnion_cardLE_of_bound isCardinal_ω
    (subset_refl _) ((hAC.range_cardLE hq).trans hI) (by
      intro U hU
      obtain ⟨α, hαU⟩ := mem_range_iff.mp hU
      have hα := (mem_of_mem_functions hq hαU).1
      have he := value_eq_of_kpair_mem hq hαU
      rw [hv α hα] at he
      exact he ▸ h α)
  apply (cardLE_of_subset (Y := ⋃ˢ range q) ?_).trans hU
  intro x hx
  have hi := hRange x hx
  exact mem_sUnion_iff.mpr ⟨q ‘ (treeNodeHeight R T x), value_mem_range hq hi,
    (hv _ hi).symm ▸ mem_treeLevel.mpr ⟨hA _ hx, rfl⟩⟩

/-- An uncountable tree with countable chains and antichains automatically has
predecessor-height supremum omega-one. -/
theorem IsSetTree.isSuslinTree_of_uncountable {R T : V} (h : IsSetTree R T)
    (hAC : HasChoice V) (hn : ¬ T ≤# (ω : V))
    (hChains : ∀ C, IsChainOn R T C → C ≤# (ω : V))
    (hAntichains : ∀ A, IsTreeAntichain R T A → A ≤# (ω : V)) : IsSuslinTree R T := by
  have hLevels : HasCountableTreeLevels R T := fun α ↦ hAntichains _ (h.level_antichain α)
  have hSmall : ∀ x ∈ T, treeNodeHeight R T x ∈ hartogs (ω : V) := by
    intro x hx
    obtain ⟨ho, f, hf⟩ := h.nodeHeight_spec hx
    exact ho.mem_hartogs_of_cardLE
      ((CardEQ.of_bijective hf.bijective).le.trans (hChains _ (h.predecessors_chain hx)))
  let γ := treePredecessorHeightSup R T
  letI : IsOrdinal γ := h.predecessorHeightSup_isOrdinal
  letI : IsOrdinal (hartogs (ω : V)) := hartogs_isOrdinal _
  have hBound : γ ⊆ hartogs (ω : V) := by
    intro α hα
    obtain ⟨β, hβ, hαβ⟩ := mem_sUnion_iff.mp hα
    obtain ⟨x, hx, rfl⟩ := mem_treeHeightSpectrum.mp hβ
    exact (hartogs_isOrdinal (ω : V)).transitive _ (hSmall x hx) _ hαβ
  have hHeight : γ = hartogs (ω : V) := by
    rcases IsOrdinal.subset_iff.mp hBound with heq | hlt
    · exact heq
    exfalso
    have hCount : succ γ ≤# (ω : V) := by
      rw [show succ γ = {γ} ∪ γ from rfl]
      exact hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _)
        ((IsFinite.singleton γ).cardLE_of_omega_subset (subset_refl _))
        (cardLE_of_mem_hartogs hlt)
    apply hn
    apply hLevels.countable_of_bounded_height_range hAC (subset_refl _) hCount
    intro x hx
    letI : IsOrdinal (treeNodeHeight R T x) := (h.nodeHeight_spec hx).1
    have hh : treeNodeHeight R T x ⊆ γ := by
      intro α hα
      exact mem_sUnion_iff.mpr ⟨treeNodeHeight R T x,
        mem_treeHeightSpectrum.mpr ⟨x, hx, rfl⟩, hα⟩
    rcases IsOrdinal.subset_iff.mp hh with heq | hlt
    · exact mem_succ_iff.mpr (Or.inl heq)
    · exact mem_succ_iff.mpr (Or.inr hlt)
  exact ⟨h, hHeight, hChains, hAntichains⟩

end LO.FirstOrder.SetTheory
