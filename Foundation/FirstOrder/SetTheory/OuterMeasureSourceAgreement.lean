module

public import Foundation.FirstOrder.SetTheory.OuterMeasureCoverCosts
public import Foundation.FirstOrder.SetTheory.ExtendedOneTermSeries

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem countableCoverCost_of_source_member {μ B A : V}
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hEmpty : (∅ : V) ∈ B)
    (hZero : μ ‘ (∅ : V) = realZero) (hA : A ∈ B) :
    IsCountableCoverCost μ B A (μ ‘ A) := by
  classical
  let F : V → V := fun n ↦ if n = 0 then A else ∅
  have hDef : ℒₛₑₜ-function₁[V] F := by
    have hh : ℒₛₑₜ-relation[V] (fun z n ↦ (n = 0 ∧ z = A) ∨ (n ≠ 0 ∧ z = ∅)) := by definability
    apply hh.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split_ifs <;> simp_all
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) B F hDef (by intro n _; dsimp [F]; split_ifs <;> assumption)
  have hVal : ∀ n ∈ (ω : V), f ‘ n = F n :=
    fun n hn ↦ value_eq_of_kpair_mem hf ((hGraph n hn _).mpr rfl)
  have hf0 : f ‘ (0 : V) = A := by
    have hh := hVal 0 zero_mem_ω
    simpa only [F, if_pos rfl] using hh
  obtain ⟨a, ha, hAGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) extendedNonnegativeReals (fun n ↦ μ ‘ (f ‘ n))
    (Language.DefinableFunction₂.comp (F := value) (Language.DefinableFunction.const μ)
      (Language.DefinableFunction₂.comp (F := value) (Language.DefinableFunction.const f)
        (Language.DefinableFunction.projection 0)))
    (fun n hn ↦ range_subset_of_mem_function hμ _
      (value_mem_range hμ (range_subset_of_mem_function hf _ (value_mem_range hf hn))))
  have hAVal : ∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n) :=
    fun n hn ↦ value_eq_of_kpair_mem ha ((hAGraph n hn _).mpr rfl)
  refine ⟨f, hf, ?_, a, ha, hAVal, ?_⟩
  · intro x hx
    exact mem_sUnion_iff.mpr ⟨f ‘ (0 : V), value_mem_range hf zero_mem_ω, hf0.symm ▸ hx⟩
  · apply hasExtendedNonnegativeSum_of_one_term ha
      (range_subset_of_mem_function hμ _ (value_mem_range hμ hA))
    · rw [hAVal 0 zero_mem_ω, hf0]
    · intro n hn hn0
      rw [hAVal n hn, hVal n hn]
      simpa only [F, if_neg hn0] using hZero

/-- Cover subadditivity yields the lower bound, and the one-set cover
yields the upper bound. Neither choice nor sigma-finiteness is needed. -/
theorem coverOuterMeasureValue_eq_source {μ B A : V}
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hEmpty : (∅ : V) ∈ B)
    (hZero : μ ‘ (∅ : V) = realZero) (hSub : IsExtendedCoverSubadditiveOn μ B)
    (hA : A ∈ B) : coverOuterMeasureValue μ B A = μ ‘ A := by
  apply extendedNonnegativeRealLE_antisymm
    (coverOuterMeasureValue_le_cost (countableCoverCost_of_source_member hμ hEmpty hZero hA))
  exact (extendedNonnegativeInfimum_spec
    (fun s hs ↦ (mem_countableCoverCosts.mp hs).1)).2 (μ ‘ A)
    ⟨range_subset_of_mem_function hμ _ (value_mem_range hμ hA),
      fun s hs ↦ hSub A hA s (mem_countableCoverCosts.mp hs).2⟩

end LO.FirstOrder.SetTheory
