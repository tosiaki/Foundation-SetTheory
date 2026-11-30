module

public import Foundation.FirstOrder.SetTheory.GodelPresentedRoundTables
public import Foundation.FirstOrder.SetTheory.GodelPresentedLeastComparisonLocal

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Uniform support of all saturated round tables, independent of the round or order.
Only their rows, not the whole tables, are claimed to be in this fixed stage. -/
theorem godelPresentedRoundTable_subset_advance_seven {α : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (R k : V) :
    godelPresentedRoundTable (constructibleHierarchy α) R k ⊆
      constructibleHierarchy (constructibleStageAdvance α 7) := by
  intro z hz
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_prod_iff.mp (godelPresentedRoundTable_subset_pool_product _ R k z hz)
  have hP := internalGodelPresentationPool_subset_constructibleHierarchy_advance_five hα hω
  exact kpair_mem_constructibleHierarchy_advance_two (constructibleStageAdvance_isOrdinal hα 5)
    (hP p hp) (hP q hq)

/-- Parameter order for one native successor check: k, its successor, the pool,
the depth and equality tables, the preceding order, the label order and the witness bound. -/
noncomputable def godelPresentedSuccessorParams (A k T W : V) : Fin 8 → V :=
  ![k,succ k,internalGodelPresentationPool A,internalGodelExpressionDepthTable,
    internalGodelIndependentEqualityQueries A,T,godelOrderingLabelOrder,W]

theorem godelPresentedSuccessorParams_mem {α M k T : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M)
    (hk : k ∈ (ω : V)) (hT : T ∈ M) :
    ∀ i, godelPresentedSuccessorParams (constructibleHierarchy α) k T
      (constructibleHierarchy (constructibleStageAdvance α 5)) i ∈ M := by
  have hUp {j : ℕ} (hj : j ≤ 9) := subset_trans (constructibleHierarchy_advance_mono hα hj) hBound
  have hHF := subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
    (hUp (show 0 ≤ 9 by decide))
  have hL : (godelOrderingLabelDomain : V) ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.prod_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 5))
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 2))
  intro i
  fin_cases i
  · exact hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hk)
  · exact hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hk))
  · exact hUp (show 6 ≤ 9 by decide) _ (internalGodelPresentationPool_mem_constructibleHierarchy_advance_six hα hω)
  · exact hUp (show 1 ≤ 9 by decide) _ (internalGodelExpressionDepthTable_mem_constructibleHierarchy_succ hα hω)
  · exact hBound _ (internalGodelIndependentEqualityQueries_mem_constructibleHierarchy_advance_nine hα hω)
  · exact hT
  · exact hHF _ (isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
      (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy hL hL) godelOrderingLabelOrder_isWellOrderOn.1.subset_prod)
  · exact hUp (show 6 ≤ 9 by decide) _ (constructibleHierarchy_mem_succ (constructibleStageAdvance_isOrdinal hα 5))

/-- To admit an output *inside* a limit rather than one stage beyond it,
combine a fixed lower support stage with the stage of the varying parameter. -/
theorem exists_inner_constructibleStage_above_with_param {δ γ t : V}
    (hδ : IsLimitOrdinal δ) (hγδ : γ ∈ δ) (ht : t ∈ constructibleHierarchy δ) :
    ∃ β ∈ δ, constructibleHierarchy γ ⊆ constructibleHierarchy β ∧ t ∈ constructibleHierarchy β := by
  obtain ⟨η,hηδ,htη⟩ := (mem_constructibleHierarchy_limit hδ).mp ht
  letI := hδ.1.of_mem hηδ
  letI := hδ.1.of_mem hγδ
  rcases IsOrdinal.subset_or_supset (α := γ) (β := η) with h | h
  · exact ⟨η,hηδ,constructibleHierarchy_mono inferInstance inferInstance h,htη⟩
  · exact ⟨γ,hγδ,subset_refl _,constructibleHierarchy_mono inferInstance inferInstance h _ htη⟩

end LO.FirstOrder.SetTheory
