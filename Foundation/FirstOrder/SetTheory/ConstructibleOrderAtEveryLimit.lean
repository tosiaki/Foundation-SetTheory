module

public import Foundation.FirstOrder.SetTheory.ConstructibleOrderLimitInduction
public import Foundation.FirstOrder.SetTheory.ConstructiblePresentedDefOrder

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The actual Def successor is admitted strictly below the working limit.
Only the old order is named: its seed expansion is formed inside that limit. -/
theorem godelDefinablePowerSetOrder_mem_laterLimit {α δ Q : V}
    (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hQ : IsWellOrderOn Q (constructibleHierarchy α)) (hQδ : Q ∈ constructibleHierarchy δ) :
    godelDefinablePowerSetOrder Q (constructibleHierarchy α) ∈ constructibleHierarchy δ := by
  have hA := constructibleHierarchy_mem_of_mem hδ.1 hαδ
  have hClosed := constructibleHierarchy_limit_godelClosed hδ
  have hSeed : godelOrderingSeedOrder Q (constructibleHierarchy α) ∈ constructibleHierarchy δ :=
    hClosed.localOrderedUnion hQδ hA
      (mem_constructibleHierarchy_limit_of_hf hδ isLimitOrdinal_omega.empty_mem_cumulativeHierarchy)
      (hClosed.singleton hA)
  obtain ⟨β,hβδ,hBound,hRβ⟩ := exists_inner_constructibleStage_above_with_param hδ
    (constructibleStageAdvance_mem_limit hδ hαδ 9) hSeed
  exact constructibleHierarchy_subset_of_mem hδ.1 (constructibleStageAdvance_mem_limit hδ hβδ 5) _
    (godelDefinablePowerSetOrder_mem_fixed_advance_five (hδ.1.of_mem hαδ) hω (hδ.1.of_mem hβδ) hBound hQ hRβ)

/-- Sharp admission: every strictly later limit stage already contains the
original canonical order on L_α, without any extra closure condition on δ. -/
theorem constructibleWellOrder_mem_every_laterLimit {α δ : V}
    (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ) :
    constructibleWellOrder α ∈ constructibleHierarchy δ := by
  apply constructibleWellOrder_mem_laterLimit_of_succStep _ hδ hαδ
  intro a θ ha hθ haθ hω hQ
  rw [constructibleWellOrder_succ ha]
  exact godelDefinablePowerSetOrder_mem_laterLimit hθ haθ hω (constructibleWellOrder_isWellOrderOn ha) hQ

/-- The local graph accepts the original value, not merely an isomorphic
order or a relation on codes. -/
theorem evalInSet_localConstructibleWellOrderFormula_actualValue_limit {α δ : V}
    (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ) :
    constructibleWellOrder α ∈ constructibleHierarchy δ ∧
      evalInSet (constructibleHierarchy δ) ![constructibleWellOrder α,α] Empty.elim localConstructibleWellOrderFormula := by
  have hOrder := constructibleWellOrder_mem_every_laterLimit hδ hαδ
  have hα := ordinal_subset_constructibleHierarchy hδ.1 α hαδ
  exact ⟨hOrder,(evalInSet_localConstructibleWellOrderFormula_constructibleHierarchy_limit hδ _
    (Fin.cases hOrder (Fin.cases hα (fun i ↦ Fin.elim0 i)))).mpr ⟨hδ.1.of_mem hαδ,rfl⟩⟩

/-- Totality and uniqueness for every ordinal of every limit L stage. -/
theorem existsUnique_evalInSet_localConstructibleWellOrderFormula_limit {α δ : V}
    (hδ : IsLimitOrdinal δ) (hα : IsOrdinal α) (hαM : α ∈ constructibleHierarchy δ) :
    ∃! R : V, R ∈ constructibleHierarchy δ ∧
      evalInSet (constructibleHierarchy δ) ![R,α] Empty.elim localConstructibleWellOrderFormula := by
  obtain ⟨hR,hAccept⟩ := evalInSet_localConstructibleWellOrderFormula_actualValue_limit hδ
    ((ordinal_mem_constructibleHierarchy_iff hδ.1 hα).mp hαM)
  refine ⟨constructibleWellOrder α,⟨hR,hAccept⟩,?_⟩
  rintro R ⟨hRM,h⟩
  exact ((evalInSet_localConstructibleWellOrderFormula_constructibleHierarchy_limit hδ _
    (Fin.cases hRM (Fin.cases hαM (fun i ↦ Fin.elim0 i)))).mp h).2

end LO.FirstOrder.SetTheory
