module

public import Foundation.FirstOrder.SetTheory.GodelLocalRelationClosure
public import Foundation.FirstOrder.SetTheory.GodelPresentedSuccessorTableLocal
public import Foundation.FirstOrder.SetTheory.GodelPresentedSeedTableLocal
public import Foundation.FirstOrder.SetTheory.GodelPresentedFiniteHistories

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- All actual round tables are definable over the *same* carrier, even
for internally finite indices not represented by a Lean natural. The
previous table need not be an element of that carrier. -/
theorem godelPresentedRoundTable_mem_fixed_definablePowerSet {α B R : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hB : IsTransitive B) (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ B)
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hZero : godelPresentedRoundTable (constructibleHierarchy α) R 0 ∈ definablePowerSet B) :
    ∀ k ∈ (ω : V), godelPresentedRoundTable (constructibleHierarchy α) R k ∈ definablePowerSet B := by
  let A := constructibleHierarchy α
  have hRows (k : V) : godelPresentedRoundTable A R k ⊆ B :=
    subset_trans (godelPresentedRoundTable_subset_advance_seven hα hω R k)
      (subset_trans (constructibleHierarchy_advance_mono hα (show 7 ≤ 9 by decide)) hBound)
  apply naturalNumber_induction (P := fun k ↦ godelPresentedRoundTable A R k ∈ definablePowerSet B)
    (by definability) hZero
  intro k hk ih
  let T := godelPresentedRoundTable A R k
  let M := insert T B
  let W := constructibleHierarchy (constructibleStageAdvance α 5)
  have hM : IsTransitive M := hB.insert_of_subset (hRows k)
  have hBM : B ⊆ M := fun _ hx ↦ mem_insert.mpr (Or.inr hx)
  have hSup := subset_trans hBound hBM
  have hT : T ∈ M := mem_insert.mpr (Or.inl rfl)
  apply mem_definablePowerSet_of_mem_adjoined_definableSubset hB ih _ (hRows (succ k))
  apply mem_definablePowerSet_of_localRelation hM (#2 : Semiterm ℒₛₑₜ Empty 8)
    godelPresentedSuccessorPairFormula (godelPresentedSuccessorParams A k T W)
    (godelPresentedSuccessorParams_mem hα hω hSup hk hT)
    (godelPresentedRoundTable_subset_pool_product A R (succ k)) (subset_trans (hRows (succ k)) hBM)
  intro p hp q hq
  exact evalInSet_godelPresentedSuccessorPairFormula hα hω hM hSup hk hR hT hp hq

/-- One successor of a fixed working stage contains every table; there
is no successor-stage cost per round and no table is an input. -/
theorem godelPresentedRoundTable_mem_fixed_constructibleHierarchy_succ {α β R : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hβ : IsOrdinal β)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ constructibleHierarchy β)
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hRMem : R ∈ constructibleHierarchy β) :
    ∀ k ∈ (ω : V), godelPresentedRoundTable (constructibleHierarchy α) R k ∈ constructibleHierarchy (succ β) := by
  have hZero := godelPresentedRoundTable_zero_mem_constructibleHierarchy_succ hα hω hβ hBound hR.1.subset_prod hRMem
  rw [constructibleHierarchy_succ hβ] at hZero ⊢
  exact godelPresentedRoundTable_mem_fixed_definablePowerSet hα hω
    (constructibleHierarchy_isTransitive hβ) hBound hR hZero

/-- The finite graph, including its last table, fits four stages above
the seed and fixed support, independently of its native length. -/
theorem godelPresentedFiniteHistory_mem_fixed_advance_four {α β R : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hβ : IsOrdinal β)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ constructibleHierarchy β)
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hRMem : R ∈ constructibleHierarchy β) :
    ∀ k ∈ (ω : V), godelPresentedFiniteHistory (constructibleHierarchy α) R k ∈
      constructibleHierarchy (constructibleStageAdvance β 4) := by
  intro k hk
  have hωβ := subset_trans hω (subset_trans
    (constructibleHierarchy_advance_mono hα (show 0 ≤ 9 by decide)) hBound)
  apply godelPresentedFiniteHistory_mem_constructibleHierarchy_advance_three hβ.succ
    (subset_trans hωβ (constructibleHierarchy_subset_succ hβ)) hk
  exact fun j hj ↦ godelPresentedRoundTable_mem_fixed_constructibleHierarchy_succ hα hω hβ hBound hR hRMem j
    (IsOrdinal.ω.transitive _ (ω_succ_closed hk) j hj)

/-- At a later limit the *same strictly earlier stage* contains all the
native finite histories. Individual membership in the limit stage alone
would not supply this uniform bound. -/
theorem exists_uniform_inner_stage_godelPresentedFiniteHistories {α δ R : V}
    (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hRMem : R ∈ constructibleHierarchy δ) :
    ∃ γ ∈ δ, ∀ k ∈ (ω : V), godelPresentedFiniteHistory (constructibleHierarchy α) R k ∈
      constructibleHierarchy γ := by
  obtain ⟨β,hβδ,hBound,hRβ⟩ := exists_inner_constructibleStage_above_with_param hδ
    (constructibleStageAdvance_mem_limit hδ hαδ 9) hRMem
  exact ⟨constructibleStageAdvance β 4,constructibleStageAdvance_mem_limit hδ hβδ 4,
    godelPresentedFiniteHistory_mem_fixed_advance_four (hδ.1.of_mem hαδ) hω (hδ.1.of_mem hβδ) hBound hR hRβ⟩

end LO.FirstOrder.SetTheory
