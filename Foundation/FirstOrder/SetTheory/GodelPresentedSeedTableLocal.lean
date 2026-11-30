module

public import Foundation.FirstOrder.SetTheory.GodelPresentedSeedLocal
public import Foundation.FirstOrder.SetTheory.GodelPresentedTableSupport
public import Foundation.FirstOrder.SetTheory.LocalRelationAdmission
public import Foundation.FirstOrder.SetTheory.InternalGodelIndependentEqualityCollection
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The actual saturated seed table belongs to the very next Def stage:
only the seed order itself, not a presentation-wise denotation map or the
pulled-back order, is assumed to belong to the current stage. -/
theorem godelPresentedRoundTable_zero_mem_constructibleHierarchy_succ {α β R : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hβ : IsOrdinal β)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ constructibleHierarchy β)
    (hR : R ⊆ (constructibleHierarchy α ∪ {constructibleHierarchy α}) ×ˢ
      (constructibleHierarchy α ∪ {constructibleHierarchy α})) (hRMem : R ∈ constructibleHierarchy β) :
    godelPresentedRoundTable (constructibleHierarchy α) R 0 ∈ constructibleHierarchy (succ β) := by
  let A := constructibleHierarchy α
  let M := constructibleHierarchy β
  let P := internalGodelPresentationPool A
  let E := internalGodelIndependentEqualityQueries A
  let e : Fin 4 → V := ![A,P,E,R]
  have hUp {j : ℕ} (hj : j ≤ 9) :
      constructibleHierarchy (constructibleStageAdvance α j) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hj) hBound
  have hA : A ∈ M := hUp (show 1 ≤ 9 by decide) _ (constructibleHierarchy_mem_succ hα)
  have hP : P ∈ M := hUp (show 6 ≤ 9 by decide) _
    (internalGodelPresentationPool_mem_constructibleHierarchy_advance_six hα hω)
  have hE : E ∈ M := hBound _ (internalGodelIndependentEqualityQueries_mem_constructibleHierarchy_advance_nine hα hω)
  have he : ∀ i, e i ∈ M := by
    intro i
    fin_cases i
    · exact hA
    · exact hP
    · exact hE
    · exact hRMem
  have hM := constructibleHierarchy_isTransitive hβ
  rw [constructibleHierarchy_succ hβ]
  apply mem_definablePowerSet_of_localRelation hM (#1 : Semiterm ℒₛₑₜ Empty 4)
    godelPresentedSeedLtFormula e he (godelPresentedRoundTable_subset_pool_product A R 0)
    (subset_trans (godelPresentedRoundTable_subset_advance_seven hα hω R 0) (hUp (show 7 ≤ 9 by decide)))
  intro p hp q hq
  change p ∈ P at hp
  change q ∈ P at hq
  have hpM := hM.transitive _ hP _ hp
  have hqM := hM.transitive _ hP _ hq
  have hEnv : ∀ i, (p :> q :> e) i ∈ M := Fin.cases hpM (Fin.cases hqM he)
  rw [godelPresentedRoundTable_zero]
  exact (evalInSet_godelPresentedSeedLtFormula_iff hM hR hp hq hEnv).trans
    (kpair_mem_godelPresentedOrderTable_iff hp hq).symm

end LO.FirstOrder.SetTheory
