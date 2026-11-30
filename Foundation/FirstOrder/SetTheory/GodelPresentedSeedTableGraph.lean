module

public import Foundation.FirstOrder.SetTheory.GodelPresentedSeedTableLocal
public import Foundation.FirstOrder.SetTheory.LocalRelationTableGraph

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Slots D,A,P,E,R. The original seed order is a parameter, but the
candidate presentation table D is never used to compare its own inputs. -/
def godelPresentedSeedTableGraph : Semisentence ℒₛₑₜ 5 :=
  localRelationTableGraph (#1 : Semiterm ℒₛₑₜ Empty 4) godelPresentedSeedLtFormula

theorem godelPresentedSeedTableGraph_membershipBounded :
    IsMembershipBounded godelPresentedSeedTableGraph :=
  boundedBinaryRelationGraph_membershipBounded _ _ (godelPresentedSeedLtFormula_membershipBounded.subst _)

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem evalInSet_godelPresentedSeedTableGraph_iff {A M D R : V} (hM : IsTransitive M)
    (hR : R ⊆ (A ∪ ({A} : V)) ×ˢ (A ∪ ({A} : V)))
    (hA : A ∈ M) (hP : internalGodelPresentationPool A ∈ M)
    (hE : internalGodelIndependentEqualityQueries A ∈ M) (hRMem : R ∈ M) (hD : D ∈ M) :
    evalInSet M ![D,A,internalGodelPresentationPool A,internalGodelIndependentEqualityQueries A,R]
      Empty.elim godelPresentedSeedTableGraph ↔ D = godelPresentedRoundTable A R 0 := by
  let e : Fin 4 → V := ![A,internalGodelPresentationPool A,internalGodelIndependentEqualityQueries A,R]
  have he : ∀ i, e i ∈ M := by
    intro i
    fin_cases i
    · exact hA
    · exact hP
    · exact hE
    · exact hRMem
  apply evalInSet_localRelationTableGraph_eq hM (#1 : Semiterm ℒₛₑₜ Empty 4) godelPresentedSeedLtFormula
    e he hD (godelPresentedRoundTable_subset_pool_product A R 0)
  intro p hp q hq
  change p ∈ internalGodelPresentationPool A at hp
  change q ∈ internalGodelPresentationPool A at hq
  have hEnv : ∀ i, (p :> q :> e) i ∈ M := Fin.cases (hM.transitive _ hP _ hp)
    (Fin.cases (hM.transitive _ hP _ hq) he)
  rw [godelPresentedRoundTable_zero]
  exact (evalInSet_godelPresentedSeedLtFormula_iff hM hR hp hq hEnv).trans
    (kpair_mem_godelPresentedOrderTable_iff hp hq).symm

theorem evalInSet_godelPresentedSeedTableGraph_of_advance_nine_subset {α M D R : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M)
    (hR : R ⊆ (constructibleHierarchy α ∪ {constructibleHierarchy α}) ×ˢ
      (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hRMem : R ∈ M) (hD : D ∈ M) :
    evalInSet M ![D,constructibleHierarchy α,internalGodelPresentationPool (constructibleHierarchy α),
        internalGodelIndependentEqualityQueries (constructibleHierarchy α),R]
      Empty.elim godelPresentedSeedTableGraph ↔ D = godelPresentedRoundTable (constructibleHierarchy α) R 0 := by
  have hUp {j : ℕ} (hj : j ≤ 9) := subset_trans (constructibleHierarchy_advance_mono hα hj) hBound
  exact evalInSet_godelPresentedSeedTableGraph_iff hM hR
    (hUp (show 1 ≤ 9 by decide) _ (constructibleHierarchy_mem_succ hα))
    (hUp (show 6 ≤ 9 by decide) _ (internalGodelPresentationPool_mem_constructibleHierarchy_advance_six hα hω))
    (hBound _ (internalGodelIndependentEqualityQueries_mem_constructibleHierarchy_advance_nine hα hω))
    hRMem hD

end LO.FirstOrder.SetTheory
