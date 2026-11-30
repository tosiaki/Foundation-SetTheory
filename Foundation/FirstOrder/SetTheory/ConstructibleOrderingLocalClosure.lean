module

public import Foundation.FirstOrder.SetTheory.GodelOrderingLocalClosure
public import Foundation.FirstOrder.SetTheory.ConstructibleLimitOperations
public import Foundation.FirstOrder.SetTheory.ConstructibleFiniteStages
public import Foundation.FirstOrder.SetTheory.LevyGodelClosureComplexity

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- One simultaneous operation-image set costs only six successor stages.
The uniform fifth stage contains all output elements, and bounded Def
admission collects exactly those elements at the sixth stage. -/
theorem godelClosureStep_mem_constructibleHierarchy_advance_six {α S : V}
    (hα : IsOrdinal α) (hS : S ∈ constructibleHierarchy α) :
    godelClosureStep S ∈ constructibleHierarchy (constructibleStageAdvance α 6) := by
  let γ := constructibleStageAdvance α 5
  have hγ : IsOrdinal γ := constructibleStageAdvance_isOrdinal hα 5
  have hTrans := constructibleHierarchy_isTransitive hα
  have hUp : constructibleHierarchy α ⊆ constructibleHierarchy γ :=
    constructibleHierarchy_advance_mono hα (show 0 ≤ 5 by decide)
  have hSub : godelClosureStep S ⊆ constructibleHierarchy γ := by
    intro z hz
    rcases mem_godelClosureStep.mp hz with hz | ⟨a,ha,b,hb,i,rfl⟩ | ⟨a,ha,i,rfl⟩
    · exact hUp z (hTrans.transitive S hS z hz)
    · exact godelBinaryOperation_mem_constructibleHierarchy_advance i hα
        (hTrans.transitive S hS a ha) (hTrans.transitive S hS b hb)
    · exact godelUnaryOperation_mem_constructibleHierarchy_advance i hα
        (hTrans.transitive S hS a ha)
  have hDef : godelClosureStep S ∈ definablePowerSet (constructibleHierarchy γ) := by
    let φ : Semisentence ℒₛₑₜ 2 := boundedGodelClosureMember #1 #0
    have hφ : IsMembershipBounded φ := boundedGodelClosureMember_membershipBounded _ _
    apply mem_definablePowerSet_of_evalInSet φ ![S]
      (by intro i; fin_cases i; exact hUp S hS) hSub
    intro z hz
    rw [hφ.evalInSet_iff
      (fun a ha b hb ↦ (constructibleHierarchy_isTransitive hγ).transitive a ha b hb)
      (z :> ![S]) Empty.elim (Fin.cases hz
        (Fin.cases (hUp S hS) (fun i ↦ Fin.elim0 i))) (fun i ↦ Empty.elim i)]
    exact mem_godelClosureStep.trans
      (eval_boundedGodelClosureMember #1 #0 (z :> ![S]) Empty.elim).symm
  change godelClosureStep S ∈ constructibleHierarchy (succ γ)
  rw [constructibleHierarchy_succ hγ]
  exact hDef

/-- Every nonzero limit L stage contains the actual simultaneous
operation-image set of each of its members. No local ZF is assumed. -/
theorem godelClosureStep_mem_constructibleHierarchy_limit {δ S : V}
    (hδ : IsLimitOrdinal δ) (hS : S ∈ constructibleHierarchy δ) :
    godelClosureStep S ∈ constructibleHierarchy δ := by
  obtain ⟨α,hαδ,hS⟩ := (mem_constructibleHierarchy_limit hδ).mp hS
  exact (mem_constructibleHierarchy_limit hδ).mpr
    ⟨constructibleStageAdvance α 6,constructibleStageAdvance_mem_limit hδ hαδ 6,
      godelClosureStep_mem_constructibleHierarchy_advance_six (hδ.1.of_mem hαδ) hS⟩

private theorem limit_ordering_empty {δ : V} (hδ : IsLimitOrdinal δ) :
    (∅ : V) ∈ constructibleHierarchy δ :=
  mem_constructibleHierarchy_limit_of_hf hδ isLimitOrdinal_omega.empty_mem_cumulativeHierarchy

/-- All sixteen concrete witnesses are available at every limit L
stage; this is actual witness membership, not only bounded absoluteness. -/
theorem godelOrderingStepWitnesses_mem_constructibleHierarchy_limit {δ R S : V}
    (hδ : IsLimitOrdinal δ) (hR : R ∈ constructibleHierarchy δ)
    (hS : S ∈ constructibleHierarchy δ) :
    ∀ i : Fin 16, godelOrderingStepWitnesses R S i ∈ constructibleHierarchy δ :=
  (constructibleHierarchy_limit_godelClosed hδ).localOrderingStepWitnesses
    (limit_ordering_empty hδ) hR hS (godelClosureStep_mem_constructibleHierarchy_limit hδ hS)

theorem godelOrderingStep_mem_constructibleHierarchy_limit {δ R S : V}
    (hδ : IsLimitOrdinal δ) (hR : R ∈ constructibleHierarchy δ)
    (hS : S ∈ constructibleHierarchy δ) :
    godelOrderingStep R S ∈ constructibleHierarchy δ :=
  (constructibleHierarchy_limit_godelClosed hδ).localOrderingStep
    (limit_ordering_empty hδ) hR hS (godelClosureStep_mem_constructibleHierarchy_limit hδ hS)

/-- This includes malformed raw inputs: both projections and the total
state step are actual members of the same limit stage. -/
theorem godelOrderingStateStep_mem_constructibleHierarchy_limit {δ p : V}
    (hδ : IsLimitOrdinal δ) (hp : p ∈ constructibleHierarchy δ) :
    godelOrderingStateStep p ∈ constructibleHierarchy δ :=
  (constructibleHierarchy_limit_godelClosed hδ).localOrderingStateStep
    (limit_ordering_empty hδ) (fun _ hS ↦
      godelClosureStep_mem_constructibleHierarchy_limit hδ hS) hp

/-- The fixed primitive-step formula is locally exact at arbitrary
limit L stages, including ones that are not models of ZF. -/
theorem evalInSet_godelOrderingStepFormula_constructibleHierarchy_limit {δ : V}
    (hδ : IsLimitOrdinal δ) (e : Fin 3 → V)
    (he : ∀ i, e i ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) e Empty.elim godelOrderingStepFormula ↔
      e 0 = godelOrderingStep (e 1) (e 2) :=
  evalInSet_godelOrderingStepFormula_of_closure (constructibleHierarchy_isTransitive hδ.1)
    (constructibleHierarchy_limit_godelClosed hδ) (limit_ordering_empty hδ) e he
    (godelClosureStep_mem_constructibleHierarchy_limit hδ (he 2))

end LO.FirstOrder.SetTheory
