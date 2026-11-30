module

public import Foundation.FirstOrder.SetTheory.GodelPresentedTableSupport
public import Foundation.FirstOrder.SetTheory.GodelPresentedRoundSeen
public import Foundation.FirstOrder.SetTheory.LocalRelationTableGraph
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Slots p,q,k,succ k,P,H,E,T,O,W. Compare all guarded presentations,
including those whose output first appeared before their own syntax depth. -/
def godelPresentedSuccSeenAt (i j : Fin 10) : Semisentence ℒₛₑₜ 10 :=
  godelRoundSeenFormula.subst ![.bvar i,#4,.bvar j,#5,#6]

def godelPresentedSuccessorPairFormula : Semisentence ℒₛₑₜ 10 :=
  boundedPairMemGraph #7 #0 #1 ⋎
    ((godelPresentedSuccSeenAt 0 2 ⋏ (godelPresentedSuccSeenAt 1 3 ⋏ ∼ godelPresentedSuccSeenAt 1 2)) ⋎
      (godelPresentedSuccSeenAt 0 3 ⋏ ((∼ godelPresentedSuccSeenAt 0 2) ⋏
        (godelPresentedSuccSeenAt 1 3 ⋏ ((∼ godelPresentedSuccSeenAt 1 2) ⋏
          godelPresentedNewRoundFormula.subst ![#0,#1,#2,#4,#5,#6,#7,#8,#9])))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Row recognition needs the preceding table, not the next table, in M.
The preceding table is the saturated relation, not just a relation on shallow syntax. -/
theorem evalInSet_godelPresentedSuccessorPairFormula {α M R k p q : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M) (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M)
    (hk : k ∈ (ω : V)) (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hT : godelPresentedRoundTable (constructibleHierarchy α) R k ∈ M)
    (hp : p ∈ internalGodelPresentationPool (constructibleHierarchy α))
    (hq : q ∈ internalGodelPresentationPool (constructibleHierarchy α)) :
    evalInSet M (p :> q :> godelPresentedSuccessorParams (constructibleHierarchy α) k
      (godelPresentedRoundTable (constructibleHierarchy α) R k) (constructibleHierarchy (constructibleStageAdvance α 5)))
      Empty.elim godelPresentedSuccessorPairFormula ↔
      ⟨p,q⟩ₖ ∈ godelPresentedRoundTable (constructibleHierarchy α) R (succ k) := by
  let A := constructibleHierarchy α
  let P := internalGodelPresentationPool A
  let H : V := internalGodelExpressionDepthTable
  let E := internalGodelIndependentEqualityQueries A
  let T := godelPresentedRoundTable A R k
  let W := constructibleHierarchy (constructibleStageAdvance α 5)
  let params := godelPresentedSuccessorParams A k T W
  let e := p :> q :> params
  have hParams : ∀ i, params i ∈ M := godelPresentedSuccessorParams_mem hα hω hBound hk hT
  have hPool : P ∈ M := hParams 2
  have he : ∀ i, e i ∈ M := Fin.cases (hM.transitive P hPool p hp)
    (Fin.cases (hM.transitive P hPool q hq) hParams)
  have hOld : evalInSet M e Empty.elim (boundedPairMemGraph #7 #0 #1) ↔ (⟨p,q⟩ₖ : V) ∈ T :=
    ((boundedPairMemGraph_membershipBounded (#7 : Semiterm ℒₛₑₜ Empty 10) #0 #1).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦ nomatch i)).trans
      (eval_boundedPairMemGraph_iff e Empty.elim _ _ _)
  have hSeen (i j : Fin 10) (hi : e i ∈ P) (hj : e j ∈ (ω : V)) :
      evalInSet M e Empty.elim (godelPresentedSuccSeenAt i j) ↔
        godelPresentationValue A (e i) ∈ godelClosureStage (A ∪ {A}) (e j) := by
    let σ : Fin 5 → Semiterm ℒₛₑₜ Empty 10 := ![.bvar i,#4,.bvar j,#5,#6]
    have h := evalInSet_closed_subst M godelRoundSeenFormula σ e he
    have hEnv : (fun s ↦ (σ s).valm V e Empty.elim) = ![e i,P,e j,H,E] := by
      funext s; fin_cases s <;> rfl
    rw [hEnv] at h
    have hLocal : ∀ s, (![e i,P,e j,H,E] : Fin 5 → V) s ∈ M := by
      rw [← hEnv]
      exact fun s ↦ closedSetTerm_mem_of_assignment e he (σ s)
    exact h.trans ((evalInSet_godelRoundSeenFormula_iff (A := A) hM
      (fun _ _ hc d ↦ internalGodelExpressionDepthTable_code_iff hc d) hLocal).trans
        (isGodelRoundSeen_iff_value_mem hj hi))
  have hNew : evalInSet M e Empty.elim
      (godelPresentedNewRoundFormula.subst ![#0,#1,#2,#4,#5,#6,#7,#8,#9]) ↔
      godelPresentedNewRoundLt A k T p q := by
    let σ : Fin 9 → Semiterm ℒₛₑₜ Empty 10 := ![#0,#1,#2,#4,#5,#6,#7,#8,#9]
    have h := evalInSet_closed_subst M godelPresentedNewRoundFormula σ e he
    have hEnv : (fun s ↦ (σ s).valm V e Empty.elim) = ![p,q,k,P,H,E,T,godelOrderingLabelOrder,W] := by
      funext s; fin_cases s <;> rfl
    rw [hEnv] at h
    exact h.trans (evalInSet_godelPresentedNewRoundFormula_of_advance_nine_subset hα hω hM hBound hk hT hp hq)
  change evalInSet M e Empty.elim godelPresentedSuccessorPairFormula ↔ _
  rw [kpair_mem_godelPresentedRoundTable_succ_iff hk hR hp hq]
  simp only [godelPresentedSuccessorPairFormula,evalInSet_or_iff,evalInSet_and_iff,
    evalInSet_neg_iff e he,hOld,hSeen 0 2 hp hk,hSeen 1 2 hq hk,
    hSeen 0 3 hp (ω_succ_closed hk),hSeen 1 3 hq (ω_succ_closed hk),hNew]
  rfl

/-- Exact admission after a single Def step above any stage containing the
fixed support and the preceding table; no well-ordering of presentations is chosen. -/
theorem godelPresentedRoundTable_succ_mem_constructibleHierarchy_succ {α β R k : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hβ : IsOrdinal β)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ constructibleHierarchy β)
    (hk : k ∈ (ω : V)) (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hT : godelPresentedRoundTable (constructibleHierarchy α) R k ∈ constructibleHierarchy β) :
    godelPresentedRoundTable (constructibleHierarchy α) R (succ k) ∈ constructibleHierarchy (succ β) := by
  let A := constructibleHierarchy α
  let T := godelPresentedRoundTable A R k
  let W := constructibleHierarchy (constructibleStageAdvance α 5)
  rw [constructibleHierarchy_succ hβ]
  apply mem_definablePowerSet_of_localRelation (constructibleHierarchy_isTransitive hβ)
    #2 godelPresentedSuccessorPairFormula (godelPresentedSuccessorParams A k T W)
    (godelPresentedSuccessorParams_mem hα hω hBound hk hT)
    (godelPresentedRoundTable_subset_pool_product A R (succ k))
    (subset_trans (godelPresentedRoundTable_subset_advance_seven hα hω R (succ k))
      (subset_trans (constructibleHierarchy_advance_mono hα (show 7 ≤ 9 by decide)) hBound))
  intro p hp q hq
  exact evalInSet_godelPresentedSuccessorPairFormula hα hω (constructibleHierarchy_isTransitive hβ)
    hBound hk hR hT hp hq

/-- The genuine graph of the successor transition. In particular an arbitrary
proposed next table cannot add non-pair rows or compare unsupported values. -/
def godelPresentedSuccessorTableGraph : Semisentence ℒₛₑₜ 9 :=
  localRelationTableGraph #2 godelPresentedSuccessorPairFormula

theorem evalInSet_godelPresentedSuccessorTableGraph_eq {α M R k D : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M) (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M)
    (hk : k ∈ (ω : V)) (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hT : godelPresentedRoundTable (constructibleHierarchy α) R k ∈ M) (hD : D ∈ M) :
    evalInSet M (D :> godelPresentedSuccessorParams (constructibleHierarchy α) k
      (godelPresentedRoundTable (constructibleHierarchy α) R k) (constructibleHierarchy (constructibleStageAdvance α 5)))
      Empty.elim godelPresentedSuccessorTableGraph ↔ D = godelPresentedRoundTable (constructibleHierarchy α) R (succ k) := by
  apply evalInSet_localRelationTableGraph_eq hM #2 godelPresentedSuccessorPairFormula _
    (godelPresentedSuccessorParams_mem hα hω hBound hk hT) hD
    (godelPresentedRoundTable_subset_pool_product _ R (succ k))
  intro p hp q hq
  exact evalInSet_godelPresentedSuccessorPairFormula hα hω hM hBound hk hR hT hp hq

end LO.FirstOrder.SetTheory
