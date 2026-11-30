module

public import Foundation.FirstOrder.SetTheory.GodelPresentedRoundLocal
public import Foundation.FirstOrder.SetTheory.GodelOrderingRoundComparison
public import Foundation.FirstOrder.SetTheory.LocalSetFormulaEvaluation
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A full output has been seen by round k if it has *some* presentation
of depth at most k; the queried presentation itself can be arbitrarily deep. -/
def IsGodelRoundSeen (A k p : V) : Prop :=
  ∃ q, IsGodelRoundPresentation A k q ∧ (⟨q,p⟩ₖ : V) ∈ internalGodelIndependentEqualityQueries A

theorem isGodelRoundSeen_iff_value_mem {A k p : V}
    (hk : k ∈ (ω : V)) (hp : p ∈ internalGodelPresentationPool A) :
    IsGodelRoundSeen A k p ↔ godelPresentationValue A p ∈ godelClosureStage (A ∪ ({A} : V)) k := by
  rw [← exists_godelRoundPresentation_iff hk]
  exact ⟨fun ⟨q,hq,h⟩ ↦ ⟨q,hq,(kpair_mem_internalGodelIndependentEqualityQueries_iff_value hq.1 hp).mp h⟩,
    fun ⟨q,hq,h⟩ ↦ ⟨q,hq,(kpair_mem_internalGodelIndependentEqualityQueries_iff_value hq.1 hp).mpr h⟩⟩

/-- Recognition of a newly admitted value is independent of the depth of
the particular code presented to the test. -/
theorem isGodelRoundSeen_succ_and_not_iff_value_mem_new {A k p : V}
    (hk : k ∈ (ω : V)) (hp : p ∈ internalGodelPresentationPool A) :
    (IsGodelRoundSeen A (succ k) p ∧ ¬ IsGodelRoundSeen A k p) ↔
      godelPresentationValue A p ∈ godelOrderingNew (godelClosureStage (A ∪ ({A} : V)) k) := by
  rw [isGodelRoundSeen_iff_value_mem (ω_succ_closed hk) hp, isGodelRoundSeen_iff_value_mem hk hp,
    godelOrderingNew_eq_successive_carrier_difference hk,mem_sdiff_iff]

/-- Slots p,P,k,H,E. Search the actual guarded pool for a shallow
representative of the same full output. No denotation or closure-stage
carrier is named by the formula. -/
def godelRoundSeenFormula : Semisentence ℒₛₑₜ 5 :=
  membershipBex #1 (godelRoundPresentationFormula.subst ![#0,#2,#3,#4] ⋏
    boundedPairMemGraph #5 #0 #1)

theorem godelRoundSeenFormula_membershipBounded : IsMembershipBounded godelRoundSeenFormula :=
  .bex _ (.and (godelRoundPresentationFormula_membershipBounded.subst _) (boundedPairMemGraph_membershipBounded _ _ _))

theorem evalInSet_godelRoundSeenFormula_iff {A M H k p : V}
    (hM : IsTransitive M)
    (hH : ∀ n c : V, IsInternalGodelExpression n c → ∀ d : V,
      (⟨d,c⟩ₖ : V) ∈ H ↔ d = internalGodelExpressionDepth c)
    (he : ∀ i, (![p,internalGodelPresentationPool A,k,H,internalGodelIndependentEqualityQueries A] : Fin 5 → V) i ∈ M) :
    evalInSet M ![p,internalGodelPresentationPool A,k,H,internalGodelIndependentEqualityQueries A]
        Empty.elim godelRoundSeenFormula ↔ IsGodelRoundSeen A k p := by
  let P := internalGodelPresentationPool A
  let E := internalGodelIndependentEqualityQueries A
  let e : Fin 5 → V := ![p,P,k,H,E]
  change evalInSet M e Empty.elim (membershipBex #1 _) ↔ _
  rw [evalInSet_membershipBex hM e he]
  change (∃ q ∈ P, evalInSet M (q :> e) Empty.elim _) ↔ _
  have hBody (q : V) (hq : q ∈ P) :
      evalInSet M (q :> e) Empty.elim
        (godelRoundPresentationFormula.subst ![#0,#2,#3,#4] ⋏ boundedPairMemGraph #5 #0 #1) ↔
        IsGodelRoundPresentation A k q ∧ (⟨q,p⟩ₖ : V) ∈ E := by
    have hqM := hM.transitive P (he 1) q hq
    have he' : ∀ i, (q :> e) i ∈ M := Fin.cases hqM he
    let σ : Fin 4 → Semiterm ℒₛₑₜ Empty 6 := ![#0,#2,#3,#4]
    have hSub := evalInSet_closed_subst M godelRoundPresentationFormula σ (q :> e) he'
    have hArgs : (fun i ↦ (σ i).valm V (q :> e) Empty.elim) = ![q,P,k,H] := by
      funext i; fin_cases i <;> rfl
    rw [hArgs] at hSub
    have hRound : evalInSet M ![q,P,k,H] Empty.elim godelRoundPresentationFormula ↔
        IsGodelRoundPresentation A k q := by
      apply evalInSet_godelRoundPresentationFormula_iff hM _ ?_ rfl hH
      intro i; fin_cases i
      · exact hqM
      · exact he 1
      · exact he 2
      · exact he 3
    have hEq : evalInSet M (q :> e) Empty.elim (boundedPairMemGraph #5 #0 #1) ↔
        (⟨q,p⟩ₖ : V) ∈ E :=
      ((boundedPairMemGraph_membershipBounded (#5 : Semiterm ℒₛₑₜ Empty 6) #0 #1).evalInSet_iff
        (fun a ha b hb ↦ hM.transitive a ha b hb) (q :> e) Empty.elim he' (fun i ↦ nomatch i)).trans
        (eval_boundedPairMemGraph_iff (q :> e) Empty.elim _ _ _)
    rw [evalInSet_and_iff]
    exact and_congr (hSub.trans hRound) hEq
  exact ⟨fun ⟨q,hq,h⟩ ↦ ⟨q,(hBody q hq).mp h⟩,
    fun ⟨q,hq,h⟩ ↦ ⟨q,hq.1,(hBody q hq.1).mpr ⟨hq,h⟩⟩⟩

end LO.FirstOrder.SetTheory
