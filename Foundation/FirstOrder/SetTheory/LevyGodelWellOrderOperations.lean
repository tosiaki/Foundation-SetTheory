module

public import Foundation.FirstOrder.SetTheory.GodelWellOrderClosure
public import Foundation.FirstOrder.SetTheory.GodelWellOrderStepComplexity
public import Foundation.FirstOrder.SetTheory.ConstructibleWellOrder

@[expose] public section
namespace LO.FirstOrder.SetTheory
universe v

/-- Exact raw paired-state step. Total projections are used even on
non-pair inputs; no well-order or state-validity guard is inserted. -/
def godelOrderingStateStepFormula : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ (∃⁰ (∃⁰ (∃⁰ (boundedPi1Graph #3 #5 ⋏
    (boundedPi2Graph #2 #5 ⋏ (boundedGodelClosureStepGraph #1 #3 ⋏
      (godelOrderingStepFormula.subst ![#0,#2,#3] ⋏ boundedKPairGraph #4 #1 #0)))))))

theorem godelOrderingStateStepFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 godelOrderingStateStepFormula := by
  have h₁ : IsLevyFormula.{0,v} 𝚺 1
      (boundedPi1Graph #3 #5 : Semisentence ℒₛₑₜ 6) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedPi1Graph_membershipBounded _ _)).of_zero
  have h₂ : IsLevyFormula.{0,v} 𝚺 1
      (boundedPi2Graph #2 #5 : Semisentence ℒₛₑₜ 6) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedPi2Graph_membershipBounded _ _)).of_zero
  have h₃ : IsLevyFormula.{0,v} 𝚺 1
      (boundedGodelClosureStepGraph #1 #3 : Semisentence ℒₛₑₜ 6) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedGodelClosureStepGraph_membershipBounded _ _)).of_zero
  have h₄ : IsLevyFormula.{0,v} 𝚺 1
      (boundedKPairGraph #4 #1 #0 : Semisentence ℒₛₑₜ 6) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedKPairGraph_membershipBounded _ _ _)).of_zero
  exact (h₁.and (h₂.and (h₃.and
    ((godelOrderingStepFormula_sigmaOne.rew (Rew.subst ![#0,#2,#3])).and h₄)))).exs.exs.exs.exs

/-- The distinguished carrier is appended before primitive closure. The
extra witnesses name zero, the singleton, and the sum carrier. -/
def godelOrderingSeedOrderFormula : Semisentence ℒₛₑₜ 3 :=
  ∃⁰ (∃⁰ (∃⁰ (boundedNumeralGraph 0 #2 ⋏
    (boundedSingletonGraph #1 #5 ⋏ boundedOrderedUnionGraph #3 #4 #5 #2 #1 #0))))

theorem godelOrderingSeedOrderFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 godelOrderingSeedOrderFormula :=
  ((IsLevyFormula.of_bounded 𝚺
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedSingletonGraph_membershipBounded _ _)
        (boundedOrderedUnionGraph_membershipBounded _ _ _ _ _ _)))).of_zero).exs.exs.exs

/-- Componentwise limit unions, with raw domain and range witnesses. -/
def wellOrderFamilyCarrierFormula : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ (boundedDomainGraph #0 #2 ⋏ boundedSUnionGraph #1 #0)

def wellOrderFamilyRelationFormula : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ (boundedRangeGraph #0 #2 ⋏ boundedSUnionGraph #1 #0)

theorem wellOrderFamilyCarrierFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 wellOrderFamilyCarrierFormula :=
  ((IsLevyFormula.of_bounded 𝚺 (.and (boundedDomainGraph_membershipBounded _ _)
    (boundedSUnionGraph_membershipBounded _ _))).of_zero).exs

theorem wellOrderFamilyRelationFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 wellOrderFamilyRelationFormula :=
  ((IsLevyFormula.of_bounded 𝚺 (.and (boundedRangeGraph_membershipBounded _ _)
    (boundedSUnionGraph_membershipBounded _ _))).of_zero).exs

def constructibleOrderingLimitFormula : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ (∃⁰ (wellOrderFamilyCarrierFormula.subst ![#1,#3] ⋏
    (wellOrderFamilyRelationFormula.subst ![#0,#3] ⋏ boundedKPairGraph #2 #1 #0)))

theorem constructibleOrderingLimitFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 constructibleOrderingLimitFormula := by
  have hPair : IsLevyFormula.{0,v} 𝚺 1
      (boundedKPairGraph #2 #1 #0 : Semisentence ℒₛₑₜ 4) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedKPairGraph_membershipBounded _ _ _)).of_zero
  exact ((wellOrderFamilyCarrierFormula_sigmaOne.rew (Rew.subst ![#1,#3])).and
    ((wellOrderFamilyRelationFormula_sigmaOne.rew (Rew.subst ![#0,#3])).and hPair)).exs.exs

variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem eval_godelOrderingStateStepFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε godelOrderingStateStepFormula ↔
      e 0 = godelOrderingStateStep (e 1) := by
  simp only [godelOrderingStateStepFormula,Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and,eval_boundedPi1Graph_iff,eval_boundedPi2Graph_iff,
    eval_boundedGodelClosureStepGraph,Semiformula.eval_substs,
    eval_godelOrderingStepFormula,eval_boundedKPairGraph_iff,Semiterm.val_bvar]
  simp [godelOrderingStateStep]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_godelOrderingSeedOrderFormula (e : Fin 3 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε godelOrderingSeedOrderFormula ↔
      e 0 = godelOrderingSeedOrder (e 1) (e 2) := by
  simp only [godelOrderingSeedOrderFormula,Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and,eval_boundedNumeralGraph_iff,
    eval_boundedSingletonGraph_iff,eval_boundedOrderedUnionGraph,Semiterm.val_bvar]
  simp [godelOrderingSeedOrder,zero_def]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_wellOrderFamilyCarrierFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε wellOrderFamilyCarrierFormula ↔
      e 0 = wellOrderFamilyCarrier (e 1) := by
  simp only [wellOrderFamilyCarrierFormula,Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and,eval_boundedDomainGraph_iff,
    eval_boundedSUnionGraph_iff,Semiterm.val_bvar]
  simp [wellOrderFamilyCarrier]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_wellOrderFamilyRelationFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε wellOrderFamilyRelationFormula ↔
      e 0 = wellOrderFamilyRelation (e 1) := by
  simp only [wellOrderFamilyRelationFormula,Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and,eval_boundedRangeGraph_iff,
    eval_boundedSUnionGraph_iff,Semiterm.val_bvar]
  simp [wellOrderFamilyRelation]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_constructibleOrderingLimitFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε constructibleOrderingLimitFormula ↔
      e 0 = constructibleOrderingLimit (e 1) := by
  simp only [constructibleOrderingLimitFormula,Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and,Semiformula.eval_substs,
    eval_wellOrderFamilyCarrierFormula,eval_wellOrderFamilyRelationFormula,
    eval_boundedKPairGraph_iff,Semiterm.val_bvar]
  simp [constructibleOrderingLimit]

theorem godelOrderingStateStepFormula_singleValued :
    ZFFormulaSingleValued.{0,v} godelOrderingStateStepFormula := by
  intro V _ _ _ _ e ε y z hy hz
  exact ((eval_godelOrderingStateStepFormula (y :> e) ε).mp hy).trans
    ((eval_godelOrderingStateStepFormula (z :> e) ε).mp hz).symm

theorem godelOrderingStateStepFormula_total : ZFFormulaTotal.{0,v} godelOrderingStateStepFormula := by
  intro V _ _ _ _ e ε
  exact ⟨godelOrderingStateStep (e 0),(eval_godelOrderingStateStepFormula _ ε).mpr rfl⟩

theorem godelOrderingStateStepFormula_deltaOne :
    IsLevyFormula.{0,v} 𝚺 1 godelOrderingStateStepFormula ∧
      IsLevyFormula.{0,v} 𝚷 1 godelOrderingStateStepFormula :=
  godelOrderingStateStepFormula_sigmaOne.graph_isDelta
    godelOrderingStateStepFormula_singleValued godelOrderingStateStepFormula_total

end LO.FirstOrder.SetTheory
