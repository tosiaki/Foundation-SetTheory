module

public import Foundation.FirstOrder.SetTheory.LevyGodelWellOrderClosure
public import Foundation.FirstOrder.SetTheory.LevyGeneralSuccLimitRecursion
public import Foundation.FirstOrder.SetTheory.ConstructibleClassWellOrder

@[expose] public section
namespace LO.FirstOrder.SetTheory
universe v

/-- The actual initial paired state is named intrinsically by a bounded
pair check, not by an extra parameter or a model-dependent constant. -/
def constructibleOrderingInitialFormula : Semisentence ℒₛₑₜ 1 :=
  boundedPairComponents #0 (boundedNumeralGraph 0 #0 ⋏ boundedNumeralGraph 0 #1)

theorem constructibleOrderingInitialFormula_membershipBounded :
    IsMembershipBounded constructibleOrderingInitialFormula :=
  boundedPairComponents_membershipBounded _
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedNumeralGraph_membershipBounded _ _))

/-- The same raw three-branch history operation as constructibleOrderingStep.
The negative successor test is set-bounded by the history domain. -/
def constructibleOrderingStepFormula : Semisentence ℒₛₑₜ 2 :=
  levyGeneralSuccLimitStepFormula constructibleOrderingInitialFormula
    constructibleOrderingSuccessorFormula constructibleOrderingLimitFormula

theorem constructibleOrderingStepFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 constructibleOrderingStepFormula :=
  ((IsLevyFormula.of_bounded 𝚺 constructibleOrderingInitialFormula_membershipBounded).of_zero).generalSuccLimitStep
    constructibleOrderingSuccessorFormula_sigmaOne
      constructibleOrderingLimitFormula_sigmaOne

/-- Fixed graph of the existing native paired ordinal recursion.
The explicit ordinal guard excludes uninterpreted off-ordinal defaults. -/
def constructibleOrderingStateFormula : Semisentence ℒₛₑₜ 2 :=
  levyOrdinalRecursionFormula constructibleOrderingStepFormula

theorem constructibleOrderingStateFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 constructibleOrderingStateFormula :=
  constructibleOrderingStepFormula_sigmaOne.ordinalRecursionGraph

/-- Fixed output-first graph (order,ordinal) of the canonical stage order. -/
def constructibleWellOrderFormula : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ (constructibleOrderingStateFormula.subst ![#0,#2] ⋏ boundedPi2Graph #1 #0)

theorem constructibleWellOrderFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 constructibleWellOrderFormula := by
  have hPi : IsLevyFormula.{0,v} 𝚺 1
      (boundedPi2Graph #1 #0 : Semisentence ℒₛₑₜ 3) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedPi2Graph_membershipBounded _ _)).of_zero
  exact ((constructibleOrderingStateFormula_sigmaOne.rew (Rew.subst ![#0,#2])).and hPi).exs

/-- The coherent class comparison is Sigma-one. No Delta-one claim is
made for unbounded constructibility or this unbounded class relation. -/
def constructibleLessFormula : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ (∃⁰ (constructibleWellOrderFormula.subst ![#0,#1] ⋏ boundedPairMemGraph #0 #2 #3))

theorem constructibleLessFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 constructibleLessFormula := by
  have hPair : IsLevyFormula.{0,v} 𝚺 1
      (boundedPairMemGraph #0 #2 #3 : Semisentence ℒₛₑₜ 4) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedPairMemGraph_membershipBounded _ _ _)).of_zero
  exact ((constructibleWellOrderFormula_sigmaOne.rew (Rew.subst ![#0,#1])).and hPair).exs.exs

section Semantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_constructibleOrderingInitialFormula (e : Fin 1 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε constructibleOrderingInitialFormula ↔ e 0 = ⟨∅,∅⟩ₖ := by
  simp only [constructibleOrderingInitialFormula,eval_boundedPairComponents,
    LogicalConnective.HomClass.map_and,eval_boundedNumeralGraph_iff,Semiterm.val_bvar]
  simp [zero_def]

theorem eval_constructibleOrderingStepFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε constructibleOrderingStepFormula ↔
      e 0 = constructibleOrderingStep (e 1) :=
  eval_levyGeneralSuccLimitStepFormula _ _ _ ⟨∅,∅⟩ₖ
    constructibleOrderingSuccessor constructibleOrderingLimit ε
    (fun w ↦ eval_constructibleOrderingInitialFormula w ε)
    (fun w ↦ eval_constructibleOrderingSuccessorFormula w ε)
    (fun w ↦ eval_constructibleOrderingLimitFormula w ε) e

theorem eval_constructibleOrderingStateFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε constructibleOrderingStateFormula ↔
      IsOrdinal (e 1) ∧ e 0 = constructibleOrderingState (e 1) := by
  rw [constructibleOrderingStateFormula,
    eval_levyOrdinalRecursionFormula constructibleOrderingStepFormula
      constructibleOrderingStep ε (fun w ↦ eval_constructibleOrderingStepFormula w ε) e]
  rfl

theorem eval_constructibleWellOrderFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε constructibleWellOrderFormula ↔
      IsOrdinal (e 1) ∧ e 0 = constructibleWellOrder (e 1) := by
  simp only [constructibleWellOrderFormula,Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and,Semiformula.eval_substs,
    eval_constructibleOrderingStateFormula,eval_boundedPi2Graph_iff,Semiterm.val_bvar]
  change (∃ p, (IsOrdinal (e 1) ∧ p = constructibleOrderingState (e 1)) ∧
    e 0 = kpair.π₂ p) ↔ _
  constructor
  · rintro ⟨p,⟨hα,rfl⟩,hR⟩
    exact ⟨hα,hR⟩
  · rintro ⟨hα,hR⟩
    exact ⟨constructibleOrderingState (e 1),⟨hα,rfl⟩,hR⟩

theorem eval_constructibleLessFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε constructibleLessFormula ↔ constructibleLess (e 0) (e 1) := by
  simp only [constructibleLessFormula,Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and,Semiformula.eval_substs,
    eval_constructibleWellOrderFormula,eval_boundedPairMemGraph_iff,Semiterm.val_bvar]
  change (∃ α R, (IsOrdinal α ∧ R = constructibleWellOrder α) ∧
    ⟨e 0,e 1⟩ₖ ∈ R) ↔ _
  constructor
  · rintro ⟨α,R,⟨hα,rfl⟩,hPair⟩
    exact ⟨α,hα,hPair⟩
  · rintro ⟨α,hα,hPair⟩
    exact ⟨α,constructibleWellOrder α,⟨hα,rfl⟩,hPair⟩

end Semantics

theorem constructibleOrderingStepFormula_singleValued :
    ZFFormulaSingleValued.{0,v} constructibleOrderingStepFormula := by
  intro V _ _ _ _ e ε y z hy hz
  exact ((eval_constructibleOrderingStepFormula (y :> e) ε).mp hy).trans
    ((eval_constructibleOrderingStepFormula (z :> e) ε).mp hz).symm

theorem constructibleOrderingStepFormula_total :
    ZFFormulaTotal.{0,v} constructibleOrderingStepFormula := by
  intro V _ _ _ _ e ε
  exact ⟨constructibleOrderingStep (e 0),
    (eval_constructibleOrderingStepFormula _ ε).mpr rfl⟩

theorem constructibleOrderingStepFormula_deltaOne :
    IsLevyFormula.{0,v} 𝚺 1 constructibleOrderingStepFormula ∧
      IsLevyFormula.{0,v} 𝚷 1 constructibleOrderingStepFormula :=
  constructibleOrderingStepFormula_sigmaOne.graph_isDelta
    constructibleOrderingStepFormula_singleValued constructibleOrderingStepFormula_total

theorem constructibleOrderingStateFormula_deltaOne :
    IsLevyFormula.{0,v} 𝚺 1 constructibleOrderingStateFormula ∧
      IsLevyFormula.{0,v} 𝚷 1 constructibleOrderingStateFormula :=
  constructibleOrderingStepFormula_sigmaOne.ordinalRecursionGraph_delta
    constructibleOrderingStepFormula_singleValued constructibleOrderingStepFormula_total

theorem constructibleWellOrderFormula_singleValued :
    ZFFormulaSingleValued.{0,v} constructibleWellOrderFormula := by
  intro V _ _ _ _ e ε y z hy hz
  exact ((eval_constructibleWellOrderFormula (y :> e) ε).mp hy).2.trans
    ((eval_constructibleWellOrderFormula (z :> e) ε).mp hz).2.symm

/-- Its bounded ordinal domain, not a totalized off-ordinal choice, is
what allows the canonical stage-order graph to be uniformly Delta-one. -/
theorem constructibleWellOrderFormula_deltaOne :
    IsLevyFormula.{0,v} 𝚺 1 constructibleWellOrderFormula ∧
      IsLevyFormula.{0,v} 𝚷 1 constructibleWellOrderFormula := by
  have hOrd : IsLevyFormula.{0,v} 𝚷 1 IsOrdinal.dfn :=
    (IsLevyFormula.of_bounded 𝚷 isOrdinal_membershipBounded).of_zero
  have hDomain : IsLevyFormula.{0,v} 𝚷 1 (∃⁰ constructibleWellOrderFormula) := by
    apply hOrd.of_equivalent
    intro V _ _ _ _ e ε
    have hε : ε = Empty.elim := by funext i; exact Empty.elim i
    rw [hε]
    have hOrdinal := Defined.eval_iff (M := V) (φ := IsOrdinal.dfn) e
    rw [hOrdinal,Semiformula.eval_ex]
    simp only [eval_constructibleWellOrderFormula,Matrix.cons_val_zero]
    exact ⟨fun hα ↦ ⟨constructibleWellOrder (e 0),hα,rfl⟩,
      fun ⟨_,hα,_⟩ ↦ hα⟩
  exact constructibleWellOrderFormula_sigmaOne.partialGraph_isDelta_of_domain
    hDomain constructibleWellOrderFormula_singleValued

end LO.FirstOrder.SetTheory
