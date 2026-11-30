module

public import Foundation.FirstOrder.SetTheory.LevyGodelWellOrderOperations
public import Foundation.FirstOrder.SetTheory.LevyOrderedOmegaIteration

@[expose] public section
namespace LO.FirstOrder.SetTheory
universe v

/-- The paired seed and the full native-omega ordered closure history. -/
def godelOrderingStatesFormula : Semisentence ℒₛₑₜ 3 :=
  ∃⁰ (boundedKPairGraph #0 #3 #2 ⋏
    (levyOmegaIterationFormula godelOrderingStateStepFormula).subst ![#1,#0])

theorem godelOrderingStatesFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 godelOrderingStatesFormula := by
  have hPair : IsLevyFormula.{0,v} 𝚺 1
      (boundedKPairGraph #0 #3 #2 : Semisentence ℒₛₑₜ 4) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedKPairGraph_membershipBounded _ _ _)).of_zero
  exact (hPair.and
    (godelOrderingStateStepFormula_sigmaOne.omegaIteration.rew (Rew.subst ![#1,#0]))).exs

/-- Extract the coherent union relation from the native history. -/
def godelOrderingHullOrderFormula : Semisentence ℒₛₑₜ 3 :=
  ∃⁰ (∃⁰ (godelOrderingStatesFormula.subst ![#1,#3,#4] ⋏
    (boundedRangeGraph #0 #1 ⋏ wellOrderFamilyRelationFormula.subst ![#2,#0])))

theorem godelOrderingHullOrderFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 godelOrderingHullOrderFormula := by
  have hRange : IsLevyFormula.{0,v} 𝚺 1
      (boundedRangeGraph #0 #1 : Semisentence ℒₛₑₜ 5) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedRangeGraph_membershipBounded _ _)).of_zero
  exact ((godelOrderingStatesFormula_sigmaOne.rew (Rew.subst ![#1,#3,#4])).and
    (hRange.and (wellOrderFamilyRelationFormula_sigmaOne.rew (Rew.subst ![#2,#0])))).exs.exs

/-- The typed Def order, including its existing empty default off
transitive carriers. No validity test on the old order is introduced. -/
def godelDefinablePowerSetOrderFormula : Semisentence ℒₛₑₜ 3 :=
  ∃⁰ (∃⁰ (∃⁰ (∃⁰ (boundedDefSeedGraph #3 #6 ⋏
    (godelOrderingSeedOrderFormula.subst ![#2,#5,#6] ⋏
      (godelOrderingHullOrderFormula.subst ![#1,#2,#3] ⋏
        (totalDefinablePowerSetFormula #0 #6 ⋏ boundedRelationRestrictionGraph #4 #1 #0)))))))

theorem godelDefinablePowerSetOrderFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 godelDefinablePowerSetOrderFormula := by
  have hSeed : IsLevyFormula.{0,v} 𝚺 1
      (boundedDefSeedGraph #3 #6 : Semisentence ℒₛₑₜ 7) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedDefSeedGraph_membershipBounded _ _)).of_zero
  have hRestrict : IsLevyFormula.{0,v} 𝚺 1
      (boundedRelationRestrictionGraph #4 #1 #0 : Semisentence ℒₛₑₜ 7) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedRelationRestrictionGraph_membershipBounded _ _ _)).of_zero
  exact (hSeed.and
    ((godelOrderingSeedOrderFormula_sigmaOne.rew (Rew.subst ![#2,#5,#6])).and
      ((godelOrderingHullOrderFormula_sigmaOne.rew (Rew.subst ![#1,#2,#3])).and
        ((totalDefinablePowerSetFormula_sigmaOne #0 #6).and hRestrict)))).exs.exs.exs.exs

/-- Fixed graph of the actual paired successor state of the L ordering. -/
def constructibleOrderingSuccessorFormula : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ (∃⁰ (∃⁰ (∃⁰ (boundedPi1Graph #3 #5 ⋏
    (boundedPi2Graph #2 #5 ⋏ (totalDefinablePowerSetFormula #1 #3 ⋏
      (godelDefinablePowerSetOrderFormula.subst ![#0,#2,#3] ⋏ boundedKPairGraph #4 #1 #0)))))))

theorem constructibleOrderingSuccessorFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 constructibleOrderingSuccessorFormula := by
  have h₁ : IsLevyFormula.{0,v} 𝚺 1
      (boundedPi1Graph #3 #5 : Semisentence ℒₛₑₜ 6) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedPi1Graph_membershipBounded _ _)).of_zero
  have h₂ : IsLevyFormula.{0,v} 𝚺 1
      (boundedPi2Graph #2 #5 : Semisentence ℒₛₑₜ 6) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedPi2Graph_membershipBounded _ _)).of_zero
  have hPair : IsLevyFormula.{0,v} 𝚺 1
      (boundedKPairGraph #4 #1 #0 : Semisentence ℒₛₑₜ 6) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedKPairGraph_membershipBounded _ _ _)).of_zero
  exact (h₁.and (h₂.and ((totalDefinablePowerSetFormula_sigmaOne #1 #3).and
    ((godelDefinablePowerSetOrderFormula_sigmaOne.rew (Rew.subst ![#0,#2,#3])).and hPair)))).exs.exs.exs.exs

variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem eval_godelOrderingStatesFormula (e : Fin 3 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε godelOrderingStatesFormula ↔
      e 0 = godelOrderingStates (e 1) (e 2) := by
  have hIter := eval_levyOmegaIterationFormula_eq godelOrderingStateStepFormula
    (godelOrderingStateStep : V → V) godelOrderingStateStep.definable ε
    (fun e ↦ eval_godelOrderingStateStepFormula e ε)
  simp only [godelOrderingStatesFormula,Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and,eval_boundedKPairGraph_iff,
    Semiformula.eval_substs,hIter,Semiterm.val_bvar]
  simp [godelOrderingStates]

theorem eval_godelOrderingHullOrderFormula (e : Fin 3 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε godelOrderingHullOrderFormula ↔
      e 0 = godelOrderingHullOrder (e 1) (e 2) := by
  simp only [godelOrderingHullOrderFormula,Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and,Semiformula.eval_substs,
    eval_godelOrderingStatesFormula,eval_boundedRangeGraph_iff,
    eval_wellOrderFamilyRelationFormula,Semiterm.val_bvar]
  simp [godelOrderingHullOrder,godelOrderingHullFamily]

theorem eval_godelDefinablePowerSetOrderFormula (e : Fin 3 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε godelDefinablePowerSetOrderFormula ↔
      e 0 = godelDefinablePowerSetOrder (e 1) (e 2) := by
  simp only [godelDefinablePowerSetOrderFormula,Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and,Semiformula.eval_substs,
    eval_boundedDefSeedGraph,eval_godelOrderingSeedOrderFormula,
    eval_godelOrderingHullOrderFormula,eval_totalDefinablePowerSetFormula,
    eval_boundedRelationRestrictionGraph,Semiterm.val_bvar]
  simp [godelDefinablePowerSetOrder]

theorem eval_constructibleOrderingSuccessorFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε constructibleOrderingSuccessorFormula ↔
      e 0 = constructibleOrderingSuccessor (e 1) := by
  simp only [constructibleOrderingSuccessorFormula,Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and,eval_boundedPi1Graph_iff,eval_boundedPi2Graph_iff,
    eval_totalDefinablePowerSetFormula,Semiformula.eval_substs,
    eval_godelDefinablePowerSetOrderFormula,eval_boundedKPairGraph_iff,Semiterm.val_bvar]
  simp [constructibleOrderingSuccessor]

theorem godelOrderingStatesFormula_deltaOne :
    IsLevyFormula.{0,v} 𝚺 1 godelOrderingStatesFormula ∧
      IsLevyFormula.{0,v} 𝚷 1 godelOrderingStatesFormula := by
  apply godelOrderingStatesFormula_sigmaOne.graph_isDelta
  · intro V _ _ _ _ e ε y z hy hz
    exact ((eval_godelOrderingStatesFormula (y :> e) ε).mp hy).trans
      ((eval_godelOrderingStatesFormula (z :> e) ε).mp hz).symm
  · intro V _ _ _ _ e ε
    exact ⟨godelOrderingStates (e 0) (e 1),(eval_godelOrderingStatesFormula _ ε).mpr rfl⟩

theorem godelOrderingHullOrderFormula_deltaOne :
    IsLevyFormula.{0,v} 𝚺 1 godelOrderingHullOrderFormula ∧
      IsLevyFormula.{0,v} 𝚷 1 godelOrderingHullOrderFormula := by
  apply godelOrderingHullOrderFormula_sigmaOne.graph_isDelta
  · intro V _ _ _ _ e ε y z hy hz
    exact ((eval_godelOrderingHullOrderFormula (y :> e) ε).mp hy).trans
      ((eval_godelOrderingHullOrderFormula (z :> e) ε).mp hz).symm
  · intro V _ _ _ _ e ε
    exact ⟨godelOrderingHullOrder (e 0) (e 1),(eval_godelOrderingHullOrderFormula _ ε).mpr rfl⟩

theorem godelDefinablePowerSetOrderFormula_deltaOne :
    IsLevyFormula.{0,v} 𝚺 1 godelDefinablePowerSetOrderFormula ∧
      IsLevyFormula.{0,v} 𝚷 1 godelDefinablePowerSetOrderFormula := by
  apply godelDefinablePowerSetOrderFormula_sigmaOne.graph_isDelta
  · intro V _ _ _ _ e ε y z hy hz
    exact ((eval_godelDefinablePowerSetOrderFormula (y :> e) ε).mp hy).trans
      ((eval_godelDefinablePowerSetOrderFormula (z :> e) ε).mp hz).symm
  · intro V _ _ _ _ e ε
    exact ⟨godelDefinablePowerSetOrder (e 0) (e 1),
      (eval_godelDefinablePowerSetOrderFormula _ ε).mpr rfl⟩

theorem constructibleOrderingSuccessorFormula_singleValued :
    ZFFormulaSingleValued.{0,v} constructibleOrderingSuccessorFormula := by
  intro V _ _ _ _ e ε y z hy hz
  exact ((eval_constructibleOrderingSuccessorFormula (y :> e) ε).mp hy).trans
    ((eval_constructibleOrderingSuccessorFormula (z :> e) ε).mp hz).symm

theorem constructibleOrderingSuccessorFormula_total :
    ZFFormulaTotal.{0,v} constructibleOrderingSuccessorFormula := by
  intro V _ _ _ _ e ε
  exact ⟨constructibleOrderingSuccessor (e 0),
    (eval_constructibleOrderingSuccessorFormula _ ε).mpr rfl⟩

end LO.FirstOrder.SetTheory
