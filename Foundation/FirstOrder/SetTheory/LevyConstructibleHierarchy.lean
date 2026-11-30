module

public import Foundation.FirstOrder.SetTheory.LevyDefinablePowerSet
public import Foundation.FirstOrder.SetTheory.LevySuccessorLimitRecursion
public import Foundation.FirstOrder.SetTheory.ConstructibleClass

@[expose] public section
namespace LO.FirstOrder.SetTheory
universe v

/-- The typed successor operation is used only to obtain a total Sigma-one
step on arbitrary histories. Its values on actual constructible stages
are proved to agree with the original native Def operation below. -/
def constructibleSuccessorLimitFormula : Semisentence ℒₛₑₜ 2 :=
  levySuccLimitStepFormula boundedIsEmpty (totalDefinablePowerSetFormula #0 #1)

/-- A fixed ordinal-guarded graph for the existing constructible hierarchy. -/
def constructibleHierarchyFormula : Semisentence ℒₛₑₜ 2 :=
  levyOrdinalRecursionFormula constructibleSuccessorLimitFormula

/-- Membership in a specified constructible stage, with input order (x,alpha). -/
def constructibleStageMembershipFormula : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ (constructibleHierarchyFormula.subst ![#0,#2] ⋏
    .rel Language.Set.Rel.mem ![#1,#0])

/-- Unbounded constructibility is existential over stages and is asserted
Sigma-one only, not Delta-one. -/
def isConstructibleFormula : Semisentence ℒₛₑₜ 1 :=
  ∃⁰ (∃⁰ (constructibleHierarchyFormula.subst ![#0,#1] ⋏
    .rel Language.Set.Rel.mem ![#2,#0]))

theorem constructibleSuccessorLimitFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 constructibleSuccessorLimitFormula :=
  ((IsLevyFormula.of_bounded 𝚺 boundedIsEmpty_membershipBounded).of_zero).succLimitStep
    (totalDefinablePowerSetFormula_sigmaOne #0 #1)

section Semantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem eval_constructibleSuccessorLimitFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε constructibleSuccessorLimitFormula ↔
      e 0 = IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet (e 1) := by
  have hInitial (w : Fin 1 → V) :
      Semiformula.Evalm V w ε boundedIsEmpty ↔ w 0 = ∅ := by
    have hε : ε = Empty.elim := by funext i; exact Empty.elim i
    rw [hε,eval_boundedIsEmpty_iff,isEmpty_iff_eq_empty]
  have hStep (w : Fin 2 → V) :
      Semiformula.Evalm V w ε (totalDefinablePowerSetFormula #0 #1) ↔
        w 0 = transitiveDefinablePowerSet (w 1) :=
    eval_totalDefinablePowerSetFormula #0 #1 w ε
  exact eval_levySuccLimitStepFormula _ _ ∅ transitiveDefinablePowerSet ε
    hInitial hStep e

/-- The new typed-step recursion has exactly the old hierarchy values at
every native ordinal. No assertion is made about off-ordinal defaults. -/
theorem transitiveDefRecursion_eq_constructibleHierarchy {α : V} (hα : IsOrdinal α) :
    IsOrdinal.transfiniteRecursionValueFn
      (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) α =
        constructibleHierarchy α := by
  apply IsOrdinal.succLimit_values_eq_of_step_agrees ∅ definablePowerSet
    transitiveDefinablePowerSet definablePowerSet.definable
    transitiveDefinablePowerSet.definable ?_ hα
  intro β hβ
  exact transitiveDefinablePowerSet_of_transitive (constructibleHierarchy_isTransitive hβ)

theorem eval_constructibleHierarchyFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε constructibleHierarchyFormula ↔
      IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1) := by
  rw [constructibleHierarchyFormula,
    eval_levyOrdinalRecursionFormula constructibleSuccessorLimitFormula
      (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) ε
      (fun w ↦ eval_constructibleSuccessorLimitFormula w ε) e]
  change (IsOrdinal (e 1) ∧ e 0 =
    IsOrdinal.transfiniteRecursionValueFn
      (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) (e 1)) ↔ _
  exact and_congr_right (fun hα ↦ by
    rw [transitiveDefRecursion_eq_constructibleHierarchy hα])

theorem eval_constructibleStageMembershipFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε constructibleStageMembershipFormula ↔
      IsOrdinal (e 1) ∧ e 0 ∈ constructibleHierarchy (e 1) := by
  have hGraph (Y : V) :
      Semiformula.Evalm V (Y :> e) ε
        (constructibleHierarchyFormula.subst ![#0,#2]) ↔
          IsOrdinal (e 1) ∧ Y = constructibleHierarchy (e 1) := by
    rw [Semiformula.eval_substs]
    exact eval_constructibleHierarchyFormula _ ε
  simp only [constructibleStageMembershipFormula,Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and,hGraph,Semiformula.eval_rel₂,
    Semiterm.val_bvar,Matrix.cons_val_zero]
  change (∃ Y, (IsOrdinal (e 1) ∧ Y = constructibleHierarchy (e 1)) ∧ e 0 ∈ Y) ↔ _
  constructor
  · rintro ⟨Y,⟨hα,rfl⟩,hx⟩
    exact ⟨hα,hx⟩
  · rintro ⟨hα,hx⟩
    exact ⟨_,⟨hα,rfl⟩,hx⟩

theorem eval_isConstructibleFormula (e : Fin 1 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε isConstructibleFormula ↔ IsConstructible (e 0) := by
  have hGraph (α Y : V) :
      Semiformula.Evalm V (Y :> α :> e) ε
        (constructibleHierarchyFormula.subst ![#0,#1]) ↔
          IsOrdinal α ∧ Y = constructibleHierarchy α := by
    rw [Semiformula.eval_substs]
    exact eval_constructibleHierarchyFormula _ ε
  simp only [isConstructibleFormula,Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and,hGraph,Semiformula.eval_rel₂,
    Semiterm.val_bvar,Matrix.cons_val_zero]
  change (∃ α Y, (IsOrdinal α ∧ Y = constructibleHierarchy α) ∧ e 0 ∈ Y) ↔ _
  constructor
  · rintro ⟨α,Y,⟨hα,rfl⟩,hx⟩
    exact ⟨α,hα,hx⟩
  · rintro ⟨α,hα,hx⟩
    exact ⟨α,_,⟨hα,rfl⟩,hx⟩

end Semantics

theorem constructibleSuccessorLimitFormula_singleValued :
    ZFFormulaSingleValued.{0,v} constructibleSuccessorLimitFormula := by
  intro V _ _ _ _ e ε y z hy hz
  exact ((eval_constructibleSuccessorLimitFormula (y :> e) ε).mp hy).trans
    ((eval_constructibleSuccessorLimitFormula (z :> e) ε).mp hz).symm

theorem constructibleSuccessorLimitFormula_total :
    ZFFormulaTotal.{0,v} constructibleSuccessorLimitFormula := by
  intro V _ _ _ _ e ε
  exact ⟨_,(eval_constructibleSuccessorLimitFormula
    (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet (e 0) :> e) ε).mpr rfl⟩

/-- The graph of the original native L hierarchy is uniformly Delta-one,
with the bounded ordinal domain explicit. -/
theorem constructibleHierarchyFormula_deltaOne :
    IsLevyFormula.{0,v} 𝚺 1 constructibleHierarchyFormula ∧
      IsLevyFormula.{0,v} 𝚷 1 constructibleHierarchyFormula :=
  constructibleSuccessorLimitFormula_sigmaOne.ordinalRecursionGraph_delta
    constructibleSuccessorLimitFormula_singleValued constructibleSuccessorLimitFormula_total

theorem constructibleStageMembershipFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 constructibleStageMembershipFormula :=
  ((constructibleHierarchyFormula_deltaOne.1.rew (Rew.subst ![#0,#2])).and
    (IsLevyFormula.mem 𝚺 1 #1 #0)).exs

theorem isConstructibleFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 isConstructibleFormula :=
  ((constructibleHierarchyFormula_deltaOne.1.rew (Rew.subst ![#0,#1])).and
    (IsLevyFormula.mem 𝚺 1 #2 #0)).exs.exs

/-- Specified-stage membership is Delta-one. The ordinal guard prevents
the universal countercertificate from becoming vacuously true off-domain. -/
theorem constructibleStageMembershipFormula_piOne :
    IsLevyFormula.{0,v} 𝚷 1 constructibleStageMembershipFormula := by
  let bad : Semisentence ℒₛₑₜ 2 :=
    ∃⁰ (constructibleHierarchyFormula.subst ![#0,#2] ⋏
      .nrel Language.Set.Rel.mem ![#1,#0])
  let ord : Semisentence ℒₛₑₜ 2 := IsOrdinal.dfn.subst ![#1]
  have hBad : IsLevyFormula.{0,v} 𝚺 1 bad :=
    ((constructibleHierarchyFormula_deltaOne.1.rew (Rew.subst ![#0,#2])).and
      (IsLevyFormula.mem 𝚷 1 #1 #0).neg).exs
  have hOrd : IsLevyFormula.{0,v} 𝚷 1 ord :=
    ((IsLevyFormula.of_bounded 𝚷 isOrdinal_membershipBounded).rew
      (Rew.subst ![#1])).of_zero
  apply (hOrd.and hBad.neg).of_equivalent
  intro V _ _ _ _ e ε
  have hOrdEval : Semiformula.Evalm V e ε ord ↔ IsOrdinal (e 1) := by
    change Semiformula.Evalm V e ε (IsOrdinal.dfn.subst ![#1]) ↔ _
    rw [Semiformula.eval_substs]
    have hε : ε = Empty.elim := by funext i; exact Empty.elim i
    rw [hε]
    exact Defined.eval_iff (M := V) (φ := IsOrdinal.dfn) (fun _ : Fin 1 ↦ e 1)
  have hGraph (Y : V) :
      Semiformula.Evalm V (Y :> e) ε
        (constructibleHierarchyFormula.subst ![#0,#2]) ↔
          IsOrdinal (e 1) ∧ Y = constructibleHierarchy (e 1) := by
    rw [Semiformula.eval_substs]
    exact eval_constructibleHierarchyFormula _ ε
  have hBadEval : Semiformula.Evalm V e ε bad ↔
      IsOrdinal (e 1) ∧ e 0 ∉ constructibleHierarchy (e 1) := by
    simp only [bad,Semiformula.eval_ex,LogicalConnective.HomClass.map_and,
      hGraph,Semiformula.eval_nrel₂,Semiterm.val_bvar,Matrix.cons_val_zero]
    change (∃ Y, (IsOrdinal (e 1) ∧ Y = constructibleHierarchy (e 1)) ∧
      e 0 ∉ Y) ↔ _
    constructor
    · rintro ⟨Y,⟨hα,rfl⟩,hx⟩
      exact ⟨hα,hx⟩
    · rintro ⟨hα,hx⟩
      exact ⟨_,⟨hα,rfl⟩,hx⟩
  rw [LogicalConnective.HomClass.map_and,LogicalConnective.HomClass.map_neg,
    hOrdEval,hBadEval,eval_constructibleStageMembershipFormula]
  constructor
  · rintro ⟨hα,hNot⟩
    refine ⟨hα,?_⟩
    by_contra hx
    exact hNot ⟨hα,hx⟩
  · rintro ⟨hα,hx⟩
    exact ⟨hα,fun h ↦ h.2 hx⟩

theorem constructibleStageMembershipFormula_deltaOne :
    IsLevyFormula.{0,v} 𝚺 1 constructibleStageMembershipFormula ∧
      IsLevyFormula.{0,v} 𝚷 1 constructibleStageMembershipFormula :=
  ⟨constructibleStageMembershipFormula_sigmaOne,constructibleStageMembershipFormula_piOne⟩

end LO.FirstOrder.SetTheory

