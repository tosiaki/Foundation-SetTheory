module

public import Foundation.FirstOrder.SetTheory.LevyDefinablePowerSet
public import Foundation.FirstOrder.SetTheory.LevySuccessorLimitRecursion
public import Foundation.FirstOrder.SetTheory.RelativeConstructibleHierarchy

@[expose] public section
namespace LO.FirstOrder.SetTheory

universe u v

/-- Bounded graph formula for binary intersection `z = x ∩ y`. -/
def boundedBinaryInterGraph {ξ : Type u} {n : ℕ}
    (z x y : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall z
    (Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift x] ⋏
      Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift y]) ⋏
  membershipBall y
    (Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift x] ➝
      Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift z])

theorem boundedBinaryInterGraph_membershipBounded {ξ : Type u} {n : ℕ}
    (z x y : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedBinaryInterGraph z x y) :=
  .and (.ball z (.and (.rel _ _) (.rel _ _)))
    (.ball y ((IsMembershipBounded.rel _ _).imp (.rel _ _)))

section InterSemantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedBinaryInterGraph {ξ : Type u} {n : ℕ}
    (z x y : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedBinaryInterGraph z x y) ↔
      z.valm V e ε = x.valm V e ε ∩ y.valm V e ε := by
  have hRaw : Semiformula.Evalm V e ε (boundedBinaryInterGraph z x y) ↔
      (∀ w ∈ z.valm V e ε, w ∈ x.valm V e ε ∧ w ∈ y.valm V e ε) ∧
      (∀ w ∈ y.valm V e ε, w ∈ x.valm V e ε → w ∈ z.valm V e ε) := by
    rw [boundedBinaryInterGraph, LogicalConnective.HomClass.map_and,
      eval_membershipBall, eval_membershipBall]
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_imply,
      Semiformula.eval_rel₂, Semiterm.val_bShift, Semiterm.val_bvar]
    rfl
  rw [hRaw, mem_ext_iff]
  simp only [mem_inter_iff]
  constructor
  · rintro ⟨h₁, h₂⟩ w
    exact ⟨h₁ w, fun ⟨hwx, hwy⟩ ↦ h₂ w hwy hwx⟩
  · intro h
    exact ⟨fun w hw ↦ (h w).mp hw, fun w hwy hwx ↦ (h w).mpr ⟨hwx, hwy⟩⟩

end InterSemantics

/-- Core `Σ₁` graph of `relativeDefinablePowerSet A M` on transitive carriers `M`,
with argument order `(D, A, M) = (#0, #1, #2)`. -/
def relativeDefinablePowerSetCoreFormula : Semisentence ℒₛₑₜ 3 :=
  boundedDefCarrier #2 ⋏
    (∃⁰ (∃⁰ (∃⁰ (boundedBinaryInterGraph #2 #4 #5 ⋏
      (boundedInsertGraph #1 #2 #5 ⋏
        (definablePowerSetFormula #0 #1 ⋏
          boundedDefSelectionGraph #3 #5 #0))))))

/-- Parameterized `Σ₁` graph of `relativeDefinablePowerSet A M` on transitive `M`. -/
def relativeDefinablePowerSetFormula {ξ : Type u} {n : ℕ}
    (D A M : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  (Rew.map (id : Fin 3 → Fin 3) (Empty.elim : Empty → ξ) ▹
    relativeDefinablePowerSetCoreFormula).subst ![D, A, M]

private theorem relativeDefinablePowerSetCoreFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 relativeDefinablePowerSetCoreFormula := by
  have hCarrier : IsLevyFormula.{0, v} 𝚺 1
      (boundedDefCarrier (#2 : Semiterm ℒₛₑₜ Empty 3)) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedDefCarrier_membershipBounded _)).of_zero
  have hInter : IsLevyFormula.{0, v} 𝚺 1
      (boundedBinaryInterGraph (#2 : Semiterm ℒₛₑₜ Empty 6) #4 #5) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedBinaryInterGraph_membershipBounded _ _ _)).of_zero
  have hInsert : IsLevyFormula.{0, v} 𝚺 1
      (boundedInsertGraph (#1 : Semiterm ℒₛₑₜ Empty 6) #2 #5) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedInsertGraph_membershipBounded _ _ _)).of_zero
  have hDef : IsLevyFormula.{0, v} 𝚺 1
      (definablePowerSetFormula (#0 : Semiterm ℒₛₑₜ Empty 6) #1) :=
    definablePowerSetFormula_sigmaOne #0 #1
  have hSel : IsLevyFormula.{0, v} 𝚺 1
      (boundedDefSelectionGraph (#3 : Semiterm ℒₛₑₜ Empty 6) #5 #0) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedDefSelectionGraph_membershipBounded _ _ _)).of_zero
  exact hCarrier.and (hInter.and (hInsert.and (hDef.and hSel))).exs.exs.exs

section RelDefCoreSemantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem eval_relativeDefinablePowerSetCoreFormula (e : Fin 3 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε relativeDefinablePowerSetCoreFormula ↔
      IsTransitive (e 2) ∧ e 0 = relativeDefinablePowerSet (e 1) (e 2) := by
  have hInter (I N P : V) :
      Semiformula.Evalm V (P :> N :> I :> e) ε (boundedBinaryInterGraph #2 #4 #5) ↔
        I = e 1 ∩ e 2 :=
    eval_boundedBinaryInterGraph #2 #4 #5 (P :> N :> I :> e) ε
  have hInsert (I N P : V) :
      Semiformula.Evalm V (P :> N :> I :> e) ε (boundedInsertGraph #1 #2 #5) ↔
        N = insert I (e 2) :=
    eval_boundedInsertGraph_iff #1 #2 #5 (P :> N :> I :> e) ε
  have hDef (I N P : V) :
      Semiformula.Evalm V (P :> N :> I :> e) ε (definablePowerSetFormula #0 #1) ↔
        IsTransitive N ∧ P = definablePowerSet N :=
    eval_definablePowerSetFormula #0 #1 (P :> N :> I :> e) ε
  have hSel (I N P : V) :
      Semiformula.Evalm V (P :> N :> I :> e) ε (boundedDefSelectionGraph #3 #5 #0) ↔
        ∀ B : V, B ∈ e 0 ↔ B ∈ P ∧ B ⊆ e 2 :=
    eval_boundedDefSelectionGraph #3 #5 #0 (P :> N :> I :> e) ε
  have hRaw : Semiformula.Evalm V e ε relativeDefinablePowerSetCoreFormula ↔
      IsTransitive (e 2) ∧ ∃ I N P : V,
        I = e 1 ∩ e 2 ∧ N = insert I (e 2) ∧
        (IsTransitive N ∧ P = definablePowerSet N) ∧
        ∀ B : V, B ∈ e 0 ↔ B ∈ P ∧ B ⊆ e 2 := by
    simp only [relativeDefinablePowerSetCoreFormula, LogicalConnective.HomClass.map_and,
      eval_boundedDefCarrier, Semiterm.val_bvar, Semiformula.eval_ex,
      hInter, hInsert, hDef, hSel]
    rfl
  have hInsUnion (I M : V) : insert I M = M ∪ ({I} : V) := by
    apply mem_ext; intro x
    simp only [mem_insert, mem_union_iff, mem_singleton_iff, or_comm]
  rw [hRaw]
  constructor
  · rintro ⟨hM, I, N, P, rfl, rfl, ⟨_, rfl⟩, hSelect⟩
    refine ⟨hM, mem_ext_iff.mpr fun B ↦ ?_⟩
    rw [hSelect B, mem_relativeDefinablePowerSet, ← hInsUnion]
  · rintro ⟨hM, hD⟩
    refine ⟨hM, e 1 ∩ e 2, insert (e 1 ∩ e 2) (e 2),
      definablePowerSet (insert (e 1 ∩ e 2) (e 2)), rfl, rfl,
      ⟨by rw [hInsUnion]; exact adjoinInter_isTransitive hM, rfl⟩, ?_⟩
    intro B
    rw [hD, mem_relativeDefinablePowerSet, ← hInsUnion]

/-- Totalized `Def_A(M)` returning `∅` on nontransitive inputs (used only off-domain
to form a total `Δ₁` recursion step). -/
noncomputable def transitiveRelativeDefinablePowerSet (A M : V) : V := by
  classical
  exact if IsTransitive M then relativeDefinablePowerSet A M else ∅

theorem transitiveRelativeDefinablePowerSet_of_transitive {A M : V} (hM : IsTransitive M) :
    transitiveRelativeDefinablePowerSet A M = relativeDefinablePowerSet A M := by
  simp [transitiveRelativeDefinablePowerSet, hM]

instance transitiveRelativeDefinablePowerSet_fixed_definable (A : V) :
    ℒₛₑₜ-function₁[V] (transitiveRelativeDefinablePowerSet A) := by
  have hd : ℒₛₑₜ-relation[V] (fun D M ↦
      (IsTransitive M ∧ D = relativeDefinablePowerSet A M) ∨
        (¬ IsTransitive M ∧ D = ∅)) := by
    have hRel : ℒₛₑₜ-function₁[V] (relativeDefinablePowerSet A) :=
      Language.DefinableFunction₂.comp (F := relativeDefinablePowerSet)
        (Language.DefinableFunction.const A) (Language.DefinableFunction.projection 0)
    definability
  apply hd.of_iff
  intro e
  change e 0 = transitiveRelativeDefinablePowerSet A (e 1) ↔ _
  unfold transitiveRelativeDefinablePowerSet
  split_ifs <;> simp_all

end RelDefCoreSemantics

/-- Totalized `Σ₁` graph of `transitiveRelativeDefinablePowerSet A M`, with argument
order `(D, A, M) = (#0, #1, #2)`. -/
def totalRelativeDefinablePowerSetCoreFormula : Semisentence ℒₛₑₜ 3 :=
  relativeDefinablePowerSetCoreFormula ⋎ (∼ boundedDefCarrier #2 ⋏ membershipBall #0 ⊥)

def totalRelativeDefinablePowerSetFormula {ξ : Type u} {n : ℕ}
    (D A M : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  (Rew.map (id : Fin 3 → Fin 3) (Empty.elim : Empty → ξ) ▹
    totalRelativeDefinablePowerSetCoreFormula).subst ![D, A, M]

private theorem totalRelativeDefinablePowerSetCoreFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 totalRelativeDefinablePowerSetCoreFormula := by
  have hDefault : IsMembershipBounded
      (∼ boundedDefCarrier (#2 : Semiterm ℒₛₑₜ Empty 3) ⋏ membershipBall #0 ⊥) :=
    .and (boundedDefCarrier_membershipBounded _).neg (.ball #0 .falsum)
  exact relativeDefinablePowerSetCoreFormula_sigmaOne.or
    ((IsLevyFormula.of_bounded 𝚺 hDefault).of_zero)

section TotalRelDefSemantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem eval_totalRelativeDefinablePowerSetCoreFormula (e : Fin 3 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε totalRelativeDefinablePowerSetCoreFormula ↔
      e 0 = transitiveRelativeDefinablePowerSet (e 1) (e 2) := by
  have hEmpty : Semiformula.Evalm V e ε (membershipBall #0 ⊥) ↔ e 0 = ∅ := by
    simp [mem_ext_iff]
  classical
  simp only [totalRelativeDefinablePowerSetCoreFormula, LogicalConnective.HomClass.map_or,
    LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_neg,
    eval_relativeDefinablePowerSetCoreFormula, eval_boundedDefCarrier, Semiterm.val_bvar, hEmpty]
  by_cases hM : IsTransitive (e 2) <;> simp [transitiveRelativeDefinablePowerSet, hM]

theorem eval_totalRelativeDefinablePowerSetFormula {ξ : Type u} {n : ℕ}
    (D A M : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (totalRelativeDefinablePowerSetFormula D A M) ↔
      D.valm V e ε = transitiveRelativeDefinablePowerSet (A.valm V e ε) (M.valm V e ε) := by
  rw [totalRelativeDefinablePowerSetFormula, Semiformula.eval_substs, Semiformula.eval_map]
  exact eval_totalRelativeDefinablePowerSetCoreFormula _ _

end TotalRelDefSemantics

theorem totalRelativeDefinablePowerSetFormula_sigmaOne {ξ : Type u} {n : ℕ}
    (D A M : Semiterm ℒₛₑₜ ξ n) :
    IsLevyFormula.{u, v} 𝚺 1 (totalRelativeDefinablePowerSetFormula D A M) :=
  (totalRelativeDefinablePowerSetCoreFormula_sigmaOne.rew
    (Rew.map (id : Fin 3 → Fin 3) (Empty.elim : Empty → ξ))).rew (Rew.subst ![D, A, M])

/-- Parameterized successor/limit step formula for `L_α[A]` with `A` stored in `&()`. -/
def relativeConstructibleSuccLimitFormula : Semiformula ℒₛₑₜ Unit 2 :=
  levySuccLimitStepFormula
    (Rew.map (id : Fin 1 → Fin 1) (Empty.elim : Empty → Unit) ▹ boundedIsEmpty)
    (totalRelativeDefinablePowerSetFormula #0 &() #1)

/-- Parameterized ordinal-guarded graph formula for `Y = L_α[A]` with `A` in `&()`. -/
def relativeConstructibleHierarchyParamFormula : Semiformula ℒₛₑₜ Unit 2 :=
  levyOrdinalRecursionFormula relativeConstructibleSuccLimitFormula

/-- Closed `Semisentence ℒₛₑₜ 3` for the ordinal-guarded graph `IsOrdinal α ∧ Y = L_α[A]`
with argument order `(Y, A, α) = (#0, #1, #2)`. -/
def relativeConstructibleHierarchyFormula : Semisentence ℒₛₑₜ 3 :=
  (Rew.bind ![#0, #2] (fun _ ↦ #1)) ▹ relativeConstructibleHierarchyParamFormula

/-- `Semisentence ℒₛₑₜ 2` expressing `IsRelativeConstructible B x` with `(x, B) = (#0, #1)`. -/
def isRelativeConstructibleFormula : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ (∃⁰ (relativeConstructibleHierarchyFormula.subst ![#0, #3, #1] ⋏
    .rel Language.Set.Rel.mem ![#2, #0]))

theorem relativeConstructibleSuccLimitFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 relativeConstructibleSuccLimitFormula :=
  ((IsLevyFormula.of_bounded 𝚺
    (boundedIsEmpty_membershipBounded.rew (Rew.map id Empty.elim))).of_zero).succLimitStep
      (totalRelativeDefinablePowerSetFormula_sigmaOne #0 &() #1)

section HierarchySemantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem eval_relativeConstructibleSuccLimitFormula (e : Fin 2 → V) (ε : Unit → V) :
    Semiformula.Evalm V e ε relativeConstructibleSuccLimitFormula ↔
      e 0 = IsOrdinal.SuccLimitRecursionStep ∅
        (transitiveRelativeDefinablePowerSet (ε ())) (e 1) := by
  have hInitial (w : Fin 1 → V) :
      Semiformula.Evalm V w ε
        (Rew.map (id : Fin 1 → Fin 1) (Empty.elim : Empty → Unit) ▹ boundedIsEmpty) ↔
          w 0 = ∅ := by
    rw [Semiformula.eval_map]
    simpa only [Empty.eq_elim] using
      (eval_boundedIsEmpty_iff w).trans isEmpty_iff_eq_empty
  have hStep (w : Fin 2 → V) :
      Semiformula.Evalm V w ε (totalRelativeDefinablePowerSetFormula #0 &() #1) ↔
        w 0 = transitiveRelativeDefinablePowerSet (ε ()) (w 1) :=
    eval_totalRelativeDefinablePowerSetFormula #0 &() #1 w ε
  exact eval_levySuccLimitStepFormula _ _ ∅ (transitiveRelativeDefinablePowerSet (ε ())) ε
    hInitial hStep e

theorem transitiveRelDefRecursion_eq_relativeConstructibleHierarchy (A : V) {α : V}
    (hα : IsOrdinal α) :
    IsOrdinal.transfiniteRecursionValueFn
      (IsOrdinal.SuccLimitRecursionStep ∅ (transitiveRelativeDefinablePowerSet A)) α =
        relativeConstructibleHierarchy A α := by
  apply IsOrdinal.succLimit_values_eq_of_step_agrees ∅
    (relativeDefinablePowerSet A) (transitiveRelativeDefinablePowerSet A)
    (Language.DefinableFunction₂.comp (F := relativeDefinablePowerSet)
      (Language.DefinableFunction.const A) (Language.DefinableFunction.projection 0))
    (transitiveRelativeDefinablePowerSet_fixed_definable A) ?_ hα
  intro β hβ
  exact transitiveRelativeDefinablePowerSet_of_transitive
    (relativeConstructibleHierarchy_isTransitive A hβ)

theorem eval_relativeConstructibleHierarchyParamFormula (e : Fin 2 → V) (ε : Unit → V) :
    Semiformula.Evalm V e ε relativeConstructibleHierarchyParamFormula ↔
      IsOrdinal (e 1) ∧ e 0 = relativeConstructibleHierarchy (ε ()) (e 1) := by
  rw [relativeConstructibleHierarchyParamFormula,
    eval_levyOrdinalRecursionFormula relativeConstructibleSuccLimitFormula
      (IsOrdinal.SuccLimitRecursionStep ∅ (transitiveRelativeDefinablePowerSet (ε ()))) ε
      (fun w ↦ eval_relativeConstructibleSuccLimitFormula w ε) e]
  change (IsOrdinal (e 1) ∧ e 0 =
    IsOrdinal.transfiniteRecursionValueFn
      (IsOrdinal.SuccLimitRecursionStep ∅ (transitiveRelativeDefinablePowerSet (ε ()))) (e 1)) ↔ _
  exact and_congr_right fun hα ↦ by
    rw [transitiveRelDefRecursion_eq_relativeConstructibleHierarchy (ε ()) hα]

theorem eval_relativeConstructibleHierarchyFormula (e : Fin 3 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε relativeConstructibleHierarchyFormula ↔
      IsOrdinal (e 2) ∧ e 0 = relativeConstructibleHierarchy (e 1) (e 2) := by
  rw [relativeConstructibleHierarchyFormula, Semiformula.eval_rew]
  have hBound : (Semiterm.valm (L := ℒₛₑₜ) V e ε ∘
      Rew.bind (L := ℒₛₑₜ) ![#0, #2] (fun _ : Unit ↦ #1) ∘ Semiterm.bvar) = ![e 0, e 2] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k => exact Fin.elim0 k
  have hFree : (Semiterm.valm (L := ℒₛₑₜ) V e ε ∘
      Rew.bind (L := ℒₛₑₜ) ![#0, #2] (fun _ : Unit ↦ #1) ∘ Semiterm.fvar) =
      (fun _ : Unit ↦ e 1) := by
    funext _; rfl
  rw [hBound, hFree]
  exact eval_relativeConstructibleHierarchyParamFormula ![e 0, e 2] (fun _ ↦ e 1)

theorem eval_isRelativeConstructibleFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε isRelativeConstructibleFormula ↔
      IsRelativeConstructible (e 1) (e 0) := by
  have hGraph (α Y : V) :
      Semiformula.Evalm V (Y :> α :> e) ε
        (relativeConstructibleHierarchyFormula.subst ![#0, #3, #1]) ↔
          IsOrdinal α ∧ Y = relativeConstructibleHierarchy (e 1) α := by
    rw [Semiformula.eval_substs]
    exact eval_relativeConstructibleHierarchyFormula _ ε
  simp only [isRelativeConstructibleFormula, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, hGraph, Semiformula.eval_rel₂,
    Semiterm.val_bvar, Matrix.cons_val_zero]
  change (∃ α Y, (IsOrdinal α ∧ Y = relativeConstructibleHierarchy (e 1) α) ∧ e 0 ∈ Y) ↔ _
  constructor
  · rintro ⟨α, Y, ⟨hα, rfl⟩, hx⟩
    exact ⟨α, hα, hx⟩
  · rintro ⟨α, hα, hx⟩
    exact ⟨α, _, ⟨hα, rfl⟩, hx⟩

end HierarchySemantics

theorem relativeConstructibleSuccLimitFormula_singleValued :
    ZFFormulaSingleValued.{0, v} relativeConstructibleSuccLimitFormula := by
  intro V _ _ _ _ e ε y z hy hz
  exact ((eval_relativeConstructibleSuccLimitFormula (y :> e) ε).mp hy).trans
    ((eval_relativeConstructibleSuccLimitFormula (z :> e) ε).mp hz).symm

theorem relativeConstructibleSuccLimitFormula_total :
    ZFFormulaTotal.{0, v} relativeConstructibleSuccLimitFormula := by
  intro V _ _ _ _ e ε
  exact ⟨_, (eval_relativeConstructibleSuccLimitFormula
    (IsOrdinal.SuccLimitRecursionStep ∅
      (transitiveRelativeDefinablePowerSet (ε ())) (e 0) :> e) ε).mpr rfl⟩

/-- The graph of `L_α[A]` is uniformly `Δ₁` in `ZF`. -/
theorem relativeConstructibleHierarchyParamFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 relativeConstructibleHierarchyParamFormula ∧
      IsLevyFormula.{0, v} 𝚷 1 relativeConstructibleHierarchyParamFormula :=
  relativeConstructibleSuccLimitFormula_sigmaOne.ordinalRecursionGraph_delta
    relativeConstructibleSuccLimitFormula_singleValued
    relativeConstructibleSuccLimitFormula_total

theorem relativeConstructibleHierarchyFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 relativeConstructibleHierarchyFormula ∧
      IsLevyFormula.{0, v} 𝚷 1 relativeConstructibleHierarchyFormula :=
  ⟨relativeConstructibleHierarchyParamFormula_deltaOne.1.rew _,
    relativeConstructibleHierarchyParamFormula_deltaOne.2.rew _⟩

end LO.FirstOrder.SetTheory
