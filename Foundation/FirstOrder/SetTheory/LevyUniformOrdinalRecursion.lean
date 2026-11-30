module

public import Foundation.FirstOrder.SetTheory.LevyOrdinalRecursion
public import Foundation.FirstOrder.SetTheory.BoundedSetRestriction
public import Foundation.FirstOrder.SetTheory.LevyUniformFunctionClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory

universe u v
variable {ξ : Type u}

/-- One local recursion equation, with input order (stage, history).
Only the two displayed operation values are unrestricted witnesses. -/
def levyRecursionStageFormula (step : Semiformula ℒₛₑₜ ξ 2) :
    Semiformula ℒₛₑₜ ξ 2 :=
  ∃⁰ (∃⁰ (boundedValueGraph #1 #3 #2 ⋏
    (boundedRestrictionGraph #0 #3 #2 ⋏ step.subst ![#1,#0])))

/-- A history certificate with input order (history, ordinal).
The range bound makes native functionhood intrinsically bounded. -/
def levyRecursionHistoryFormula (step : Semiformula ℒₛₑₜ ξ 2) :
    Semiformula ℒₛₑₜ ξ 2 :=
  ∃⁰ (boundedFunctionGraph #1 #2 #0 ⋏
    membershipBall #2 ((levyRecursionStageFormula step).subst ![#0,#2]))

/-- Apply the step to a certified earlier graph, with output-first order. -/
def levyRecursionValueFormula (step : Semiformula ℒₛₑₜ ξ 2) :
    Semiformula ℒₛₑₜ ξ 2 :=
  ∃⁰ ((levyRecursionHistoryFormula step).subst ![#0,#2] ⋏ step.subst ![#1,#0])

/-- The recursion graph is guarded by its ordinal domain. -/
def levyOrdinalRecursionFormula (step : Semiformula ℒₛₑₜ ξ 2) :
    Semiformula ℒₛₑₜ ξ 2 :=
  (Rew.map (fun _ : Fin 1 ↦ (1 : Fin 2)) (Empty.elim : Empty → ξ) ▹
    IsOrdinal.dfn) ⋏ levyRecursionValueFormula step

namespace IsLevyFormula

theorem ordinalRecursionStage {s : ℕ} {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u,v} 𝚺 (s + 1) step) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) (levyRecursionStageFormula step) := by
  have hValue : IsLevyFormula.{u,v} 𝚺 (s + 1)
      (boundedValueGraph #1 #3 #2 : Semiformula ℒₛₑₜ ξ 4) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedValueGraph_membershipBounded _ _ _)).of_zero
  have hRestrict : IsLevyFormula.{u,v} 𝚺 (s + 1)
      (boundedRestrictionGraph #0 #3 #2 : Semiformula ℒₛₑₜ ξ 4) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedRestrictionGraph_membershipBounded _ _ _)).of_zero
  exact (hValue.and (hRestrict.and (hStep.rew (Rew.subst ![#1,#0])))).exs.exs

theorem ordinalRecursionHistory {s : ℕ} {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u,v} 𝚺 (s + 1) step) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) (levyRecursionHistoryFormula step) := by
  have hFunction : IsLevyFormula.{u,v} 𝚺 (s + 1)
      (boundedFunctionGraph #1 #2 #0 : Semiformula ℒₛₑₜ ξ 3) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedFunctionGraph_membershipBounded _ _ _)).of_zero
  exact (hFunction.and
    ((hStep.ordinalRecursionStage.rew (Rew.subst ![#0,#2])).ball #2)).exs

theorem ordinalRecursionValue {s : ℕ} {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u,v} 𝚺 (s + 1) step) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) (levyRecursionValueFormula step) :=
  ((hStep.ordinalRecursionHistory.rew (Rew.subst ![#0,#2])).and
    (hStep.rew (Rew.subst ![#1,#0]))).exs

/-- A single ordinal-recursion formula has the same positive Sigma
classification as the step, uniformly over all models and assignments. -/
theorem ordinalRecursionGraph {s : ℕ} {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u,v} 𝚺 (s + 1) step) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) (levyOrdinalRecursionFormula step) := by
  have hOrd : IsLevyFormula.{u,v} 𝚺 (s + 1)
      (Rew.map (fun _ : Fin 1 ↦ (1 : Fin 2)) (Empty.elim : Empty → ξ) ▹
        IsOrdinal.dfn) :=
    (IsLevyFormula.of_bounded 𝚺 (isOrdinal_membershipBounded.rew _)).of_zero
  exact hOrd.and hStep.ordinalRecursionValue

end IsLevyFormula

section Semantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem twoPrefix_eq (e : Fin 2 → V) : ![e 0,e 1] = e := by
  funext i
  exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun z ↦ Fin.elim0 z) j) i

theorem eval_levyRecursionStageFormula (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Evalm V e ε step ↔ e 0 = F (e 1))
    (e : Fin 2 → V) :
    Semiformula.Evalm V e ε (levyRecursionStageFormula step) ↔
      value (e 1) (e 0) = F ((e 1) ↾ (e 0)) := by
  have hValue (z r : V) :
      Semiformula.Evalm V (r :> z :> e) ε
        (boundedValueGraph #1 #3 #2) ↔ z = value (e 1) (e 0) :=
    eval_boundedValueGraph_iff #1 #3 #2 (r :> z :> e) ε
  have hRestrict (z r : V) :
      Semiformula.Evalm V (r :> z :> e) ε
        (boundedRestrictionGraph #0 #3 #2) ↔ r = (e 1) ↾ (e 0) :=
    eval_boundedRestrictionGraph_iff #0 #3 #2 (r :> z :> e) ε
  have hStep' (z r : V) :
      Semiformula.Evalm V (r :> z :> e) ε (step.subst ![#1,#0]) ↔ z = F r := by
    rw [Semiformula.eval_substs]
    have he : (fun i : Fin 2 ↦
        ((![#1,#0] : Fin 2 → Semiterm ℒₛₑₜ ξ 4) i).valm V (r :> z :> e) ε) = ![z,r] := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun q ↦ Fin.elim0 q) j) i
    rw [he]
    exact hStep ![z,r]
  simp only [levyRecursionStageFormula,Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and,hValue,hRestrict,hStep']
  simp

theorem eval_levyRecursionHistoryFormula (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Evalm V e ε step ↔ e 0 = F (e 1))
    (e : Fin 2 → V) :
    Semiformula.Evalm V e ε (levyRecursionHistoryFormula step) ↔
      IsOrdinal.IsRecursionFunctionGraph F (e 1) (e 0) := by
  have hFunction (B : V) :
      Semiformula.Evalm V (B :> e) ε (boundedFunctionGraph #1 #2 #0) ↔
        e 0 ∈ B ^ e 1 :=
    eval_boundedFunctionGraph_iff (B :> e) ε #1 #2 #0
  have hStage (B β : V) :
      Semiformula.Evalm V (β :> B :> e) ε
        ((levyRecursionStageFormula step).subst ![#0,#2]) ↔
          value (e 0) β = F ((e 0) ↾ β) := by
    rw [Semiformula.eval_substs]
    have he : (fun i : Fin 2 ↦
        ((![#0,#2] : Fin 2 → Semiterm ℒₛₑₜ ξ 4) i).valm V (β :> B :> e) ε) = ![β,e 0] := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun q ↦ Fin.elim0 q) j) i
    rw [he]
    exact eval_levyRecursionStageFormula step F ε hStep ![β,e 0]
  have hHistory : Semiformula.Evalm V e ε (levyRecursionHistoryFormula step) ↔
      ∃ B : V, e 0 ∈ B ^ e 1 ∧
        ∀ β ∈ e 1, value (e 0) β = F ((e 0) ↾ β) := by
    simp only [levyRecursionHistoryFormula,Semiformula.eval_ex,
      LogicalConnective.HomClass.map_and,hFunction,eval_membershipBall,
      Semiterm.val_bvar,hStage]
    rfl
  exact hHistory.trans (ordinalRecursionHistory_iff F (e 1) (e 0))

theorem eval_levyRecursionValueFormula (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Evalm V e ε step ↔ e 0 = F (e 1))
    (e : Fin 2 → V) :
    Semiformula.Evalm V e ε (levyRecursionValueFormula step) ↔
      IsOrdinal.IsTransfiniteRecursionValueOfFunction F (e 1) (e 0) := by
  have hHistory (f : V) :
      Semiformula.Evalm V (f :> e) ε
        ((levyRecursionHistoryFormula step).subst ![#0,#2]) ↔
          IsOrdinal.IsRecursionFunctionGraph F (e 1) f := by
    rw [Semiformula.eval_substs]
    have he : (fun i : Fin 2 ↦
        ((![#0,#2] : Fin 2 → Semiterm ℒₛₑₜ ξ 3) i).valm V (f :> e) ε) = ![f,e 1] := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun q ↦ Fin.elim0 q) j) i
    rw [he]
    exact eval_levyRecursionHistoryFormula step F ε hStep ![f,e 1]
  have hValue (f : V) :
      Semiformula.Evalm V (f :> e) ε (step.subst ![#1,#0]) ↔ e 0 = F f := by
    rw [Semiformula.eval_substs]
    have he : (fun i : Fin 2 ↦
        ((![#1,#0] : Fin 2 → Semiterm ℒₛₑₜ ξ 3) i).valm V (f :> e) ε) = ![e 0,f] := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun q ↦ Fin.elim0 q) j) i
    rw [he]
    exact hStep ![e 0,f]
  simp only [levyRecursionValueFormula,Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and,hHistory,hValue,
    IsOrdinal.IsTransfiniteRecursionValueOfFunction,Function.Graph]
  rfl

variable [V ⊧ₘ* 𝗭𝗙]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem step_definable (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Evalm V e ε step ↔ e 0 = F (e 1)) :
    ℒₛₑₜ-function₁[V] F := by
  refine ⟨Rew.rewriteMap ε ▹ step,?_⟩
  intro e
  simpa only [Semiformula.eval_rewriteMap,id_eq] using hStep e

/-- Exact semantics of the uniform recursion formula, including its
ordinal guard and excluding the default branch on nonordinals. -/
theorem eval_levyOrdinalRecursionFormula (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Evalm V e ε step ↔ e 0 = F (e 1))
    (e : Fin 2 → V) :
    Semiformula.Evalm V e ε (levyOrdinalRecursionFormula step) ↔
      IsOrdinal.IsTransfiniteRecursionValue F (e 0) (e 1) := by
  have hOrd : Semiformula.Evalm V e ε
      (Rew.map (fun _ : Fin 1 ↦ (1 : Fin 2)) (Empty.elim : Empty → ξ) ▹
        IsOrdinal.dfn) ↔ IsOrdinal (e 1) := by
    rw [Semiformula.eval_map]
    have hε : ε ∘ (Empty.elim : Empty → ξ) = Empty.elim := by
      funext i
      exact Empty.elim i
    rw [hε]
    exact Defined.eval_iff (M := V) (φ := IsOrdinal.dfn) (fun _ : Fin 1 ↦ e 1)
  rw [levyOrdinalRecursionFormula,LogicalConnective.HomClass.map_and,hOrd,
    eval_levyRecursionValueFormula step F ε hStep e]
  exact and_congr_right (fun hα ↦
    IsOrdinal.isTransfiniteRecursionValueOfFunction_iff_eq_transfiniteRecursionValueFn
      F (step_definable step F ε hStep) hα)

end Semantics


/-- Unique total graph formulas determine a meta-level function in each
model. This choice is used only in the semantic proof, not as an object-level
choice axiom or to choose the uniform normal form. -/
private theorem uniform_step_function (step : Semiformula ℒₛₑₜ ξ 2)
    (hUnique : ZFFormulaSingleValued.{u,v} step)
    (hTotal : ZFFormulaTotal.{u,v} step)
    (V : Type v) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
    (ε : ξ → V) :
    ∃ F : V → V, ∀ e, Semiformula.Evalm V e ε step ↔ e 0 = F (e 1) := by
  classical
  let F : V → V := fun r ↦ Classical.choose (hTotal V ![r] ε)
  have hF (r : V) : Semiformula.Evalm V (F r :> ![r]) ε step :=
    Classical.choose_spec (hTotal V ![r] ε)
  refine ⟨F,?_⟩
  intro e
  have he : (e 0 :> ![e 1]) = e := twoPrefix_eq e
  constructor
  · intro h
    have h' : Semiformula.Evalm V (e 0 :> ![e 1]) ε step := he.symm ▸ h
    exact hUnique V ![e 1] ε (e 0) (F (e 1)) h' (hF (e 1))
  · intro h
    have h' : Semiformula.Evalm V (e 0 :> ![e 1]) ε step := h.symm ▸ hF (e 1)
    exact he ▸ h'

namespace IsLevyFormula

/-- A uniformly total single-valued positive Sigma step has a uniformly
Delta ordinal-recursion graph. The domain normal form is just the bounded
ordinal predicate, and every normal-form witness keeps the original names. -/
theorem ordinalRecursionGraph_delta {s : ℕ} {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u,v} 𝚺 (s + 1) step)
    (hUnique : ZFFormulaSingleValued.{u,v} step)
    (hTotal : ZFFormulaTotal.{u,v} step) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) (levyOrdinalRecursionFormula step) ∧
      IsLevyFormula.{u,v} 𝚷 (s + 1) (levyOrdinalRecursionFormula step) := by
  have hOrdinal : IsLevyFormula.{u,v} 𝚷 (s + 1)
      (Rew.map (id : Fin 1 → Fin 1) (Empty.elim : Empty → ξ) ▹ IsOrdinal.dfn) :=
    (IsLevyFormula.of_bounded 𝚷 (isOrdinal_membershipBounded.rew _)).of_zero
  have hDomain : IsLevyFormula.{u,v} 𝚷 (s + 1)
      (∃⁰ (levyOrdinalRecursionFormula step)) := by
    apply hOrdinal.of_equivalent
    intro V _ _ _ _ e ε
    obtain ⟨F,hF⟩ := uniform_step_function step hUnique hTotal V ε
    have hOrd : Semiformula.Evalm V e ε
        (Rew.map (id : Fin 1 → Fin 1) (Empty.elim : Empty → ξ) ▹ IsOrdinal.dfn) ↔
          IsOrdinal (e 0) := by
      rw [Semiformula.eval_map]
      have hε : ε ∘ (Empty.elim : Empty → ξ) = Empty.elim := by
        funext i
        exact Empty.elim i
      rw [hε]
      exact Defined.eval_iff (M := V) (φ := IsOrdinal.dfn) e
    have hEval (y : V) :
        Semiformula.Evalm V (y :> e) ε (levyOrdinalRecursionFormula step) ↔
          IsOrdinal (e 0) ∧ y = IsOrdinal.transfiniteRecursionValueFn F (e 0) :=
      eval_levyOrdinalRecursionFormula step F ε hF (y :> e)
    rw [hOrd,Semiformula.eval_ex]
    simp only [hEval]
    constructor
    · intro h
      exact ⟨IsOrdinal.transfiniteRecursionValueFn F (e 0),h,rfl⟩
    · rintro ⟨_,h,_⟩
      exact h
  have hGraphUnique : ZFFormulaSingleValued.{u,v} (levyOrdinalRecursionFormula step) := by
    intro V _ _ _ _ e ε y z hy hz
    obtain ⟨F,hF⟩ := uniform_step_function step hUnique hTotal V ε
    have hy' := (eval_levyOrdinalRecursionFormula step F ε hF (y :> e)).mp hy
    have hz' := (eval_levyOrdinalRecursionFormula step F ε hF (z :> e)).mp hz
    exact hy'.2.trans hz'.2.symm
  exact hStep.ordinalRecursionGraph.partialGraph_isDelta_of_domain hDomain hGraphUnique

end IsLevyFormula

end LO.FirstOrder.SetTheory

