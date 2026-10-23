module
public import Foundation.FirstOrder.SetTheory.Recursion
@[expose] public section
namespace LO.FirstOrder.SetTheory
namespace IsOrdinal

/-! Fixed formulas for recursion certificates and ordinal-guarded values.
The unsupported default of the totalized recursion function is deliberately
not claimed to have a parameter-free definition. -/

def IsRecursionFunctionGraph.dfn (step : Semisentence ℒₛₑₜ 2) :
    Semisentence ℒₛₑₜ 2 := f“β f.
  !IsFunction.dfn f ∧ !domain.dfn f = β ∧
    ∀ γ ∈ β, ∃ z, !kpair.dfn γ z ∈ f ∧ !step z (!restrict.dfn f γ)”
def IsTransfiniteRecursionValueOfFunction.dfn (step : Semisentence ℒₛₑₜ 2) :
    Semisentence ℒₛₑₜ 2 := f“α y.
  ∃ f, !(IsRecursionFunctionGraph.dfn step) α f ∧ !step y f”
def SuccLimitRecursionStep.dfn (initial : Semisentence ℒₛₑₜ 1)
    (step : Semisentence ℒₛₑₜ 2) : Semisentence ℒₛₑₜ 2 := f“y r.
  ((!isEmpty (!domain.dfn r)) ∧ !initial y) ∨
  (∃ β, !domain.dfn r = !succ.dfn β ∧ !step y (!value.dfn r β)) ∨
  ((¬ !isEmpty (!domain.dfn r)) ∧
    (∀ β, !domain.dfn r ≠ !succ.dfn β) ∧ y = !sUnion.dfn (!range.dfn r))”
def IsTransfiniteRecursionValue.dfn (step : Semisentence ℒₛₑₜ 2) :
    Semisentence ℒₛₑₜ 2 := f“y α.
  !IsOrdinal.dfn α ∧ !(IsTransfiniteRecursionValueOfFunction.dfn step) α y”
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]
instance IsRecursionFunctionGraph.defined (F : V → V) (step : Semisentence ℒₛₑₜ 2)
    [hF : ℒₛₑₜ-function₁[V] F via step] :
    ℒₛₑₜ-relation[V] (IsRecursionFunctionGraph F)
      via IsRecursionFunctionGraph.dfn step :=
  ⟨fun v ↦ by simp [IsRecursionFunctionGraph.dfn, IsRecursionFunctionGraph, Function.Graph]⟩
instance IsTransfiniteRecursionValueOfFunction.defined
    (F : V → V) (step : Semisentence ℒₛₑₜ 2)
    [hF : ℒₛₑₜ-function₁[V] F via step] :
    ℒₛₑₜ-relation[V] (IsTransfiniteRecursionValueOfFunction F)
      via IsTransfiniteRecursionValueOfFunction.dfn step :=
  ⟨fun v ↦ by
    simp [IsTransfiniteRecursionValueOfFunction.dfn,
      IsTransfiniteRecursionValueOfFunction, Function.Graph]⟩
instance SuccLimitRecursionStep.defined (a₀ : V) (F : V → V)
    (initial : Semisentence ℒₛₑₜ 1) (step : Semisentence ℒₛₑₜ 2)
    [hInitial : ℒₛₑₜ-function₀[V] a₀ via initial]
    [hF : ℒₛₑₜ-function₁[V] F via step] :
    ℒₛₑₜ-function₁[V] (SuccLimitRecursionStep a₀ F)
      via SuccLimitRecursionStep.dfn initial step :=
  ⟨fun v ↦ by
    simpa [SuccLimitRecursionStep.dfn, isEmpty_iff_eq_empty] using
      (succLimitRecursionStep_eq_iff a₀ F (v 1) (v 0)).symm⟩
def IsTransfiniteRecursionValue (F : V → V) (y α : V) : Prop :=
  IsOrdinal α ∧ y = transfiniteRecursionValueFn F α
variable [V ⊧ₘ* 𝗭𝗙]
instance IsTransfiniteRecursionValue.defined
    (F : V → V) (step : Semisentence ℒₛₑₜ 2)
    [hF : ℒₛₑₜ-function₁[V] F via step] :
    ℒₛₑₜ-relation[V] (IsTransfiniteRecursionValue F)
      via IsTransfiniteRecursionValue.dfn step := by
  have hFdef : ℒₛₑₜ-function₁[V] F := DefinedFunction.to_definable hF
  refine ⟨fun v ↦ ?_⟩
  have hFormula : (V ⊧/v (IsTransfiniteRecursionValue.dfn step)) ↔
      IsOrdinal (v 1) ∧ IsTransfiniteRecursionValueOfFunction F (v 1) (v 0) := by
    simp [IsTransfiniteRecursionValue.dfn]
  rw [hFormula]
  exact and_congr_right (fun hα ↦
    isTransfiniteRecursionValueOfFunction_iff_eq_transfiniteRecursionValueFn F hFdef hα)
end IsOrdinal
end LO.FirstOrder.SetTheory
