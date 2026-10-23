module

public import Foundation.FirstOrder.SetTheory.RecursionDefinitions

@[expose] public section
namespace LO.FirstOrder.SetTheory
namespace IsOrdinal

/-! Fixed recursion formulas with one explicit native parameter. The step
formula has output-first order y, q, r. No model constant is hidden in the
formula, and the totalized recursion value is defined only under its ordinal
guard. -/

def IsRecursionFunctionGraph.parameterDfn (step : Semisentence ℒₛₑₜ 3) :
    Semisentence ℒₛₑₜ 3 := f“q β f.
  !IsFunction.dfn f ∧ !domain.dfn f = β ∧
    ∀ γ ∈ β, ∃ z, !kpair.dfn γ z ∈ f ∧ !step z q (!restrict.dfn f γ)”

def IsTransfiniteRecursionValueOfFunction.parameterDfn (step : Semisentence ℒₛₑₜ 3) :
    Semisentence ℒₛₑₜ 3 := f“q α y.
  ∃ f, !(IsRecursionFunctionGraph.parameterDfn step) q α f ∧ !step y q f”

def SuccLimitRecursionStep.parameterDfn (initial : Semisentence ℒₛₑₜ 2)
    (step : Semisentence ℒₛₑₜ 3) : Semisentence ℒₛₑₜ 3 := f“y q r.
  ((!isEmpty (!domain.dfn r)) ∧ !initial y q) ∨
  (∃ β, !domain.dfn r = !succ.dfn β ∧ !step y q (!value.dfn r β)) ∨
  ((¬ !isEmpty (!domain.dfn r)) ∧
    (∀ β, !domain.dfn r ≠ !succ.dfn β) ∧ y = !sUnion.dfn (!range.dfn r))”

def IsTransfiniteRecursionValue.parameterDfn (step : Semisentence ℒₛₑₜ 3) :
    Semisentence ℒₛₑₜ 3 := f“y q α.
  !IsOrdinal.dfn α ∧
    !(IsTransfiniteRecursionValueOfFunction.parameterDfn step) q α y”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

instance IsRecursionFunctionGraph.parameter_defined
    (F : V → V → V) (step : Semisentence ℒₛₑₜ 3)
    [hF : ℒₛₑₜ-function₂[V] F via step] :
    ℒₛₑₜ-relation₃[V] (fun q β f ↦ IsRecursionFunctionGraph (F q) β f)
      via IsRecursionFunctionGraph.parameterDfn step :=
  ⟨fun v ↦ by
    simp [IsRecursionFunctionGraph.parameterDfn, IsRecursionFunctionGraph, Function.Graph]⟩

instance IsTransfiniteRecursionValueOfFunction.parameter_defined
    (F : V → V → V) (step : Semisentence ℒₛₑₜ 3)
    [hF : ℒₛₑₜ-function₂[V] F via step] :
    ℒₛₑₜ-relation₃[V] (fun q α y ↦ IsTransfiniteRecursionValueOfFunction (F q) α y)
      via IsTransfiniteRecursionValueOfFunction.parameterDfn step :=
  ⟨fun v ↦ by
    simp [IsTransfiniteRecursionValueOfFunction.parameterDfn,
      IsTransfiniteRecursionValueOfFunction, Function.Graph]⟩

instance SuccLimitRecursionStep.parameter_defined
    (a₀ : V → V) (F : V → V → V)
    (initial : Semisentence ℒₛₑₜ 2) (step : Semisentence ℒₛₑₜ 3)
    [hInitial : ℒₛₑₜ-function₁[V] a₀ via initial]
    [hF : ℒₛₑₜ-function₂[V] F via step] :
    ℒₛₑₜ-function₂[V] (fun q r ↦ SuccLimitRecursionStep (a₀ q) (F q) r)
      via SuccLimitRecursionStep.parameterDfn initial step :=
  ⟨fun v ↦ by
    simpa [SuccLimitRecursionStep.parameterDfn, isEmpty_iff_eq_empty] using
      (succLimitRecursionStep_eq_iff (a₀ (v 1)) (F (v 1)) (v 2) (v 0)).symm⟩

variable [V ⊧ₘ* 𝗭𝗙]

instance IsTransfiniteRecursionValue.parameter_defined
    (F : V → V → V) (step : Semisentence ℒₛₑₜ 3)
    [hF : ℒₛₑₜ-function₂[V] F via step] :
    ℒₛₑₜ-relation₃[V] (fun y q α ↦ IsTransfiniteRecursionValue (F q) y α)
      via IsTransfiniteRecursionValue.parameterDfn step := by
  have hFdef : ℒₛₑₜ-function₂[V] F := DefinedFunction.to_definable hF
  refine ⟨fun v ↦ ?_⟩
  have hFormula : (V ⊧/v (IsTransfiniteRecursionValue.parameterDfn step)) ↔
      IsOrdinal (v 2) ∧ IsTransfiniteRecursionValueOfFunction (F (v 1)) (v 2) (v 0) := by
    simp [IsTransfiniteRecursionValue.parameterDfn]
  rw [hFormula]
  exact and_congr_right (fun hα ↦
    isTransfiniteRecursionValueOfFunction_iff_eq_transfiniteRecursionValueFn
      (F (v 1)) (by letI := hFdef; definability) hα)

end IsOrdinal
end LO.FirstOrder.SetTheory
