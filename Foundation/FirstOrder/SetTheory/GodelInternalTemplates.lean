module

public import Foundation.FirstOrder.SetTheory.GodelExpression
public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionGrammar
public import Foundation.FirstOrder.SetTheory.InternalAssignmentQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Instantiate a fixed external ten-operation template by arbitrary
native expression codes. Its arguments may have internally nonstandard
depth and arity; they are not decoded into external syntax. -/
noncomputable def GodelExpr.internalCode {ι : Type*} :
    GodelExpr ι → (ι → V) → V
  | .var i,c => c i
  | .doubleton E F,c => internalGodelBinary 0 (E.internalCode c) (F.internalCode c)
  | .prod E F,c => internalGodelBinary 1 (E.internalCode c) (F.internalCode c)
  | .membershipRestriction E F,c => internalGodelBinary 2 (E.internalCode c) (F.internalCode c)
  | .diff E F,c => internalGodelBinary 3 (E.internalCode c) (F.internalCode c)
  | .inter E F,c => internalGodelBinary 4 (E.internalCode c) (F.internalCode c)
  | .sUnion E,c => internalGodelUnary 0 (E.internalCode c)
  | .domain E,c => internalGodelUnary 1 (E.internalCode c)
  | .inverse E,c => internalGodelUnary 2 (E.internalCode c)
  | .tripleCycle E,c => internalGodelUnary 3 (E.internalCode c)
  | .tripleSwap E,c => internalGodelUnary 4 (E.internalCode c)

/-- Fixed templates preserve definability of a family of native code
arguments. Only the finitely many arguments used by the template matter. -/
theorem GodelExpr.internalCode_function_definable {ι : Type*} {k : ℕ}
    (E : GodelExpr ι) (f : ι → (Fin k → V) → V)
    (hf : ∀ i, Language.DefinableFunction ℒₛₑₜ (f i)) :
    Language.DefinableFunction ℒₛₑₜ (fun x ↦ E.internalCode (fun i ↦ f i x)) := by
  induction E with
  | var i => exact hf i
  | doubleton E F hE hF =>
    exact Language.DefinableFunction₃.comp (F := internalGodelBinary)
      (Language.DefinableFunction.const 0) hE hF
  | prod E F hE hF =>
    exact Language.DefinableFunction₃.comp (F := internalGodelBinary)
      (Language.DefinableFunction.const 1) hE hF
  | membershipRestriction E F hE hF =>
    exact Language.DefinableFunction₃.comp (F := internalGodelBinary)
      (Language.DefinableFunction.const 2) hE hF
  | diff E F hE hF =>
    exact Language.DefinableFunction₃.comp (F := internalGodelBinary)
      (Language.DefinableFunction.const 3) hE hF
  | inter E F hE hF =>
    exact Language.DefinableFunction₃.comp (F := internalGodelBinary)
      (Language.DefinableFunction.const 4) hE hF
  | sUnion E hE =>
    exact Language.DefinableFunction₂.comp (F := internalGodelUnary)
      (Language.DefinableFunction.const 0) hE
  | domain E hE =>
    exact Language.DefinableFunction₂.comp (F := internalGodelUnary)
      (Language.DefinableFunction.const 1) hE
  | inverse E hE =>
    exact Language.DefinableFunction₂.comp (F := internalGodelUnary)
      (Language.DefinableFunction.const 2) hE
  | tripleCycle E hE =>
    exact Language.DefinableFunction₂.comp (F := internalGodelUnary)
      (Language.DefinableFunction.const 3) hE
  | tripleSwap E hE =>
    exact Language.DefinableFunction₂.comp (F := internalGodelUnary)
      (Language.DefinableFunction.const 4) hE


theorem GodelExpr.internalCode_definable {ι : Type*} (E : GodelExpr ι)
    (f : ι → V → V) (hf : ∀ i, ℒₛₑₜ-function₁[V] (f i)) :
    ℒₛₑₜ-function₁[V] (fun x ↦ E.internalCode (fun i ↦ f i x)) :=
  E.internalCode_function_definable (fun i e ↦ f i (e 0)) hf

/-- Every fixed operation template preserves first-order definability
of its inputs. This is ordinary class-function definability, distinct
from the stronger literal bounded substitution certificates. -/
theorem GodelExpr.eval_function_definable {ι : Type*} {k : ℕ}
    (E : GodelExpr ι) (f : ι → (Fin k → V) → V)
    (hf : ∀ i, Language.DefinableFunction ℒₛₑₜ (f i)) :
    Language.DefinableFunction ℒₛₑₜ (fun x ↦ E.eval (fun i ↦ f i x)) := by
  induction E with
  | var i => exact hf i
  | doubleton E F hE hF => exact Language.DefinableFunction₂.comp (L := ℒₛₑₜ) (M := V) (k := k) (F := LO.FirstOrder.SetTheory.doubleton) hE hF
  | prod E F hE hF => exact Language.DefinableFunction₂.comp (L := ℒₛₑₜ) (M := V) (k := k) (F := LO.FirstOrder.SetTheory.prod) hE hF
  | membershipRestriction E F hE hF =>
    exact Language.DefinableFunction₂.comp (L := ℒₛₑₜ) (M := V) (k := k) (F := LO.FirstOrder.SetTheory.membershipRestriction) hE hF
  | diff E F hE hF => exact Language.DefinableFunction₂.comp (L := ℒₛₑₜ) (M := V) (k := k) (F := LO.FirstOrder.SetTheory.sdiff) hE hF
  | inter E F hE hF => exact Language.DefinableFunction₂.comp (L := ℒₛₑₜ) (M := V) (k := k) (F := LO.FirstOrder.SetTheory.inter) hE hF
  | sUnion E hE => exact Language.DefinableFunction₁.comp (L := ℒₛₑₜ) (M := V) (k := k) (F := LO.FirstOrder.SetTheory.sUnion) hE
  | domain E hE => exact Language.DefinableFunction₁.comp (L := ℒₛₑₜ) (M := V) (k := k) (F := LO.FirstOrder.SetTheory.domain) hE
  | inverse E hE => exact Language.DefinableFunction₁.comp (L := ℒₛₑₜ) (M := V) (k := k) (F := LO.FirstOrder.SetTheory.inverse) hE
  | tripleCycle E hE => exact Language.DefinableFunction₁.comp (L := ℒₛₑₜ) (M := V) (k := k) (F := LO.FirstOrder.SetTheory.tripleCycle) hE
  | tripleSwap E hE => exact Language.DefinableFunction₁.comp (L := ℒₛₑₜ) (M := V) (k := k) (F := LO.FirstOrder.SetTheory.tripleSwap) hE


theorem GodelExpr.eval_definable {ι : Type*} (E : GodelExpr ι)
    (f : ι → V → V) (hf : ∀ i, ℒₛₑₜ-function₁[V] (f i)) :
    ℒₛₑₜ-function₁[V] (fun x ↦ E.eval (fun i ↦ f i x)) :=
  E.eval_function_definable (fun i e ↦ f i (e 0)) hf

variable [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem opcode_mem_five (i : Fin 5) : ((i : ℕ) : V) ∈ (5 : V) :=
  (mem_natCast_iff_exists_fin 5 _).mpr ⟨i,rfl⟩

theorem GodelExpr.internalCode_valid {ι : Type*} (E : GodelExpr ι)
    {n : V} (c : ι → V) (hc : ∀ i, IsInternalGodelExpression n (c i)) :
    IsInternalGodelExpression n (E.internalCode c) := by
  induction E with
  | var i => exact hc i
  | doubleton E F hE hF =>
    exact isInternalGodelExpression_binary_iff.mpr ⟨opcode_mem_five 0,hE,hF⟩
  | prod E F hE hF =>
    exact isInternalGodelExpression_binary_iff.mpr ⟨opcode_mem_five 1,hE,hF⟩
  | membershipRestriction E F hE hF =>
    exact isInternalGodelExpression_binary_iff.mpr ⟨opcode_mem_five 2,hE,hF⟩
  | diff E F hE hF =>
    exact isInternalGodelExpression_binary_iff.mpr ⟨opcode_mem_five 3,hE,hF⟩
  | inter E F hE hF =>
    exact isInternalGodelExpression_binary_iff.mpr ⟨opcode_mem_five 4,hE,hF⟩
  | sUnion E hE =>
    exact isInternalGodelExpression_unary_iff.mpr ⟨opcode_mem_five 0,hE⟩
  | domain E hE =>
    exact isInternalGodelExpression_unary_iff.mpr ⟨opcode_mem_five 1,hE⟩
  | inverse E hE =>
    exact isInternalGodelExpression_unary_iff.mpr ⟨opcode_mem_five 2,hE⟩
  | tripleCycle E hE =>
    exact isInternalGodelExpression_unary_iff.mpr ⟨opcode_mem_five 3,hE⟩
  | tripleSwap E hE =>
    exact isInternalGodelExpression_unary_iff.mpr ⟨opcode_mem_five 4,hE⟩

/-- Exact native evaluation of an instantiated template, for arbitrary
raw environments and arbitrary native argument codes. -/
theorem GodelExpr.eval_internalCode {ι : Type*} (E : GodelExpr ι)
    (c : ι → V) (e : V) :
    internalGodelEval e (E.internalCode c) =
      E.eval (fun i ↦ internalGodelEval e (c i)) := by
  induction E <;> simp_all only [internalCode,GodelExpr.eval,
    internalGodelEval_binary,internalGodelEval_unary,
    internalGodelBinaryValue_zero,internalGodelBinaryValue_one,
    internalGodelBinaryValue_two,internalGodelBinaryValue_three,internalGodelBinaryValue_four,
    internalGodelUnaryValue_zero,internalGodelUnaryValue_one,
    internalGodelUnaryValue_two,internalGodelUnaryValue_three,internalGodelUnaryValue_four]

end LO.FirstOrder.SetTheory
