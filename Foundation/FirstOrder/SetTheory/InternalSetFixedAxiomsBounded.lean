module

public import Foundation.FirstOrder.SetTheory.InternalSetFixedAxioms
public import Foundation.FirstOrder.SetTheory.BoundedSetCodeExpr

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Intrinsically bounded recognition of a fixed finite external family.
Only the fixed family is traversed; the tested native code is arbitrary. -/
def boundedInternalSetSentenceCodeFromList : List (Sentence ℒₛₑₜ) → Semisentence ℒₛₑₜ 1
  | [] => ⊥
  | σ :: S => boundedSetCodeExpr (setFormulaCodeExpr σ) ⋎ boundedInternalSetSentenceCodeFromList S

theorem boundedInternalSetSentenceCodeFromList_membershipBounded (S : List (Sentence ℒₛₑₜ)) :
    IsMembershipBounded (boundedInternalSetSentenceCodeFromList S) := by
  induction S with
  | nil => exact .falsum
  | cons σ S ih => exact .or (boundedSetCodeExpr_membershipBounded _) ih

def boundedInternalSetFixedZFAxiom : Semisentence ℒₛₑₜ 1 :=
  boundedInternalSetSentenceCodeFromList setFixedZFAxioms

def boundedInternalSetFixedZFCAxiom : Semisentence ℒₛₑₜ 1 :=
  boundedInternalSetSentenceCodeFromList setFixedZFCAxioms

theorem boundedInternalSetFixedZFAxiom_membershipBounded :
    IsMembershipBounded boundedInternalSetFixedZFAxiom :=
  boundedInternalSetSentenceCodeFromList_membershipBounded _

theorem boundedInternalSetFixedZFCAxiom_membershipBounded :
    IsMembershipBounded boundedInternalSetFixedZFCAxiom :=
  boundedInternalSetSentenceCodeFromList_membershipBounded _

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

@[simp] theorem eval_boundedInternalSetSentenceCodeFromList_iff
    (S : List (Sentence ℒₛₑₜ)) (e : Fin 1 → V) :
    V ⊧/e (boundedInternalSetSentenceCodeFromList S) ↔
      IsInternalSetSentenceCodeFromList S (e 0) := by
  induction S with
  | nil => simp [boundedInternalSetSentenceCodeFromList,IsInternalSetSentenceCodeFromList]
  | cons σ S ih =>
      simp [-Defined.eval_iff,boundedInternalSetSentenceCodeFromList,
        eval_boundedSetCodeExpr_iff,SetSyntaxQuotation.quoteSetSentence,
        IsInternalSetSentenceCodeFromList,or_and_right,exists_or] at ih ⊢
      exact or_congr Iff.rfl ih

@[simp] theorem eval_boundedInternalSetFixedZFAxiom_iff (e : Fin 1 → V) :
    V ⊧/e boundedInternalSetFixedZFAxiom ↔ IsInternalSetFixedZFAxiom (e 0) :=
  eval_boundedInternalSetSentenceCodeFromList_iff _ e

@[simp] theorem eval_boundedInternalSetFixedZFCAxiom_iff (e : Fin 1 → V) :
    V ⊧/e boundedInternalSetFixedZFCAxiom ↔ IsInternalSetFixedZFCAxiom (e 0) :=
  eval_boundedInternalSetSentenceCodeFromList_iff _ e

instance boundedInternalSetFixedZFAxiom.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetFixedZFAxiom via boundedInternalSetFixedZFAxiom :=
  ⟨eval_boundedInternalSetFixedZFAxiom_iff⟩

instance boundedInternalSetFixedZFCAxiom.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetFixedZFCAxiom via boundedInternalSetFixedZFCAxiom :=
  ⟨eval_boundedInternalSetFixedZFCAxiom_iff⟩

theorem eval_boundedInternalSetFixedZFAxiom_iff_original (e : Fin 1 → V) :
    V ⊧/e boundedInternalSetFixedZFAxiom ↔ V ⊧/e IsInternalSetFixedZFAxiom.dfn := by simp

theorem eval_boundedInternalSetFixedZFCAxiom_iff_original (e : Fin 1 → V) :
    V ⊧/e boundedInternalSetFixedZFCAxiom ↔ V ⊧/e IsInternalSetFixedZFCAxiom.dfn := by simp

end LO.FirstOrder.SetTheory
