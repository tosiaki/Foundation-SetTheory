module

public import Foundation.FirstOrder.SetTheory.SetSyntaxQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Closed finite set constructions can be named by formulas even though
the pure membership language has no closed terms. -/
inductive SetCodeExpr
  | empty : SetCodeExpr
  | succ : SetCodeExpr → SetCodeExpr
  | pair : SetCodeExpr → SetCodeExpr → SetCodeExpr

namespace SetCodeExpr

def nat : ℕ → SetCodeExpr
  | 0 => .empty
  | n + 1 => .succ (nat n)

/-- A parameter-free formula naming the value of the construction. -/
def name : SetCodeExpr → Semisentence ℒₛₑₜ 1
  | .empty => isEmpty
  | .succ a => f“z. ∃ x, !(name a) x ∧ !isSucc z x”
  | .pair a b => f“z. ∃ x y, !(name a) x ∧ !(name b) y ∧ !kpair.dfn z x y”

/-- Apply a unary formula to a formula-named code, without introducing
constant symbols or a model-dependent parameter assignment. -/
def applyTo (a : SetCodeExpr) (φ : Semisentence ℒₛₑₜ 1) : Sentence ℒₛₑₜ :=
  f“∃ z, !(name a) z ∧ !φ z”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def value : SetCodeExpr → V
  | .empty => ∅
  | .succ a => SetTheory.succ (value a)
  | .pair a b => ⟨value a, value b⟩ₖ

@[simp] theorem value_nat (n : ℕ) : (nat n).value = (n : V) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg SetTheory.succ ih

@[simp] theorem eval_name (a : SetCodeExpr) (e : Fin 1 → V) :
    V ⊧/e a.name ↔ e 0 = a.value := by
  induction a generalizing e with
  | empty => simpa [name, value, isEmpty, IsEmpty] using
      (isEmpty_iff_eq_empty (x := e 0))
  | succ a ih => simp [name, value, ih]
  | pair a b ihA ihB => simp [name, value, ihA, ihB]

theorem existsUnique_name (a : SetCodeExpr) : ∃! x : V, V ⊧/![x] a.name := by
  refine ⟨a.value, (eval_name a _).mpr rfl, ?_⟩
  intro x hx
  exact (eval_name a _).mp hx

@[simp] theorem models_applyTo (a : SetCodeExpr) (φ : Semisentence ℒₛₑₜ 1) :
    V ⊧ₘ a.applyTo φ ↔ V ⊧/![a.value] φ := by
  simp [applyTo, models_iff]

end SetCodeExpr
end LO.FirstOrder.SetTheory
