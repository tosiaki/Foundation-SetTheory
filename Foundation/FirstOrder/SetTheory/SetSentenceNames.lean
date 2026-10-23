module

public import Foundation.FirstOrder.SetTheory.SetCodeNames

@[expose] public section
namespace LO.FirstOrder.SetTheory

namespace SetCodeExpr

def list : List SetCodeExpr → SetCodeExpr
  | [] => .empty
  | x :: xs => .pair x (list xs)

def vector {k : ℕ} (v : Fin k → SetCodeExpr) : SetCodeExpr := list (List.ofFn v)

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

@[simp] theorem value_list (xs : List SetCodeExpr) :
    (list xs).value = SetSyntaxQuotation.quoteList (xs.map (value (V := V))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [list, value, List.map_cons,
      SetSyntaxQuotation.quoteList_cons, ih]

@[simp] theorem value_vector {k : ℕ} (v : Fin k → SetCodeExpr) :
    (vector v).value = SetSyntaxQuotation.quoteVector (fun i ↦ (v i).value (V := V)) := by
  simp only [vector, value_list, SetSyntaxQuotation.quoteVector, List.map_ofFn]
  rfl

end SetCodeExpr

/-- A closed construction for the native quotation of a pure set term.
Bound indices are finite ordinals, not new constant symbols. -/
def setTermCodeExpr {n : ℕ} : Semiterm ℒₛₑₜ Empty n → SetCodeExpr
  | .bvar i => .pair (.nat 0) (.nat i.val)
  | .fvar x => Empty.elim x
  | .func f _ => Empty.elim f

def setRelCodeExpr : ∀ k, (ℒₛₑₜ).Rel k → SetCodeExpr
  | _, .eq => .nat 0
  | _, .mem => .nat 1

/-- A model-independent closed construction for each external formula's
native set-tree quotation. This does not enumerate nonstandard formulas. -/
def setFormulaCodeExpr : {n : ℕ} → Semisentence ℒₛₑₜ n → SetCodeExpr
  | _, .rel (arity := k) r v => .pair (.nat 0) (.pair (.nat k)
      (.pair (setRelCodeExpr k r) (.vector (fun i ↦ setTermCodeExpr (v i)))))
  | _, .nrel (arity := k) r v => .pair (.nat 1) (.pair (.nat k)
      (.pair (setRelCodeExpr k r) (.vector (fun i ↦ setTermCodeExpr (v i)))))
  | _, .verum => .pair (.nat 2) .empty
  | _, .falsum => .pair (.nat 3) .empty
  | _, .and φ ψ => .pair (.nat 4) (.pair (setFormulaCodeExpr φ) (setFormulaCodeExpr ψ))
  | _, .or φ ψ => .pair (.nat 5) (.pair (setFormulaCodeExpr φ) (setFormulaCodeExpr ψ))
  | _, .all φ => .pair (.nat 6) (setFormulaCodeExpr φ)
  | _, .exs φ => .pair (.nat 7) (setFormulaCodeExpr φ)

/-- Parameter-free formula naming the quoted code of one external sentence. -/
def setSentenceCodeName (σ : Sentence ℒₛₑₜ) : Semisentence ℒₛₑₜ 1 :=
  (setFormulaCodeExpr σ).name

/-- Formula substitution by a named native quotation, valid in the pure
membership language despite its lack of closed terms. -/
def applyToSetSentenceCode (φ : Semisentence ℒₛₑₜ 1) (σ : Sentence ℒₛₑₜ) : Sentence ℒₛₑₜ :=
  (setFormulaCodeExpr σ).applyTo φ

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

@[simp] theorem value_setTermCodeExpr {n : ℕ} (t : Semiterm ℒₛₑₜ Empty n) :
    (setTermCodeExpr t).value = SetSyntaxQuotation.quoteTerm
      (V := V) SetSyntaxQuotation.setFuncCode Empty.elim t := by
  cases t with
  | bvar i => simp [setTermCodeExpr, SetCodeExpr.value,
      SetSyntaxQuotation.quoteTerm, SetSyntaxQuotation.natCode]
  | fvar x => exact Empty.elim x
  | func f _ => exact Empty.elim f

@[simp] theorem value_setRelCodeExpr {k : ℕ} (r : (ℒₛₑₜ).Rel k) :
    (setRelCodeExpr k r).value = SetSyntaxQuotation.setRelCode (V := V) k r := by
  cases r <;> rfl

@[simp] theorem value_setFormulaCodeExpr {n : ℕ} (φ : Semisentence ℒₛₑₜ n) :
    (setFormulaCodeExpr φ).value = SetSyntaxQuotation.quoteSetSemisentence (V := V) φ := by
  induction φ with
  | rel r v => simp [setFormulaCodeExpr, SetCodeExpr.value,
      SetSyntaxQuotation.quoteSetSemisentence, SetSyntaxQuotation.quoteFormula,
      SetSyntaxQuotation.natCode]
  | nrel r v => simp [setFormulaCodeExpr, SetCodeExpr.value,
      SetSyntaxQuotation.quoteSetSemisentence, SetSyntaxQuotation.quoteFormula,
      SetSyntaxQuotation.natCode]
  | verum => rfl
  | falsum => rfl
  | and φ ψ ihφ ihψ => simp only [setFormulaCodeExpr, SetCodeExpr.value,
      SetCodeExpr.value_nat, ihφ, ihψ, SetSyntaxQuotation.quoteSetSemisentence,
      SetSyntaxQuotation.quoteFormula, SetSyntaxQuotation.natCode]
  | or φ ψ ihφ ihψ => simp only [setFormulaCodeExpr, SetCodeExpr.value,
      SetCodeExpr.value_nat, ihφ, ihψ, SetSyntaxQuotation.quoteSetSemisentence,
      SetSyntaxQuotation.quoteFormula, SetSyntaxQuotation.natCode]
  | all φ ih => simp only [setFormulaCodeExpr, SetCodeExpr.value,
      SetCodeExpr.value_nat, ih, SetSyntaxQuotation.quoteSetSemisentence,
      SetSyntaxQuotation.quoteFormula, SetSyntaxQuotation.natCode]
  | exs φ ih => simp only [setFormulaCodeExpr, SetCodeExpr.value,
      SetCodeExpr.value_nat, ih, SetSyntaxQuotation.quoteSetSemisentence,
      SetSyntaxQuotation.quoteFormula, SetSyntaxQuotation.natCode]

@[simp] theorem eval_setSentenceCodeName (σ : Sentence ℒₛₑₜ) (e : Fin 1 → V) :
    V ⊧/e (setSentenceCodeName σ) ↔ e 0 = SetSyntaxQuotation.quoteSetSentence σ := by
  simp [setSentenceCodeName, SetSyntaxQuotation.quoteSetSentence]

theorem existsUnique_setSentenceCodeName (σ : Sentence ℒₛₑₜ) :
    ∃! x : V, V ⊧/![x] (setSentenceCodeName σ) :=
  (setFormulaCodeExpr σ).existsUnique_name

@[simp] theorem models_applyToSetSentenceCode (φ : Semisentence ℒₛₑₜ 1)
    (σ : Sentence ℒₛₑₜ) :
    V ⊧ₘ applyToSetSentenceCode φ σ ↔
      V ⊧/![SetSyntaxQuotation.quoteSetSentence σ] φ := by
  simp [applyToSetSentenceCode, SetSyntaxQuotation.quoteSetSentence]

end LO.FirstOrder.SetTheory
