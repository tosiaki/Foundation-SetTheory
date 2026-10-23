module

public import Foundation.FirstOrder.SetTheory.InternalFiniteAssignments
public import Foundation.FirstOrder.SetTheory.InternalAssignmentQuotation
public import Foundation.FirstOrder.SetTheory.InternalSetSatisfaction
public import Foundation.FirstOrder.SetTheory.SetModelSemantics

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Semantic correctness of term quotation. Native free assignments are
supplied explicitly; an arbitrary external infinite assignment is not
silently assumed to be an internal function graph. -/
theorem internalSetTermValue_quoteTerm {ξ : Type*} {n : ℕ}
    (freeCode : ξ → V) (ε₀ v : V) (e : Fin n → V) (ε : ξ → V)
    (hBound : ∀ i : Fin n, v ‘ ((i : ℕ) : V) = e i)
    (hFree : ∀ x, ε₀ ‘ (freeCode x) = ε x) (t : Semiterm ℒₛₑₜ ξ n) :
    internalSetTermValue ε₀ v
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode t) =
        t.valm V e ε := by
  cases t with
  | bvar i =>
    rw [quoteSetTerm_bvar, internalSetTermValue_bvar]
    exact hBound i
  | fvar x =>
    rw [quoteSetTerm_fvar, internalSetTermValue_fvar]
    exact hFree x
  | func f _ => exact Empty.elim f

theorem internalSetTermValue_quoteAssignment {ξ : Type*} {n : ℕ} {A : V}
    (freeCode : ξ → V) (ε₀ : V) (e : Fin n → V) (ε : ξ → V)
    (he : ∀ i, e i ∈ A) (hFree : ∀ x, ε₀ ‘ (freeCode x) = ε x)
    (t : Semiterm ℒₛₑₜ ξ n) :
    internalSetTermValue ε₀ (quoteInternalAssignment A e)
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode t) =
        t.valm V e ε :=
  internalSetTermValue_quoteTerm freeCode ε₀ _ e ε (quoteInternalAssignment_value e he) hFree t

section RelativizationLaws
omit [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Set relativization changes quantifiers, not atomic evaluations. -/
theorem evalInSet_rel_iff {ξ : Type*} {n k : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (r : (ℒₛₑₜ).Rel k) (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    evalInSet A e ε (.rel r t) ↔ Semiformula.Evalm V e ε (.rel r t) := by
  have hTerm (u : Semiterm ℒₛₑₜ ξ n) :
      (Rew.rewriteMap some u).valm V e (setRelativizedAssignment A ε) = u.valm V e ε := by
    cases u with
    | bvar i => rfl
    | fvar x => rfl
    | func f _ => exact Empty.elim f
  change (standardStructure V).rel r
    (fun i ↦ (Rew.rewriteMap some (t i)).valm V e (setRelativizedAssignment A ε)) ↔ _
  have hVec : (fun i ↦ (Rew.rewriteMap some (t i)).valm V e (setRelativizedAssignment A ε)) =
      (fun i ↦ (t i).valm V e ε) := funext (fun i ↦ hTerm (t i))
  rw [hVec]
  rfl

theorem evalInSet_nrel_iff {ξ : Type*} {n k : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (r : (ℒₛₑₜ).Rel k) (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    evalInSet A e ε (.nrel r t) ↔ Semiformula.Evalm V e ε (.nrel r t) :=
  not_congr (evalInSet_rel_iff A e ε r t)

@[simp] theorem evalInSet_verum_iff {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V) :
    evalInSet A e ε (⊤ : Semiformula ℒₛₑₜ ξ n) ↔ True := Iff.rfl

@[simp] theorem evalInSet_falsum_iff {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V) :
    evalInSet A e ε (⊥ : Semiformula ℒₛₑₜ ξ n) ↔ False := Iff.rfl

theorem evalInSet_and_iff {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (p q : Semiformula ℒₛₑₜ ξ n) :
    evalInSet A e ε (p ⋏ q) ↔ evalInSet A e ε p ∧ evalInSet A e ε q := Iff.rfl

theorem evalInSet_or_iff {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (p q : Semiformula ℒₛₑₜ ξ n) :
    evalInSet A e ε (p ⋎ q) ↔ evalInSet A e ε p ∨ evalInSet A e ε q := Iff.rfl

theorem evalInSet_all_iff {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (p : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalInSet A e ε (∀⁰ p) ↔ ∀ a ∈ A, evalInSet A (a :> e) ε p := by
  change (∀ a : V, ¬ a ∈ A ∨ evalInSet A (a :> e) ε p) ↔ _
  simp only [← imp_iff_not_or]

theorem evalInSet_exs_iff {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (p : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalInSet A e ε (∃⁰ p) ↔ ∃ a ∈ A, evalInSet A (a :> e) ε p := Iff.rfl

end RelativizationLaws


section NativeFormulaCorrectness
variable [V ⊧ₘ* 𝗭𝗙]

/-- On every quoted external formula, uniform native evaluation agrees with
the existing relativized semantics. The native free assignment is explicit;
no coding of arbitrary external infinite functions is assumed. -/
theorem internalSetEval_quoteFormula_iff {ξ : Type*} {X : V}
    (freeCode : ξ → V) (hNames : ∀ x, freeCode x ∈ X)
    (A ε₀ : V) (ε : ξ → V) (hFree : ∀ x, ε₀ ‘ (freeCode x) = ε x)
    {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n) :
    ∀ (e : Fin n → V), (∀ i, e i ∈ A) →
      (InternalSetEval A X ε₀ (quoteInternalAssignment A e)
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
          SetSyntaxQuotation.setRelCode freeCode φ) ↔ evalInSet A e ε φ) := by
  induction φ using Semiformula.rec' with
  | @hverum n =>
    intro e he
    rw [quoteSetFormula_verum, evalInSet_verum_iff]
    exact iff_true_intro (internalSetEval_verum (quoteInternalAssignment_valid e he))
  | @hfalsum n =>
    intro e he
    rw [quoteSetFormula_falsum, evalInSet_falsum_iff]
    exact iff_false_intro (internalSetEval_falsum _ _ _ _)
  | @hrel n k r t =>
    intro e he
    have hv := quoteInternalAssignment_valid e he
    cases r <;>
      rw [quoteSetFormula_rel, internalSetEval_rel hv
        (by simp [SetSyntaxQuotation.setRelCode])
        (IsInternalSetTerm.quoteTerm freeCode hNames (t 0))
        (IsInternalSetTerm.quoteTerm freeCode hNames (t 1)), evalInSet_rel_iff]
    all_goals
      simp only [SetSyntaxQuotation.setRelCode, internalSetAtomicTruth_eq, internalSetAtomicTruth_mem,
        internalSetTermValue_quoteAssignment freeCode ε₀ e ε he hFree]
      rfl
  | @hnrel n k r t =>
    intro e he
    have hv := quoteInternalAssignment_valid e he
    cases r <;>
      rw [quoteSetFormula_nrel, internalSetEval_nrel hv
        (by simp [SetSyntaxQuotation.setRelCode])
        (IsInternalSetTerm.quoteTerm freeCode hNames (t 0))
        (IsInternalSetTerm.quoteTerm freeCode hNames (t 1)), evalInSet_nrel_iff]
    all_goals
      simp only [SetSyntaxQuotation.setRelCode, internalSetAtomicTruth_eq, internalSetAtomicTruth_mem,
        internalSetTermValue_quoteAssignment freeCode ε₀ e ε he hFree]
      rfl
  | @hand n p q ihp ihq =>
    intro e he
    rw [quoteSetFormula_and, internalSetEval_and (quoteInternalAssignment_valid e he)
      (IsInternalSetFormula.quoteFormula freeCode hNames p)
      (IsInternalSetFormula.quoteFormula freeCode hNames q), evalInSet_and_iff]
    exact and_congr (ihp e he) (ihq e he)
  | @hor n p q ihp ihq =>
    intro e he
    rw [quoteSetFormula_or, internalSetEval_or (quoteInternalAssignment_valid e he)
      (IsInternalSetFormula.quoteFormula freeCode hNames p)
      (IsInternalSetFormula.quoteFormula freeCode hNames q), evalInSet_or_iff]
    exact or_congr (ihp e he) (ihq e he)
  | @hall n p ih =>
    intro e he
    rw [quoteSetFormula_all, internalSetEval_all (quoteInternalAssignment_valid e he)
      (IsInternalSetFormula.quoteFormula freeCode hNames p), evalInSet_all_iff]
    apply forall_congr'
    intro a
    apply imp_congr_right
    intro ha
    have hea : ∀ i : Fin (n + 1), (a :> e) i ∈ A := by
      intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ j => exact he j
    simpa only [quoteInternalAssignment_cons] using ih (a :> e) hea
  | @hexs n p ih =>
    intro e he
    rw [quoteSetFormula_exs, internalSetEval_exs (quoteInternalAssignment_valid e he)
      (IsInternalSetFormula.quoteFormula freeCode hNames p), evalInSet_exs_iff]
    apply exists_congr
    intro a
    apply and_congr_right
    intro ha
    have hea : ∀ i : Fin (n + 1), (a :> e) i ∈ A := by
      intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ j => exact he j
    simpa only [quoteInternalAssignment_cons] using ih (a :> e) hea

theorem IsInternalSetSentence.quoteSetSentence (σ : Sentence ℒₛₑₜ) :
    IsInternalSetSentence (SetSyntaxQuotation.quoteSetSentence (V := V) σ) :=
  IsInternalSetFormula.quoteFormula Empty.elim (fun x ↦ nomatch x) σ

theorem internalSetSatisfies_quoteSetSentence_iff (A : V) (σ : Sentence ℒₛₑₜ) :
    internalSetSatisfies A (SetSyntaxQuotation.quoteSetSentence (V := V) σ) ↔
      setModelsSentence A σ := by
  simpa only [internalSetSatisfies, setModelsSentence, SetSyntaxQuotation.quoteSetSentence,
    SetSyntaxQuotation.quoteSetSemisentence, quoteInternalAssignment_empty] using
    internalSetEval_quoteFormula_iff (X := (∅ : V)) Empty.elim (fun x ↦ nomatch x)
      A (∅ : V) Empty.elim (fun x ↦ nomatch x) σ ![] (fun i ↦ Fin.elim0 i)

/-- The uniformly defined native subset agrees with the old fixed-formula
truth subset on every quoted unary formula. -/
theorem mem_internalSetDefinedSubset_quoteFormula_iff {ξ : Type*} {X : V}
    (freeCode : ξ → V) (hNames : ∀ x, freeCode x ∈ X)
    (A ε₀ : V) (ε : ξ → V) (hFree : ∀ x, ε₀ ‘ (freeCode x) = ε x)
    (φ : Semiformula ℒₛₑₜ ξ 1) (z : V) :
    z ∈ internalSetDefinedSubset A X ε₀
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode φ) ↔ z ∈ A ∧ evalInSet A ![z] ε φ := by
  rw [mem_internalSetDefinedSubset]
  apply and_congr_right
  intro hz
  have he : ∀ i : Fin 1, (![z] : Fin 1 → V) i ∈ A := by
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hz
  simpa only [quoteInternalAssignment_cons, quoteInternalAssignment_empty] using
    internalSetEval_quoteFormula_iff freeCode hNames A ε₀ ε hFree φ ![z] he

theorem internalSetDefinedSubset_quoteFormula {ξ : Type*} {X : V}
    (freeCode : ξ → V) (hNames : ∀ x, freeCode x ∈ X)
    (A ε₀ : V) (ε : ξ → V) (hFree : ∀ x, ε₀ ‘ (freeCode x) = ε x)
    (φ : Semiformula ℒₛₑₜ ξ 1) :
    internalSetDefinedSubset A X ε₀
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode φ) = setFormulaTruthSet A A ε φ := by
  ext z
  rw [mem_internalSetDefinedSubset_quoteFormula_iff freeCode hNames A ε₀ ε hFree,
    mem_setFormulaTruthSet]

end NativeFormulaCorrectness

end LO.FirstOrder.SetTheory

