module

public import Foundation.FirstOrder.SetTheory.InternalSetCodeNameGrammar
public import Foundation.FirstOrder.SetTheory.InternalSetDiagonal
public import Foundation.FirstOrder.SetTheory.InternalSetClosedGraphCallSemantics

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Apply two closed unary native codes using exactly the graph-call
wrappers of the existing named-application notation. -/
def internalSetApply.dfn : Semisentence ℒₛₑₜ 3 := f“y a p.
  !internalSetExs.dfn y (!internalSetAnd.dfn
    (!(internalSetClosedGraphCall.dfn (n := 1) (m := 1) ![0]) a)
    (!(internalSetClosedGraphCall.dfn (n := 1) (m := 1) ![0]) p))”

/-- A fixed unary predicate applied to the native formula-name of its
input. The input need not be an external quotation or a standard code. -/
def internalSetNamedApply.dfn (ψ : Semisentence ℒₛₑₜ 1) : Semisentence ℒₛₑₜ 2 := f“y p.
  !internalSetApply.dfn y (!internalSetCodeName.dfn p)
    (!((setFormulaCodeExpr ψ).name))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def internalSetApply (a p : V) : V :=
  internalSetExs (internalSetAnd
    (internalSetClosedGraphCall (n := 1) (m := 1) ![0] a)
    (internalSetClosedGraphCall (n := 1) (m := 1) ![0] p))

instance internalSetApply.defined :
    ℒₛₑₜ-function₂[V] internalSetApply via internalSetApply.dfn :=
  ⟨fun v ↦ by simp [internalSetApply.dfn, internalSetApply]⟩

instance internalSetApply.definable : ℒₛₑₜ-function₂[V] internalSetApply :=
  internalSetApply.defined.to_definable

noncomputable def internalSetNamedApply (ψ : Semisentence ℒₛₑₜ 1) (p : V) : V :=
  internalSetApply (internalSetCodeName p) (SetSyntaxQuotation.quoteSetSemisentence ψ)

instance internalSetNamedApply.defined (ψ : Semisentence ℒₛₑₜ 1) :
    ℒₛₑₜ-function₁[V] (internalSetNamedApply ψ) via internalSetNamedApply.dfn ψ :=
  ⟨fun v ↦ by simp [internalSetNamedApply.dfn, internalSetNamedApply]⟩

instance internalSetNamedApply.definable (ψ : Semisentence ℒₛₑₜ 1) :
    ℒₛₑₜ-function₁[V] (internalSetNamedApply ψ) :=
  (internalSetNamedApply.defined ψ).to_definable

theorem internalSetApply_sentence {a p : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) :
    IsInternalSetSentence (internalSetApply a p) := by
  apply isInternalSetFormula_exs_iff.mpr
  exact ⟨ofNat_mem_ω 0,
    isInternalSetFormula_and_iff.mpr ⟨ha.closedGraphCall ![0], hp.closedGraphCall ![0]⟩⟩

/-- Grammar, unlike denotation, is valid even on malformed raw inputs. -/
theorem internalSetNamedApply_sentence (ψ : Semisentence ℒₛₑₜ 1) (p : V) :
    IsInternalSetSentence (internalSetNamedApply ψ p) :=
  internalSetApply_sentence (internalSetCodeName_formula p)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) ψ)

theorem internalSetApply_quote (a : SetCodeExpr) (φ : Semisentence ℒₛₑₜ 1) :
    internalSetApply (SetSyntaxQuotation.quoteSetSemisentence (V := V) a.name)
      (SetSyntaxQuotation.quoteSetSemisentence φ) =
        SetSyntaxQuotation.quoteSetSentence (a.applyTo φ) := by
  unfold internalSetApply
  rw [internalSetClosedGraphCall_quote, internalSetClosedGraphCall_quote]
  rfl

theorem internalSetNamedApply_quoteSentence (ψ : Semisentence ℒₛₑₜ 1)
    (σ : Sentence ℒₛₑₜ) :
    internalSetNamedApply ψ (SetSyntaxQuotation.quoteSetSentence (V := V) σ) =
      SetSyntaxQuotation.quoteSetSentence (applyToSetSentenceCode ψ σ) := by
  unfold internalSetNamedApply SetSyntaxQuotation.quoteSetSentence
  rw [internalSetCodeName_quoteFormula]
  exact internalSetApply_quote (setFormulaCodeExpr σ) ψ

/-- The previous diagonal operation is this generic application with
its own input as the body. Its existing fixed formula is unchanged. -/
theorem internalSetDiagonal_eq_apply (p : V) :
    internalSetDiagonal p = internalSetApply (internalSetCodeName p) p := rfl

private theorem unary_call {A p z : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) (hz : z ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z])
      (internalSetClosedGraphCall (n := 1) (m := 1) ![0] p) ↔
        InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) p := by
  have he : ∀ i : Fin 1, (![z] : Fin 1 → V) i ∈ A := by
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hz
  have hTuple : (fun i : Fin 1 ↦ (![z] : Fin 1 → V) ((![0] : Fin 1 → Fin 1) i)) = ![z] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  simpa only [hTuple] using internalSetEval_closedGraphCall_quoteAssignment ![0] hp ![z] he

/-- Evaluation of native named application, with both unary formula codes
arbitrary. No external syntax induction or standardness is used. -/
theorem internalSetSatisfies_apply {A a p : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) :
    internalSetSatisfies A (internalSetApply a p) ↔
      ∃ z ∈ A, InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) a ∧
        InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) p := by
  unfold internalSetSatisfies internalSetApply
  rw [internalSetEval_exs (IsInternalAssignment.empty A)
    (isInternalSetFormula_and_iff.mpr ⟨ha.closedGraphCall ![0], hp.closedGraphCall ![0]⟩)]
  apply exists_congr
  intro z
  apply and_congr_right
  intro hz
  have he : ∀ i : Fin 1, (![z] : Fin 1 → V) i ∈ A := by
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hz
  have hPrepend : assignmentPrepend A (0 : V) z (∅ : V) =
      quoteInternalAssignment A ![z] := by
    simp only [quoteInternalAssignment_cons, quoteInternalAssignment_empty, cast_zero_def]
  rw [hPrepend, internalSetEval_and (quoteInternalAssignment_valid ![z] he)
    (ha.closedGraphCall ![0]) (hp.closedGraphCall ![0]), unary_call ha hz, unary_call hp hz]

end LO.FirstOrder.SetTheory

