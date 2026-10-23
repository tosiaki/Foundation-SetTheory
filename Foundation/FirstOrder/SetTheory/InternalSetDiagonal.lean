module

public import Foundation.FirstOrder.SetTheory.InternalSetCodeName

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A fixed native diagonal operation. The graph-call wrappers are the
literal wrappers inserted by formula notation, not merely semantically
equivalent bound renamings. -/
def internalSetDiagonal.dfn : Semisentence ℒₛₑₜ 2 := f“y p.
  !internalSetExs.dfn y (!internalSetAnd.dfn
    (!(internalSetClosedGraphCall.dfn (n := 1) (m := 1) ![0]) (!internalSetCodeName.dfn p))
    (!(internalSetClosedGraphCall.dfn (n := 1) (m := 1) ![0]) p))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Given a unary formula code p, build the code of that formula applied
to the formula-name of p. This is total even on malformed native inputs. -/
noncomputable def internalSetDiagonal (p : V) : V :=
  internalSetExs (internalSetAnd
    (internalSetClosedGraphCall (n := 1) (m := 1) ![0] (internalSetCodeName p))
    (internalSetClosedGraphCall (n := 1) (m := 1) ![0] p))

instance internalSetDiagonal.defined :
    ℒₛₑₜ-function₁[V] internalSetDiagonal via internalSetDiagonal.dfn :=
  ⟨fun v ↦ by simp [internalSetDiagonal.dfn, internalSetDiagonal]⟩

instance internalSetDiagonal.definable :
    ℒₛₑₜ-function₁[V] internalSetDiagonal := internalSetDiagonal.defined.to_definable

/-- Literal quotation compatibility for each fixed external unary
formula. No decoding of arbitrary native formula codes is assumed. -/
theorem internalSetDiagonal_quoteFormula (φ : Semisentence ℒₛₑₜ 1) :
    internalSetDiagonal (SetSyntaxQuotation.quoteSetSemisentence (V := V) φ) =
      SetSyntaxQuotation.quoteSetSentence ((setFormulaCodeExpr φ).applyTo φ) := by
  unfold internalSetDiagonal
  rw [internalSetCodeName_quoteFormula, internalSetClosedGraphCall_quote,
    internalSetClosedGraphCall_quote]
  rfl

end LO.FirstOrder.SetTheory
