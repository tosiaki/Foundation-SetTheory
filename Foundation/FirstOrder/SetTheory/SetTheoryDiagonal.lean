module

public import Foundation.FirstOrder.SetTheory.InternalSetDiagonal
public import Foundation.FirstOrder.SetTheory.SetZFProvabilityOperator
public import Foundation.FirstOrder.SetTheory.SetInaccessibleProvabilityOperator

@[expose] public section
namespace LO.FirstOrder.SetTheory
open ProvabilityAbstraction

/-- Apply a unary predicate to the diagonal code computed from its input.
The two bound variables are passed to the fixed graph in output-first order. -/
def setDiagonalTemplate (ψ : Semisentence ℒₛₑₜ 1) : Semisentence ℒₛₑₜ 1 :=
  f“x. ∃ y, !internalSetDiagonal.dfn y x ∧ !ψ y”

/-- The open template is named by its finite set expression, not by a
closed term or by the sentence-only code-name API. -/
def setDiagonalSentence (ψ : Semisentence ℒₛₑₜ 1) : Sentence ℒₛₑₜ :=
  (setFormulaCodeExpr (setDiagonalTemplate ψ)).applyTo (setDiagonalTemplate ψ)

section Models
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Only the one fixed external template is quoted here. No external
standardness of arbitrary native syntax or proof codes is assumed. -/
theorem models_setDiagonalSentence (ψ : Semisentence ℒₛₑₜ 1) :
    V ⊧ₘ setDiagonalSentence ψ ↔
      V ⊧/![SetSyntaxQuotation.quoteSetSentence (setDiagonalSentence ψ)] ψ := by
  have hDiag : internalSetDiagonal
      (SetSyntaxQuotation.quoteSetSemisentence (V := V) (setDiagonalTemplate ψ)) =
      SetSyntaxQuotation.quoteSetSentence (setDiagonalSentence ψ) :=
    internalSetDiagonal_quoteFormula (setDiagonalTemplate ψ)
  calc
    V ⊧ₘ setDiagonalSentence ψ ↔
        V ⊧/![SetSyntaxQuotation.quoteSetSemisentence (setDiagonalTemplate ψ)]
          (setDiagonalTemplate ψ) := by
      simp only [setDiagonalSentence, SetCodeExpr.models_applyTo, value_setFormulaCodeExpr]
    _ ↔ V ⊧/![internalSetDiagonal
        (SetSyntaxQuotation.quoteSetSemisentence (setDiagonalTemplate ψ))] ψ := by
      simp [setDiagonalTemplate]
    _ ↔ V ⊧/![SetSyntaxQuotation.quoteSetSentence (setDiagonalSentence ψ)] ψ := by
      rw [hDiag]

end Models

/-- The parameter-free diagonal lemma, proved in ZF by completeness from
the same fixed quotation identity in every ZF model. No model-existence
assumption and no Hilbert--Bernays--Loeb condition is required. -/
theorem setDiagonalSentence_spec (ψ : Semisentence ℒₛₑₜ 1) :
    𝗭𝗙 ⊢ setDiagonalSentence ψ ⭤ applyToSetSentenceCode ψ (setDiagonalSentence ψ) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simpa only [Semantics.models_iff, models_applyToSetSentenceCode] using
    models_setDiagonalSentence (V := M) ψ

theorem exists_set_diagonal (ψ : Semisentence ℒₛₑₜ 1) :
    ∃ G : Sentence ℒₛₑₜ, 𝗭𝗙 ⊢ G ⭤ applyToSetSentenceCode ψ G :=
  ⟨setDiagonalSentence ψ, setDiagonalSentence_spec ψ⟩

/-- Any operator obtained from a fixed unary native-code predicate has
an actual Goedel fixed point. D1 is only needed to package the operator;
the diagonal construction itself does not use it, HBL2, or HBL3. -/
theorem setCodeProvabilityOperator_isGodelFixedPoint {T : Theory ℒₛₑₜ}
    (p : Semisentence ℒₛₑₜ 1)
    (hD1 : ∀ {σ : Sentence ℒₛₑₜ}, T ⊢ σ → 𝗭𝗙 ⊢ applyToSetSentenceCode p σ) :
    (setCodeProvabilityOperator p hD1).IsGodelFixedPoint (setDiagonalSentence (∼p)) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simpa [Semantics.models_iff] using models_setDiagonalSentence (V := M) (∼p)

theorem setCodeProvabilityOperator_hasGodelFixedPoint {T : Theory ℒₛₑₜ}
    (p : Semisentence ℒₛₑₜ 1)
    (hD1 : ∀ {σ : Sentence ℒₛₑₜ}, T ⊢ σ → 𝗭𝗙 ⊢ applyToSetSentenceCode p σ) :
    (setCodeProvabilityOperator p hD1).HasGodelFixedPoint :=
  ⟨setDiagonalSentence (∼p), setCodeProvabilityOperator_isGodelFixedPoint p hD1⟩

def setZFGodelSentence : Sentence ℒₛₑₜ := setDiagonalSentence (∼InternalSetZFProvable.dfn)
def setZFCGodelSentence : Sentence ℒₛₑₜ := setDiagonalSentence (∼InternalSetZFCProvable.dfn)
def setZFIGodelSentence : Sentence ℒₛₑₜ := setDiagonalSentence (∼InternalSetZFIProvable.dfn)
def setZFCIGodelSentence : Sentence ℒₛₑₜ := setDiagonalSentence (∼InternalSetZFCIProvable.dfn)

theorem setZFProvabilityOperator_isGodelFixedPoint :
    setZFProvabilityOperator.IsGodelFixedPoint setZFGodelSentence :=
  setCodeProvabilityOperator_isGodelFixedPoint InternalSetZFProvable.dfn setZFProvability_D1

theorem setZFCProvabilityOperator_isGodelFixedPoint :
    setZFCProvabilityOperator.IsGodelFixedPoint setZFCGodelSentence :=
  setCodeProvabilityOperator_isGodelFixedPoint InternalSetZFCProvable.dfn setZFCProvability_D1

theorem setZFIProvabilityOperator_isGodelFixedPoint :
    setZFIProvabilityOperator.IsGodelFixedPoint setZFIGodelSentence :=
  setCodeProvabilityOperator_isGodelFixedPoint InternalSetZFIProvable.dfn setZFIProvability_D1

theorem setZFCIProvabilityOperator_isGodelFixedPoint :
    setZFCIProvabilityOperator.IsGodelFixedPoint setZFCIGodelSentence :=
  setCodeProvabilityOperator_isGodelFixedPoint InternalSetZFCIProvable.dfn setZFCIProvability_D1

theorem setZFProvabilityOperator_hasGodelFixedPoint : setZFProvabilityOperator.HasGodelFixedPoint :=
  ⟨setZFGodelSentence, setZFProvabilityOperator_isGodelFixedPoint⟩

theorem setZFCProvabilityOperator_hasGodelFixedPoint : setZFCProvabilityOperator.HasGodelFixedPoint :=
  ⟨setZFCGodelSentence, setZFCProvabilityOperator_isGodelFixedPoint⟩

theorem setZFIProvabilityOperator_hasGodelFixedPoint : setZFIProvabilityOperator.HasGodelFixedPoint :=
  ⟨setZFIGodelSentence, setZFIProvabilityOperator_isGodelFixedPoint⟩

theorem setZFCIProvabilityOperator_hasGodelFixedPoint : setZFCIProvabilityOperator.HasGodelFixedPoint :=
  ⟨setZFCIGodelSentence, setZFCIProvabilityOperator_isGodelFixedPoint⟩

end LO.FirstOrder.SetTheory
