module

public import Foundation.FirstOrder.SetTheory.SetSentenceNames
public import Foundation.FirstOrder.SetTheory.InaccessibleExtension
public import Foundation.FirstOrder.Incompleteness.ProvabilityAbstraction.ProvabilityOperator

@[expose] public section
namespace LO.FirstOrder.SetTheory
open ProvabilityAbstraction

/-- A unary set-language predicate, applied to parameter-free names of
native sentence codes, supplies an operator when D1 is actually proved.
Neither D1 nor the remaining derivability conditions are inferred merely
from definability of the predicate. -/
def setCodeProvabilityOperator {T₀ T : Theory ℒₛₑₜ} (p : Semisentence ℒₛₑₜ 1)
    (hD1 : ∀ {σ : Sentence ℒₛₑₜ}, T ⊢ σ → T₀ ⊢ applyToSetSentenceCode p σ) :
    ProvabilityOperator T₀ T where
  prov := applyToSetSentenceCode p
  bew_def := hD1

@[simp] theorem setCodeProvabilityOperator_apply {T₀ T : Theory ℒₛₑₜ}
    (p : Semisentence ℒₛₑₜ 1)
    (hD1 : ∀ {σ : Sentence ℒₛₑₜ}, T ⊢ σ → T₀ ⊢ applyToSetSentenceCode p σ)
    (σ : Sentence ℒₛₑₜ) :
    setCodeProvabilityOperator p hD1 σ = applyToSetSentenceCode p σ := rfl

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

@[simp] theorem models_setCodeProvabilityOperator {T₀ T : Theory ℒₛₑₜ}
    (p : Semisentence ℒₛₑₜ 1)
    (hD1 : ∀ {σ : Sentence ℒₛₑₜ}, T ⊢ σ → T₀ ⊢ applyToSetSentenceCode p σ)
    (σ : Sentence ℒₛₑₜ) :
    V ⊧ₘ setCodeProvabilityOperator p hD1 σ ↔
      V ⊧/![SetSyntaxQuotation.quoteSetSentence σ] p :=
  models_applyToSetSentenceCode p σ

@[simp] theorem models_setCodeProvabilityOperator_con {T₀ T : Theory ℒₛₑₜ}
    (p : Semisentence ℒₛₑₜ 1)
    (hD1 : ∀ {σ : Sentence ℒₛₑₜ}, T ⊢ σ → T₀ ⊢ applyToSetSentenceCode p σ) :
    V ⊧ₘ (setCodeProvabilityOperator p hD1).con ↔
      ¬ V ⊧/![SetSyntaxQuotation.quoteSetSentence (⊥ : Sentence ℒₛₑₜ)] p := by
  simp [ProvabilityOperator.con]

omit [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] in
/-- The desired ZF obstruction once the concrete native provability
operator, its fixed point, and the formalized Con(ZF) proof are supplied.
The sentence cZF is an explicit argument, not an alias for external
Entailment.Consistent; this theorem does not construct those missing data. -/
theorem zf_inaccessible_relative_consistency_obstruction
    (B : ProvabilityOperator ZermeloFraenkelInaccessible ZermeloFraenkelInaccessible)
    [B.HBL] [Entailment.Consistent ZermeloFraenkelInaccessible]
    (hFix : B.HasGodelFixedPoint) {cZF : Sentence ℒₛₑₜ}
    (hReflection : ZermeloFraenkelInaccessible ⊢ cZF) : 𝗭𝗙 ⊬ cZF ➝ B.con :=
  B.relative_consistency_obstruction hFix hReflection

omit [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] in
/-- The analogous conditional ZFC obstruction. All proof-coding and
reflection obligations remain visible in its premises. -/
theorem zfc_inaccessible_relative_consistency_obstruction
    (B : ProvabilityOperator ZermeloFraenkelChoiceInaccessible
      ZermeloFraenkelChoiceInaccessible)
    [B.HBL] [Entailment.Consistent ZermeloFraenkelChoiceInaccessible]
    (hFix : B.HasGodelFixedPoint) {cZFC : Sentence ℒₛₑₜ}
    (hReflection : ZermeloFraenkelChoiceInaccessible ⊢ cZFC) : 𝗭𝗙𝗖 ⊬ cZFC ➝ B.con :=
  B.relative_consistency_obstruction hFix hReflection

end LO.FirstOrder.SetTheory
