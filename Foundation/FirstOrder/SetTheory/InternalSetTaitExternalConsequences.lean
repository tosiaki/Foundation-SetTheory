module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitProofQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

private theorem quoteClosedTerm_emb {ξ : Type*} (freeCode : ξ → V) {n : ℕ}
    (t : ClosedSemiterm ℒₛₑₜ n) :
    SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode (Rew.emb t) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode (Empty.elim : Empty → V) t := by
  cases t with
  | bvar i => rfl
  | fvar x => exact Empty.elim x
  | func f _ => exact Empty.elim f

private theorem quoteSemisentence_emb {ξ : Type*} (freeCode : ξ → V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ n) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode (Rewriting.emb φ) =
      SetSyntaxQuotation.quoteSetSemisentence (V := V) φ := by
  unfold SetSyntaxQuotation.quoteSetSemisentence
  induction φ with
  | rel r v =>
    cases r <;> simp only [Semiformula.coe_rel, quoteSetFormula_rel, quoteClosedTerm_emb]
  | nrel r v =>
    cases r <;> simp only [Semiformula.coe_nrel, quoteSetFormula_nrel, quoteClosedTerm_emb]
  | verum => rfl
  | falsum => rfl
  | and φ ψ ihφ ihψ =>
    change internalSetAnd _ _ = internalSetAnd _ _
    exact congrArg₂ internalSetAnd ihφ ihψ
  | or φ ψ ihφ ihψ =>
    change internalSetOr _ _ = internalSetOr _ _
    exact congrArg₂ internalSetOr ihφ ihψ
  | all φ ih =>
    change SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode (Rew.emb ▹ (∀⁰ φ)) = internalSetAll _
    rw [Rewriting.app_all, Rew.q_emb]
    exact congrArg internalSetAll ih
  | exs φ ih =>
    change SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode (Rew.emb ▹ (∃⁰ φ)) = internalSetExs _
    rw [Rewriting.app_exs, Rew.q_emb]
    exact congrArg internalSetExs ih

/-- Embedding a closed sentence among syntactic formulas introduces no
free-name leaves, so both existing quotation conventions agree literally. -/
@[simp] theorem SetSyntaxQuotation.quoteFormula_coe_sentence (σ : Sentence ℒₛₑₜ) :
    quoteFormula setFuncCode setRelCode (natCode (V := V)) (σ : SyntacticFormula ℒₛₑₜ) =
      quoteSetSentence (V := V) σ :=
  quoteSemisentence_emb natCode σ

private theorem sentenceCodes_toSchema {S : Theory ℒₛₑₜ} {T : V}
    (hCodes : ∀ σ ∈ S, SetSyntaxQuotation.quoteSetSentence (V := V) σ ∈ T) :
    ∀ φ ∈ (S : Schema ℒₛₑₜ),
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (SetSyntaxQuotation.natCode (V := V)) φ ∈ T := by
  intro φ hφ
  obtain ⟨σ, hσ, rfl⟩ := hφ
  simpa only [SetSyntaxQuotation.quoteFormula_coe_sentence] using hCodes σ hσ

variable [V ⊧ₘ* 𝗭𝗙]

/-- External sentence proofs yield native finite Tait proofs when every
external axiom has its quoted code in the supplied native axiom set.
This is a conditional quotation theorem, not an internal D1 assertion. -/
theorem internalSetTaitProvable_quoteSentence_of_provable {S : Theory ℒₛₑₜ} {T : V}
    (hCodes : ∀ σ ∈ S, SetSyntaxQuotation.quoteSetSentence (V := V) σ ∈ T)
    {σ : Sentence ℒₛₑₜ} (hσ : S ⊢ σ) :
    InternalSetTaitProvable T ({SetSyntaxQuotation.quoteSetSentence (V := V) σ} : V) := by
  have hSchema : (S : Schema ℒₛₑₜ) ⊢ (σ : SyntacticFormula ℒₛₑₜ) := provable_def.mp hσ
  obtain ⟨d⟩ := provable_iff_derivable2.mp hSchema
  have hNative := internalSetTaitProvable_of_derivation2 (sentenceCodes_toSchema hCodes) d
  have hQuote : quoteInternalSetSequent (V := V) {(σ : SyntacticFormula ℒₛₑₜ)} =
      ({SetSyntaxQuotation.quoteSetSentence (V := V) σ} : V) := by
    simpa only [SetSyntaxQuotation.quoteFormula_coe_sentence,
      quoteInternalSetSequent_empty, insert_empty_eq] using
      quoteInternalSetSequent_insert (V := V) (σ : SyntacticFormula ℒₛₑₜ) ∅
  simpa only [hQuote] using hNative

/-- Native Tait consistency implies external syntactic consistency under
the explicit axiom-code inclusion. No identification with a native ZF
recognizer, arithmetized consistency sentence, or provability operator is
implicit in this implication. -/
theorem consistent_of_internalSetTaitConsistent {S : Theory ℒₛₑₜ} {T : V}
    (hCodes : ∀ σ ∈ S, SetSyntaxQuotation.quoteSetSentence (V := V) σ ∈ T)
    (hCon : InternalSetTaitConsistent T) : Entailment.Consistent S := by
  apply Entailment.not_inconsistent_iff_consistent.mp
  intro hBad
  obtain ⟨d⟩ := Tait.inconsistent_iff_provable.mp (Theory.inconsistent_iff.mp hBad)
  have hNative := internalSetTaitProvable_of_derivation2 (sentenceCodes_toSchema hCodes)
    (Derivation.toDerivation2 (S : Schema ℒₛₑₜ) d)
  apply hCon
  simpa only [List.toFinset_nil, quoteInternalSetSequent_empty] using hNative

end LO.FirstOrder.SetTheory
