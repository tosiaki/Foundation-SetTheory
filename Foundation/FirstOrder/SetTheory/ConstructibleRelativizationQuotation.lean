module

public import Foundation.FirstOrder.SetTheory.ConstructibleFormulaInterpretation
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaRelativization
public import Foundation.FirstOrder.SetTheory.InternalSetGuardQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Native relativization is exactly the quotation of the external translation,
including its guards under arbitrarily many nested binders. -/
theorem internalSetRelativize_quoteSetSemisentence (g : Semisentence ℒₛₑₜ 1)
    {n : ℕ} (φ : Semisentence ℒₛₑₜ n) :
    internalSetRelativize (quoteSetSemisentence (V := V) g) (quoteSetSemisentence φ) =
      quoteSetSemisentence (relativizeToPredicate g φ) := by
  induction φ with
  | verum => exact internalSetRelativize_verum _
  | falsum => exact internalSetRelativize_falsum _
  | rel r v => cases r <;> simp only [relativizeToPredicate, quoteSetSemisentence,
      quoteSetFormula_rel, internalSetRelativize_rel]
  | nrel r v => cases r <;> simp only [relativizeToPredicate, quoteSetSemisentence,
      quoteSetFormula_nrel, internalSetRelativize_nrel]
  | and a b ha hb =>
    exact (internalSetRelativize_and _ _ _).trans (congrArg₂ internalSetAnd ha hb)
  | or a b ha hb =>
    exact (internalSetRelativize_or _ _ _).trans (congrArg₂ internalSetOr ha hb)
  | all a ha =>
    refine (internalSetRelativize_all _ _).trans (congrArg internalSetAll (congrArg₂ internalSetOr ?_ ha))
    exact (congrArg internalSetNeg (quoteSetSemisentence_unaryGuard g _).symm).trans
      (internalSetNeg_quoteFormula Empty.elim _)
  | exs a ha =>
    exact (internalSetRelativize_exs _ _).trans (congrArg internalSetExs
      (congrArg₂ internalSetAnd (quoteSetSemisentence_unaryGuard g _).symm ha))

/-- Each externally proved ZFC sentence gives a native ZF proof of the native
L-translation of its code. This does not assert that all native proofs are quotations. -/
theorem internalSetZFProvable_relativize_quote_of_zfc_provable {σ : Sentence ℒₛₑₜ} (h : 𝗭𝗙𝗖 ⊢ σ) :
    InternalSetZFProvable (internalSetRelativize (quoteSetSemisentence (V := V) isConstructibleFormula)
      (quoteSetSentence σ)) := by
  unfold quoteSetSentence
  rw [internalSetRelativize_quoteSetSemisentence]
  exact nativeZFProvable_constructibleRelativization h

/-- The specific extra native axiom of ZFC has a ZF-provable L-translation. -/
theorem internalSetZFProvable_relativize_choice :
    InternalSetZFProvable (internalSetRelativize (quoteSetSemisentence (V := V) isConstructibleFormula)
      (quoteSetSentence Axiom.choice)) :=
  internalSetZFProvable_relativize_quote_of_zfc_provable
    (Entailment.by_axm _ (Or.inr (Set.mem_singleton Axiom.choice)))

/-- This covers the entire fixed-axiom branch of the *native* recognizer,
including equality and choice. Schema bodies are not assumed to be quotations. -/
theorem IsInternalSetFixedZFCAxiom.provable_constructibleRelativization {p : V}
    (h : IsInternalSetFixedZFCAxiom p) :
    InternalSetZFProvable (internalSetRelativize
      (quoteSetSemisentence (V := V) isConstructibleFormula) p) := by
  obtain ⟨σ,hσ,rfl⟩ := h
  exact internalSetZFProvable_relativize_quote_of_zfc_provable
    (Entailment.by_axm _ (setFixedZFCAxioms_subset_zfc σ hσ))

/-- The domain guard has a witness in ZF, as required to discharge
auxiliary free-variable guards from a refutation. -/
theorem internalSetZFProvable_constructibleGuard_nonempty :
    InternalSetZFProvable (internalSetExs
      (quoteSetSemisentence (V := V) isConstructibleFormula)) := by
  apply internalSetZFProvable_of_provable (σ := ∃⁰ isConstructibleFormula)
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp only [models_iff,Semiformula.eval_ex,eval_isConstructibleFormula,Matrix.cons_val_zero]
  exact ⟨∅,isConstructible_empty⟩

end LO.FirstOrder.SetTheory
