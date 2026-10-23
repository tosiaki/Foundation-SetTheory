module

public import Foundation.FirstOrder.SetTheory.InternalSetAxiomSchemas

@[expose] public section
namespace LO.FirstOrder.SetTheory

private theorem bvars_one {m : ℕ} (i : Fin m) :
    (fun x : Fin 1 ↦ (.bvar ((![i]) x) : SyntacticSemiterm ℒₛₑₜ m)) = ![#i] := by
  funext x
  exact Fin.cases rfl (fun z ↦ Fin.elim0 z) x

private theorem bvars_two {m : ℕ} (i j : Fin m) :
    (fun x : Fin 2 ↦ (.bvar ((![i, j]) x) : SyntacticSemiterm ℒₛₑₜ m)) = ![#i, #j] := by
  funext x
  exact Fin.cases rfl (fun y ↦ Fin.cases rfl (fun z ↦ Fin.elim0 z) y) x

/-- The separation pattern is the literal external matrix, including its
bound-index convention and the NNF expansion of the biconditional. -/
theorem separationTemplate_instantiate (φ : SyntacticSemiformula ℒₛₑₜ 1) :
    separationTemplate.instantiate φ =
      “∀ x, ∃ y, ∀ z, z ∈ y ↔ z ∈ x ∧ !φ z” := by
  simp only [separationTemplate, InternalSetFormulaTemplate.instantiate,
    InternalSetFormulaTemplate.iff, InternalSetFormulaTemplate.imp, bvars_one]
  rfl

/-- Exact syntax, not logical equivalence: uniqueness expands by its
actual bound substitutions, and bounded existence uses the repository's
membership convention. No source formula is enumerated or inspected. -/
theorem replacementTemplate_instantiate (φ : SyntacticSemiformula ℒₛₑₜ 2) :
    replacementTemplate.instantiate φ =
      “(∀ x, ∃! y, !φ x y) → ∀ X, ∃ Y, ∀ y, y ∈ Y ↔ ∃ x ∈ X, !φ x y” := by
  have hId :
      (Rew.subst (#0 :> fun i : Fin 1 ↦ #(BinderNotation.finSuccItr i 1)) :
        SyntacticRew ℒₛₑₜ 2 2) = Rew.id := by
    ext i
    · exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun z ↦ Fin.elim0 z) j) i
    · rfl
  have hComp :
      (Rew.subst (#0 :> fun i : Fin 1 ↦ #(BinderNotation.finSuccItr i 2)) :
        SyntacticRew ℒₛₑₜ 2 3).comp (Rew.subst ![#1, #0]) = Rew.subst ![#2, #0] := by
    ext i
    · exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun z ↦ Fin.elim0 z) j) i
    · rfl
  simp only [replacementTemplate, InternalSetFormulaTemplate.instantiate,
    InternalSetFormulaTemplate.iff, InternalSetFormulaTemplate.imp, bvars_two]
  unfold Semiformula.existsUnique Semiformula.bexsMem
  simp only [← TransitiveRewriting.comp_app, hId, Rew.id_comp, hComp]
  rfl

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
local notation "qf" => SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
  SetSyntaxQuotation.setRelCode (SetSyntaxQuotation.natCode (V := V))

theorem internalSetSeparationMatrix_quoteFormula (φ : SyntacticSemiformula ℒₛₑₜ 1) :
    internalSetSeparationMatrix (qf φ) =
      qf (“∀ x, ∃ y, ∀ z, z ∈ y ↔ z ∈ x ∧ !φ z” : SyntacticFormula ℒₛₑₜ) := by
  change separationTemplate.nativeValue (qf φ) = _
  rw [InternalSetFormulaTemplate.quoteFormula, separationTemplate_instantiate]

theorem internalSetReplacementMatrix_quoteFormula (φ : SyntacticSemiformula ℒₛₑₜ 2) :
    internalSetReplacementMatrix (qf φ) =
      qf (“(∀ x, ∃! y, !φ x y) → ∀ X, ∃ Y, ∀ y, y ∈ Y ↔ ∃ x ∈ X, !φ x y” :
        SyntacticFormula ℒₛₑₜ) := by
  change replacementTemplate.nativeValue (qf φ) = _
  rw [InternalSetFormulaTemplate.quoteFormula, replacementTemplate_instantiate]

/-- Every external separation instance is recognized by the native
schema predicate, using its exact least-bound universal closure. -/
theorem IsInternalSetSeparationAxiom.of_schema (φ : SyntacticSemiformula ℒₛₑₜ 1) :
    IsInternalSetSeparationAxiom
      (SetSyntaxQuotation.quoteSetSentence (V := V) (Axiom.separationSchema φ)) := by
  refine ⟨qf φ, IsInternalSetFormula.quoteFormula SetSyntaxQuotation.natCode ofNat_mem_ω φ, ?_⟩
  rw [internalSetSeparationMatrix_quoteFormula]
  exact IsInternalSetUnivClosure.quoteFormula _

theorem IsInternalSetReplacementAxiom.of_schema (φ : SyntacticSemiformula ℒₛₑₜ 2) :
    IsInternalSetReplacementAxiom
      (SetSyntaxQuotation.quoteSetSentence (V := V) (Axiom.replacementSchema φ)) := by
  refine ⟨qf φ, IsInternalSetFormula.quoteFormula SetSyntaxQuotation.natCode ofNat_mem_ω φ, ?_⟩
  rw [internalSetReplacementMatrix_quoteFormula]
  exact IsInternalSetUnivClosure.quoteFormula _

/-- Quotation inclusion for the full external ZF theory, including
equality and both schemas. No converse decoding of nonstandard witnesses
or internal provability assertion is implicit in this theorem. -/
theorem IsInternalSetZFAxiom.of_axiom {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙) :
    IsInternalSetZFAxiom (SetSyntaxQuotation.quoteSetSentence (V := V) σ) := by
  cases hσ with
  | axiom_of_equality σ hEq => exact Or.inl (IsInternalSetFixedZFAxiom.of_equality hEq)
  | axiom_of_empty_set => exact Or.inl (IsInternalSetFixedZFAxiom.of_core (by simp [setCoreAxioms]))
  | axiom_of_extentionality => exact Or.inl (IsInternalSetFixedZFAxiom.of_core (by simp [setCoreAxioms]))
  | axiom_of_pairing => exact Or.inl (IsInternalSetFixedZFAxiom.of_core (by simp [setCoreAxioms]))
  | axiom_of_union => exact Or.inl (IsInternalSetFixedZFAxiom.of_core (by simp [setCoreAxioms]))
  | axiom_of_power_set => exact Or.inl (IsInternalSetFixedZFAxiom.of_core (by simp [setCoreAxioms]))
  | axiom_of_infinity => exact Or.inl (IsInternalSetFixedZFAxiom.of_core (by simp [setCoreAxioms]))
  | axiom_of_foundation => exact Or.inl (IsInternalSetFixedZFAxiom.of_core (by simp [setCoreAxioms]))
  | axiom_of_separation φ => exact Or.inr (Or.inl (IsInternalSetSeparationAxiom.of_schema φ))
  | axiom_of_replacement φ => exact Or.inr (Or.inr (IsInternalSetReplacementAxiom.of_schema φ))

/-- Recognition of external ZFC syntax does not require ambient choice. -/
theorem IsInternalSetZFCAxiom.of_axiom {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙𝗖) :
    IsInternalSetZFCAxiom (SetSyntaxQuotation.quoteSetSentence (V := V) σ) := by
  rcases hσ with hZF | hAC
  · exact (IsInternalSetZFAxiom.of_axiom hZF).to_zfc
  · have hEq : σ = Axiom.choice := by simpa [AxiomOfChoice] using hAC
    subst σ
    exact Or.inl IsInternalSetFixedZFCAxiom.choice

end LO.FirstOrder.SetTheory
