module

public import Foundation.FirstOrder.SetTheory.ConstructibleRelativizationQuotation
public import Foundation.FirstOrder.SetTheory.InternalSetRelativizationDefinitions

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation

/-- For a recognizer of axiom codes, say inside set theory that the
L-translation of every recognized code has a native ZF proof. -/
def constructibleAxiomTranslationSentence (χ : Semisentence ℒₛₑₜ 1) : Sentence ℒₛₑₜ := f“
  ∀ p, !χ p → !InternalSetZFProvable.dfn
    (!internalSetRelativize.dfn (!((setFormulaCodeExpr isConstructibleFormula).name)) p)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem models_constructibleAxiomTranslationSentence (χ : Semisentence ℒₛₑₜ 1) :
    V ⊧ₘ constructibleAxiomTranslationSentence χ ↔
      ∀ p : V, V ⊧/![p] χ → InternalSetZFProvable
        (internalSetRelativize (quoteSetSemisentence isConstructibleFormula) p) := by
  simp [constructibleAxiomTranslationSentence,models_iff]

/-- In particular, ZF proves the interpretation of the entire fixed axiom
list, not a conjunction of externally assumed correctness premises. -/
theorem zf_proves_constructibleFixedAxiomTranslations :
    𝗭𝗙 ⊢ constructibleAxiomTranslationSentence IsInternalSetFixedZFCAxiom.dfn := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  apply (models_constructibleAxiomTranslationSentence _).mpr
  intro p hp
  exact (show IsInternalSetFixedZFCAxiom p by simpa using hp).provable_constructibleRelativization

/-- The two missing uniform schema interpretations, expressed as a single
object-language sentence. Its provability is not assumed as an axiom. -/
def constructibleSchemaTranslations : Sentence ℒₛₑₜ :=
  constructibleAxiomTranslationSentence IsInternalSetSeparationAxiom.dfn ⋏
    constructibleAxiomTranslationSentence IsInternalSetReplacementAxiom.dfn

theorem models_constructibleSchemaTranslations_iff :
    V ⊧ₘ constructibleSchemaTranslations ↔
      ∀ p ∈ (internalSetZFCAxioms : V), InternalSetZFProvable
        (internalSetRelativize (quoteSetSemisentence isConstructibleFormula) p) := by
  simp only [constructibleSchemaTranslations,Semantics.And.models_and,
    models_constructibleAxiomTranslationSentence,Defined.eval_iff,Matrix.cons_val_zero]
  constructor
  · intro ⟨hSep,hRep⟩ p hp
    rcases mem_internalSetZFCAxioms.mp hp with hf | hs | hr
    · exact hf.provable_constructibleRelativization
    · exact hSep p hs
    · exact hRep p hr
  · intro h
    exact ⟨fun p hp ↦ h p (mem_internalSetZFCAxioms.mpr (.inr (.inl hp))),
      fun p hp ↦ h p (mem_internalSetZFCAxioms.mpr (.inr (.inr hp)))⟩

theorem zf_proves_constructibleAxiomTranslations_iff_schemas :
    𝗭𝗙 ⊢ constructibleAxiomTranslationSentence IsInternalSetZFCAxiom.dfn ⭤
      constructibleSchemaTranslations := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  apply (Semantics.models_iff ..).mpr
  change (M ⊧ₘ constructibleAxiomTranslationSentence IsInternalSetZFCAxiom.dfn) ↔
    M ⊧ₘ constructibleSchemaTranslations
  rw [models_constructibleAxiomTranslationSentence,models_constructibleSchemaTranslations_iff]
  simp only [Defined.eval_iff,Matrix.cons_val_zero,mem_internalSetZFCAxioms]

end LO.FirstOrder.SetTheory
