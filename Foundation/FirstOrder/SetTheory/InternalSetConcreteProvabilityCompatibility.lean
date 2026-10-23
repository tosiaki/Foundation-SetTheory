module

public import Foundation.FirstOrder.SetTheory.InternalSetConcreteTaitDerivationBounded
public import Foundation.FirstOrder.SetTheory.InternalSetZFProofQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
namespace InternalSetConcreteTheory

/-- The original literal predicate, including its unrestricted native
theory and proof quantifiers. It is not declared membership-bounded. -/
def originalProvabilityPredicate : InternalSetConcreteTheory → Semisentence ℒₛₑₜ 1
  | .zf => InternalSetZFProvable.dfn
  | .zfc => InternalSetZFCProvable.dfn
  | .zfi => InternalSetZFIProvable.dfn
  | .zfci => InternalSetZFCIProvable.dfn

/-- This fixed external compatibility theorem transfers a certificate
proof to the original predicate. It does not replace that predicate. -/
def sentenceProvabilityCompatibilitySentence (s : InternalSetConcreteTheory) :
    Sentence ℒₛₑₜ :=
  ∀⁰ (s.sentenceProvabilityCertificateGraph ➝ s.originalProvabilityPredicate)

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem eval_originalProvabilityPredicate_iff (s : InternalSetConcreteTheory)
    (e : Fin 1 → V) :
    V ⊧/e s.originalProvabilityPredicate ↔
      InternalSetTaitProvable (s.axioms : V) ({e 0} : V) := by
  cases s <;>
    simp only [originalProvabilityPredicate, axioms, Defined.eval_iff,
      InternalSetZFProvable, InternalSetZFCProvable,
      InternalSetZFIProvable, InternalSetZFCIProvable]

end InternalSetConcreteTheory

/-- All four fixed external compatibility sentences are actual ZF
theorems. Completeness is applied across arbitrary ZF models, not across
models of the target theory; no ambient choice or inaccessible is used. -/
theorem InternalSetConcreteTheory.zf_provable_sentenceProvabilityCompatibility
    (s : InternalSetConcreteTheory) :
    𝗭𝗙 ⊢ s.sentenceProvabilityCompatibilitySentence := by
  apply provable_of_models.{0} 𝗭𝗙 s.sentenceProvabilityCompatibilitySentence
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp only [InternalSetConcreteTheory.sentenceProvabilityCompatibilitySentence,
    models_iff, Semiformula.eval_all, LogicalConnective.HomClass.map_imply,
    LogicalConnective.Prop.arrow_eq]
  intro p h
  exact (s.eval_originalProvabilityPredicate_iff ![p]).mpr
    ((s.eval_sentenceProvabilityCertificateGraph_iff ![p]).mp h)

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Quotation of the fixed compatibility proof yields a genuine native
ZF derivation; no semantic truth-to-proof rule is applied to native codes. -/
theorem InternalSetConcreteTheory.internalSetZFProvable_sentenceProvabilityCompatibility
    (s : InternalSetConcreteTheory) :
    InternalSetZFProvable (SetSyntaxQuotation.quoteSetSentence (V := V)
      s.sentenceProvabilityCompatibilitySentence) :=
  internalSetZFProvable_of_provable s.zf_provable_sentenceProvabilityCompatibility

end LO.FirstOrder.SetTheory
