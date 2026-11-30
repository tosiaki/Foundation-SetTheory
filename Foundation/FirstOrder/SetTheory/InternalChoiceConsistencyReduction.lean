module

public import Foundation.FirstOrder.SetTheory.ConstructibleSchemaInterpretation
public import Foundation.FirstOrder.SetTheory.InternalSetTaitRelativeInterpretation
public import Foundation.FirstOrder.SetTheory.InternalSetTaitFiniteSupport

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation

/-- The formal proof-interpretation principle. T, U and the unary domain
guard G are all variables of the object language, not external theories. -/
def internalSetRelativizationConsistencyPrinciple : Sentence ℒₛₑₜ := f“
  ∀ T U G, !IsInternalSetFormula.dfn (!isEmpty) (!((SetCodeExpr.nat 1).name)) G →
    !InternalSetTaitProvable.dfn U (!singleton.dfn (!internalSetExs.dfn G)) →
    (∀ p ∈ T, !IsInternalSetOpenFormula.dfn p →
      !InternalSetTaitProvable.dfn U (!singleton.dfn (!internalSetRelativize.dfn G p))) →
    !InternalSetTaitConsistent.dfn U → !InternalSetTaitConsistent.dfn T”

theorem zf_proves_internalSetRelativizationConsistencyPrinciple :
    𝗭𝗙 ⊢ internalSetRelativizationConsistencyPrinciple := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [internalSetRelativizationConsistencyPrinciple,models_iff]
  intro T U G hG hne hAx hU
  exact hU.of_relativization hG hne hAx

/-- Both the uniform schema hypothesis and the two consistency assertions
are sentences of ZF. The antecedent covers all internally recognized schema
codes and is not inferred from the translation of each external formula. -/
theorem zf_proves_choiceConsistencyReduction :
    𝗭𝗙 ⊢ constructibleSchemaTranslations ➝ (setZFConsistency ➝ setZFCConsistency) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp only [Semantics.Imp.models_imply]
  intro hS hC
  apply models_setZFCConsistency_iff.mpr
  exact (models_setZFConsistency_iff.mp hC).of_relativization
    (isInternalSetFormula_quoteSetSemisentence (∅ : M) isConstructibleFormula)
    internalSetZFProvable_constructibleGuard_nonempty
    (fun p hp _ ↦ models_constructibleSchemaTranslations_iff.mp hS p hp)

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Any putative counterexample has a specific obstruction: a schema
code occurring on a line of the claimed refutation, whose L-translation
has no ZF proof. The witness comes from the given derivation itself. -/
theorem exists_uninterpreted_schema_on_refutation {d : V}
    (hd : IsInternalSetTaitDerivation (internalSetZFCAxioms : V) d)
    (he : (∅ : V) ∈ range d) (hc : InternalSetTaitConsistent (internalSetZFAxioms : V)) :
    ∃ Γ ∈ range d, ∃ p ∈ Γ, (IsInternalSetSeparationAxiom p ∨ IsInternalSetReplacementAxiom p) ∧
      ¬ InternalSetZFProvable (internalSetRelativize (quoteSetSemisentence isConstructibleFormula) p) := by
  classical
  by_contra! hn
  have hC : InternalSetTaitConsistent ((internalSetZFCAxioms : V) ∩ ⋃ˢ range d) := by
    apply hc.of_relativization (isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula)
      internalSetZFProvable_constructibleGuard_nonempty
    intro p hp _
    obtain ⟨hpT,hpD⟩ := mem_inter_iff.mp hp
    obtain ⟨Γ,hΓ,hpΓ⟩ := mem_sUnion_iff.mp hpD
    rcases mem_internalSetZFCAxioms.mp hpT with hf | hs
    · exact hf.provable_constructibleRelativization
    · exact hn Γ hΓ p hpΓ hs
  exact hC ⟨d,hd.restrict_axioms,he⟩

end LO.FirstOrder.SetTheory
