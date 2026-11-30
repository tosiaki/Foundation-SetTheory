module

public import Foundation.FirstOrder.SetTheory.InternalChoiceConsistencyReduction
public import Foundation.FirstOrder.SetTheory.InternalSetParameterReindexing
public import Foundation.FirstOrder.SetTheory.InternalSetGuardedTupleInstantiation
public import Foundation.FirstOrder.SetTheory.InternalSetRelativizedUniversalClosure
public import Foundation.FirstOrder.SetTheory.InternalSetSchemaQuotationWithNames

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Any reindexing of the free names of a fixed ZFC theorem can be closed
and interpreted in L. The *new* universal closure uses the model's least
bound, not the arity of the external proof. -/
theorem nativeZFProvable_constructibleReindexedClosure (φ : SyntacticFormula ℒₛₑₜ)
    (hφ : 𝗭𝗙𝗖 ⊢ φ.univCl) (c : ℕ → V) {q : V}
    (hq : IsInternalSetUnivClosure q (quoteFormula setFuncCode setRelCode c φ)) :
    InternalSetZFProvable (internalSetRelativize (quoteSetSemisentence isConstructibleFormula) q) := by
  have hG := isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula
  apply hq.provable_relativize_of_matrix hG
  intro j hj
  obtain ⟨b,hb,hjNames,hEq⟩ := exists_internalSetTerms_reindex φ c hj.1 hj.2.1
  rw [← hEq]
  exact (IsInternalSetUnivClosure.quoteFormula φ).elim_guarded_terms_in_prefix
    (isInternalSetLeastFreeBound_quoteFormula φ) hG hb hj.1 hjNames
    (internalSetZFProvable_relativize_quote_of_zfc_provable hφ)

/-- External shape, but not necessarily an external code: each free name may
be any native natural. This is deliberately a metatheoretic condition. -/
def HasExternalSetFormulaShape (n : ℕ) (p : V) : Prop :=
  ∃ (φ : SyntacticSemiformula ℒₛₑₜ n) (c : ℕ → V), (∀ i, c i ∈ (ω : V)) ∧
    p = quoteFormula setFuncCode setRelCode c φ

theorem HasExternalSetFormulaShape.separation_interpreted {p q : V}
    (hp : HasExternalSetFormulaShape 1 p)
    (hq : IsInternalSetUnivClosure q (internalSetSeparationMatrix p)) :
    InternalSetZFProvable (internalSetRelativize (quoteSetSemisentence isConstructibleFormula) q) := by
  obtain ⟨φ,c,hc,rfl⟩ := hp
  rw [internalSetSeparationMatrix_quoteFormulaWithNames c hc φ] at hq
  apply nativeZFProvable_constructibleReindexedClosure _ _ c hq
  rw [separationTemplate_instantiate]
  exact Entailment.by_axm _ (Or.inl (ZermeloFraenkel.axiom_of_separation φ))

theorem HasExternalSetFormulaShape.replacement_interpreted {p q : V}
    (hp : HasExternalSetFormulaShape 2 p)
    (hq : IsInternalSetUnivClosure q (internalSetReplacementMatrix p)) :
    InternalSetZFProvable (internalSetRelativize (quoteSetSemisentence isConstructibleFormula) q) := by
  obtain ⟨φ,c,hc,rfl⟩ := hp
  rw [internalSetReplacementMatrix_quoteFormulaWithNames c hc φ] at hq
  apply nativeZFProvable_constructibleReindexedClosure _ _ c hq
  rw [replacementTemplate_instantiate]
  exact Entailment.by_axm _ (Or.inl (ZermeloFraenkel.axiom_of_replacement φ))

/-- A native ZFC refutation in a model of Con(ZF) would have to contain
a schema with nonstandard *body shape*. Large variable labels alone can
never supply the obstruction. The witness occurs in the given derivation. -/
theorem exists_nonstandard_shape_schema_on_refutation {d : V}
    (hd : IsInternalSetTaitDerivation (internalSetZFCAxioms : V) d)
    (he : (∅ : V) ∈ range d) (hc : InternalSetTaitConsistent (internalSetZFAxioms : V)) :
    ∃ Γ ∈ range d, ∃ q ∈ Γ,
      (∃ p, IsInternalSetFormula (ω : V) (1 : V) p ∧
        IsInternalSetUnivClosure q (internalSetSeparationMatrix p) ∧ ¬ HasExternalSetFormulaShape 1 p) ∨
      (∃ p, IsInternalSetFormula (ω : V) (2 : V) p ∧
        IsInternalSetUnivClosure q (internalSetReplacementMatrix p) ∧ ¬ HasExternalSetFormulaShape 2 p) := by
  obtain ⟨Γ,hΓ,q,hq,hsch,hbad⟩ := exists_uninterpreted_schema_on_refutation hd he hc
  refine ⟨Γ,hΓ,q,hq,?_⟩
  rcases hsch with ⟨p,hp,hcl⟩ | ⟨p,hp,hcl⟩
  · exact Or.inl ⟨p,hp,hcl,fun h ↦ hbad (h.separation_interpreted hcl)⟩
  · exact Or.inr ⟨p,hp,hcl,fun h ↦ hbad (h.replacement_interpreted hcl)⟩

end LO.FirstOrder.SetTheory
