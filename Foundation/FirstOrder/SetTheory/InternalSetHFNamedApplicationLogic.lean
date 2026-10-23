module

public import Foundation.FirstOrder.SetTheory.InternalSetNamedApplicationNegation
public import Foundation.FirstOrder.SetTheory.InternalSetNamedApplicationConnectives
public import Foundation.FirstOrder.SetTheory.InternalSetHFNameExistence
public import Foundation.FirstOrder.SetTheory.InternalSetHFNameUniqueness

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every raw native HF presentation supports genuine negation transport
for arbitrary native closed unary predicates. Existence and uniqueness
are supplied by their actual native proofs, not semantic evaluation. -/
theorem internalSetZFProvable_hfName_apply_negation (c : V) {p : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) :
    InternalSetZFProvable (internalSetAnd
      (internalSetImp (internalSetApply (internalSetHFName c) (internalSetNeg p))
        (internalSetNeg (internalSetApply (internalSetHFName c) p)))
      (internalSetImp (internalSetNeg (internalSetApply (internalSetHFName c) p))
        (internalSetApply (internalSetHFName c) (internalSetNeg p)))) := by
  exact internalSetTaitProvable_apply_negation_equivalence
    (internalSetZFProvable_hfName_exists c) (internalSetZFNameUnique_hfName c)
    (internalSetHFName_formula c) hp
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt (L := ℒₛₑₜ) r)))

/-- Choice is not used; the actual native ZF derivation is transported. -/
theorem internalSetZFCProvable_hfName_apply_negation (c : V) {p : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) :
    InternalSetZFCProvable (internalSetAnd
      (internalSetImp (internalSetApply (internalSetHFName c) (internalSetNeg p))
        (internalSetNeg (internalSetApply (internalSetHFName c) p)))
      (internalSetImp (internalSetNeg (internalSetApply (internalSetHFName c) p))
        (internalSetApply (internalSetHFName c) (internalSetNeg p)))) :=
  (internalSetZFProvable_hfName_apply_negation c hp).to_zfc

/-- The inaccessible extension inherits the same native implication proofs. -/
theorem internalSetZFIProvable_hfName_apply_negation (c : V) {p : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) :
    InternalSetZFIProvable (internalSetAnd
      (internalSetImp (internalSetApply (internalSetHFName c) (internalSetNeg p))
        (internalSetNeg (internalSetApply (internalSetHFName c) p)))
      (internalSetImp (internalSetNeg (internalSetApply (internalSetHFName c) p))
        (internalSetApply (internalSetHFName c) (internalSetNeg p)))) :=
  (internalSetZFProvable_hfName_apply_negation c hp).to_zfi

/-- No ambient choice or inaccessible-cardinal assumption is introduced. -/
theorem internalSetZFCIProvable_hfName_apply_negation (c : V) {p : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) :
    InternalSetZFCIProvable (internalSetAnd
      (internalSetImp (internalSetApply (internalSetHFName c) (internalSetNeg p))
        (internalSetNeg (internalSetApply (internalSetHFName c) p)))
      (internalSetImp (internalSetNeg (internalSetApply (internalSetHFName c) p))
        (internalSetApply (internalSetHFName c) (internalSetNeg p)))) :=
  (internalSetZFProvable_hfName_apply_negation c hp).to_zfi.to_zfci


/-- Conjunction commutes with native HF-named application through actual
proofs. The raw presentation and both native predicates may be nonstandard. -/
theorem internalSetZFProvable_hfName_apply_and (c : V) {p q : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q) :
    InternalSetZFProvable (internalSetAnd
      (internalSetImp (internalSetApply (internalSetHFName c) (internalSetAnd p q))
        (internalSetAnd (internalSetApply (internalSetHFName c) p)
          (internalSetApply (internalSetHFName c) q)))
      (internalSetImp (internalSetAnd (internalSetApply (internalSetHFName c) p)
          (internalSetApply (internalSetHFName c) q))
        (internalSetApply (internalSetHFName c) (internalSetAnd p q)))) :=
  internalSetTaitProvable_apply_and_equivalence (internalSetZFNameUnique_hfName c)
    (internalSetHFName_formula c) hp hq
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt (L := ℒₛₑₜ) r)))

/-- Disjunction commutes with native HF-named application without any
semantic truth-reflection or external-standardness assumption. -/
theorem internalSetZFProvable_hfName_apply_or (c : V) {p q : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q) :
    InternalSetZFProvable (internalSetAnd
      (internalSetImp (internalSetApply (internalSetHFName c) (internalSetOr p q))
        (internalSetOr (internalSetApply (internalSetHFName c) p)
          (internalSetApply (internalSetHFName c) q)))
      (internalSetImp (internalSetOr (internalSetApply (internalSetHFName c) p)
          (internalSetApply (internalSetHFName c) q))
        (internalSetApply (internalSetHFName c) (internalSetOr p q)))) :=
  internalSetTaitProvable_apply_or_equivalence (internalSetHFName_formula c) hp hq
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt (L := ℒₛₑₜ) r)))

end LO.FirstOrder.SetTheory
