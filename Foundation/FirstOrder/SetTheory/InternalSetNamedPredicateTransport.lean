module

public import Foundation.FirstOrder.SetTheory.InternalSetNamedApplicationConnectives
public import Foundation.FirstOrder.SetTheory.InternalSetHFNamedApplication
public import Foundation.FirstOrder.SetTheory.InternalSetZFProofQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- An actual native universal implication transports a named predicate.
The name, predicates, proofs and side context may all be internally
nonstandard. No name existence or uniqueness premise is required. -/
theorem InternalSetTaitProvable.apply_of_all_imp {T Γ a p q : V}
    (h : InternalSetTaitProvable T (insert (internalSetApply a p) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hAll : InternalSetTaitProvable T ({internalSetAll (internalSetImp p q)} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetApply a q) Γ) := by
  apply h.apply_congr_context ha hp hq ?_ hRefl hSymm hRel
  intro t ht
  have hInst := hAll.all_elim ((hp.imp hq).mono_free (empty_subset (ω : V))) ht
  have hCode : internalSetSyntacticSubst t (internalSetImp p q) =
      internalSetImp (internalSetSyntacticSubst t p) (internalSetSyntacticSubst t q) := by
    unfold internalSetSyntacticSubst internalSetSubst internalSetImp
    rw [internalSetSubstAt_or zero_mem_ω,internalSetSubstAt_neg hp zero_mem_ω]
  rw [hCode] at hInst
  have hInst' : InternalSetTaitProvable T
      (insert (internalSetImp (internalSetSyntacticSubst t p)
        (internalSetSyntacticSubst t q)) ∅) := by
    simpa only [insert_empty_eq] using hInst
  simpa only [insert_empty_eq] using
    hInst'.imp_expand_context ((hp.mono_free (empty_subset _)).syntacticSubst ht)

/-- The implication between the two literal application sentences has
an actual native derivation, not merely a metalevel proof transformation. -/
theorem internalSetTaitProvable_apply_imp_of_all_imp {T a p q : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hAll : InternalSetTaitProvable T ({internalSetAll (internalSetImp p q)} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      ({internalSetImp (internalSetApply a p) (internalSetApply a q)} : V) := by
  have hAp := (internalSetApply_sentence ha hp).mono_free (empty_subset (ω : V))
  have hAq := (internalSetApply_sentence ha hq).mono_free (empty_subset (ω : V))
  let Γ : V := {internalSetNeg (internalSetApply a p)}
  have hΓ : IsInternalSetSequent Γ := isInternalSetSequent_singleton_iff.mpr hAp.neg
  have hId : InternalSetTaitProvable T (insert (internalSetApply a p) Γ) :=
    internalSetTaitProvable_closed (p := internalSetApply a p)
      (hΓ.insert hAp) (by simp) (by simp [Γ])
  have hOut := hId.apply_of_all_imp ha hp hq hAll hRefl hSymm hRel
  have hSigned : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetApply a p)) (insert (internalSetApply a q) ∅)) := by
    apply hOut.weaken ((isInternalSetSequent_empty.insert hAq).insert hAp.neg)
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · simp
    · simp only [Γ,mem_singleton_iff] at hr
      simp [hr]
  simpa only [insert_empty_eq] using
    InternalSetTaitProvable.imp_intro_context hAp hSigned

/-- Only the fixed external implication is quoted. The closed native
name and every supplied native proof remain arbitrary. -/
theorem InternalSetTaitProvable.apply_of_quote_imp
    {T Γ a : V} {φ ψ : Semisentence ℒₛₑₜ 1}
    (h : InternalSetTaitProvable T
      (insert (internalSetApply a (SetSyntaxQuotation.quoteSetSemisentence φ)) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hImp : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) (∀⁰ (φ ➝ ψ))} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetApply a (SetSyntaxQuotation.quoteSetSemisentence ψ)) Γ) := by
  have hCode : SetSyntaxQuotation.quoteSetSentence (V := V) (∀⁰ (φ ➝ ψ)) =
      internalSetAll (internalSetImp (SetSyntaxQuotation.quoteSetSemisentence φ)
        (SetSyntaxQuotation.quoteSetSemisentence ψ)) :=
    congrArg internalSetAll (internalSetImp_quoteFormula Empty.elim φ ψ).symm
  rw [hCode] at hImp
  exact h.apply_of_all_imp ha
    (isInternalSetFormula_quoteSetSemisentence _ φ)
    (isInternalSetFormula_quoteSetSemisentence _ ψ) hImp hRefl hSymm hRel

/-- HF-named predicate transport preserves any native side context.
The raw presentation need not be a canonical code tree. -/
theorem internalSetTaitProvable_hfNamedApply_of_imp
    {T Γ : V} {φ ψ : Semisentence ℒₛₑₜ 1}
    (hImp : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) (∀⁰ (φ ➝ ψ))} : V))
    (c : V)
    (h : InternalSetTaitProvable T (insert (internalSetHFNamedApply φ c) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetHFNamedApply ψ c) Γ) :=
  h.apply_of_quote_imp (internalSetHFName_formula c) hImp hRefl hSymm hRel

/-- Predicate transport does not assert that CodeName denotes the raw
input: only its unconditional closed-unary grammar is used here. -/
theorem internalSetTaitProvable_namedApply_of_imp
    {T Γ : V} {φ ψ : Semisentence ℒₛₑₜ 1}
    (hImp : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) (∀⁰ (φ ➝ ψ))} : V))
    (p : V)
    (h : InternalSetTaitProvable T (insert (internalSetNamedApply φ p) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetNamedApply ψ p) Γ) :=
  h.apply_of_quote_imp (internalSetCodeName_formula p) hImp hRefl hSymm hRel

theorem internalSetZFProvable_hfNamedApply_of_imp
    {φ ψ : Semisentence ℒₛₑₜ 1}
    (hImp : InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) (∀⁰ (φ ➝ ψ))))
    (c : V) (h : InternalSetZFProvable (internalSetHFNamedApply φ c)) :
    InternalSetZFProvable (internalSetHFNamedApply ψ c) := by
  have hInput : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetHFNamedApply φ c) ∅) := by
    simpa only [insert_empty_eq] using h
  have hOut := internalSetTaitProvable_hfNamedApply_of_imp hImp c hInput
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt (L := ℒₛₑₜ) r)))
  simpa only [insert_empty_eq] using hOut

theorem internalSetZFProvable_namedApply_of_imp
    {φ ψ : Semisentence ℒₛₑₜ 1}
    (hImp : InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) (∀⁰ (φ ➝ ψ))))
    (p : V) (h : InternalSetZFProvable (internalSetNamedApply φ p)) :
    InternalSetZFProvable (internalSetNamedApply ψ p) := by
  have hInput : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetNamedApply φ p) ∅) := by
    simpa only [insert_empty_eq] using h
  have hOut := internalSetTaitProvable_namedApply_of_imp hImp p hInput
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt (L := ℒₛₑₜ) r)))
  simpa only [insert_empty_eq] using hOut

end LO.FirstOrder.SetTheory
