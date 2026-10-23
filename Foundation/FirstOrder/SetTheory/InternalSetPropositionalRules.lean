module

public import Foundation.FirstOrder.SetTheory.InternalSetNegationSemantics
public import Foundation.FirstOrder.SetTheory.InternalSetProofSequences

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Native implication uses the existing negation-normal-form constructors.
Its negation suboperation is uniform internal rank recursion. -/
noncomputable def internalSetImp (p q : V) : V :=
  internalSetOr (internalSetNeg p) q

instance internalSetImp.definable : ℒₛₑₜ-function₂[V] internalSetImp := by
  unfold internalSetImp
  definability

/-- Grammar preservation is asserted on valid inputs. No assertion is
made that totalized operations reflect validity at malformed objects. -/
theorem IsInternalSetFormula.imp {X n p q : V}
    (hp : IsInternalSetFormula X n p) (hq : IsInternalSetFormula X n q) :
    IsInternalSetFormula X n (internalSetImp p q) :=
  isInternalSetFormula_or_iff.mpr ⟨hp.neg, hq⟩

theorem internalSetEval_imp {A X ε n v p q : V}
    (hv : IsInternalAssignment A n v)
    (hp : IsInternalSetFormula X n p) (hq : IsInternalSetFormula X n q) :
    InternalSetEval A X ε v (internalSetImp p q) ↔
      (InternalSetEval A X ε v p → InternalSetEval A X ε v q) := by
  classical
  unfold internalSetImp
  rw [internalSetEval_or hv hp.neg hq, internalSetEval_neg hv hp]
  tauto

theorem IsInternalSetSentence.imp {p q : V}
    (hp : IsInternalSetSentence p) (hq : IsInternalSetSentence q) :
    IsInternalSetSentence (internalSetImp p q) :=
  (show IsInternalSetFormula (∅ : V) (0 : V) p from hp).imp hq

/-- The implication law also holds for an empty internal carrier. -/
theorem internalSetSatisfies_imp {A p q : V}
    (hp : IsInternalSetSentence p) (hq : IsInternalSetSentence q) :
    internalSetSatisfies A (internalSetImp p q) ↔
      (internalSetSatisfies A p → internalSetSatisfies A q) :=
  internalSetEval_imp (IsInternalAssignment.empty A) hp hq

theorem internalSetImp_quoteFormula {ξ : Type*} (freeCode : ξ → V) {n : ℕ}
    (p q : Semiformula ℒₛₑₜ ξ n) :
    internalSetImp
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode p)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode q) =
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode (p ➝ q) := by
  simp only [internalSetImp, internalSetNeg_quoteFormula,
    Semiformula.imp_eq, quoteSetFormula_or]

@[simp] theorem internalSetImp_quoteSetSentence (p q : Sentence ℒₛₑₜ) :
    internalSetImp (SetSyntaxQuotation.quoteSetSentence (V := V) p)
      (SetSyntaxQuotation.quoteSetSentence q) =
      SetSyntaxQuotation.quoteSetSentence (p ➝ q) :=
  internalSetImp_quoteFormula Empty.elim p q

/-- A concrete logical rule in the premise-set/conclusion format: both a
sentence and its implication to the sentence conclusion occur among the
premises. The premise set may have other, unused elements. -/
def IsInternalSetModusPonensRule (H q : V) : Prop :=
  ∃ p, IsInternalSetSentence p ∧ IsInternalSetSentence q ∧
    p ∈ H ∧ internalSetImp p q ∈ H

instance IsInternalSetModusPonensRule.definable :
    ℒₛₑₜ-relation[V] IsInternalSetModusPonensRule := by
  unfold IsInternalSetModusPonensRule
  definability

theorem IsInternalSetModusPonensRule.sound {A H q : V}
    (h : IsInternalSetModusPonensRule H q)
    (hH : internalSetModelsTheory A H) : internalSetSatisfies A q := by
  obtain ⟨p, hp, hq, hpH, hpqH⟩ := h
  exact (internalSetSatisfies_imp hp hq).mp (hH _ hpqH) (hH _ hpH)

/-- All modus-ponens instances whose premise set and conclusion are bounded
by the specified native code set. Separation, not a proper class of rules,
produces the rule set used by native derivations. -/
noncomputable def internalSetModusPonensRules (C : V) : V :=
  {r ∈ (℘ C) ×ˢ C; IsInternalSetModusPonensRule (kpair.π₁ r) (kpair.π₂ r)}

instance internalSetModusPonensRules.definable :
    ℒₛₑₜ-function₁[V] internalSetModusPonensRules := by
  have hd : ℒₛₑₜ-relation[V] (fun R C ↦ ∀ r,
      r ∈ R ↔ r ∈ (℘ C) ×ˢ C ∧
        IsInternalSetModusPonensRule (kpair.π₁ r) (kpair.π₂ r)) := by
    definability
  apply hd.of_iff
  intro v
  simp only [mem_ext_iff, internalSetModusPonensRules, mem_sep_iff]
  rfl

@[simp] theorem mem_internalSetModusPonensRules {C r : V} :
    r ∈ internalSetModusPonensRules C ↔
      r ∈ (℘ C) ×ˢ C ∧
        IsInternalSetModusPonensRule (kpair.π₁ r) (kpair.π₂ r) := mem_sep_iff

@[simp] theorem kpair_mem_internalSetModusPonensRules {C H q : V} :
    ⟨H, q⟩ₖ ∈ internalSetModusPonensRules C ↔
      (H ⊆ C ∧ q ∈ C) ∧ IsInternalSetModusPonensRule H q := by
  simp only [mem_internalSetModusPonensRules, kpair_mem_iff, mem_power_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]

theorem internalSetModusPonensRules_mono {C D : V} (hCD : C ⊆ D) :
    internalSetModusPonensRules C ⊆ internalSetModusPonensRules D := by
  intro r hr
  obtain ⟨hrBound, hrRule⟩ := mem_internalSetModusPonensRules.mp hr
  obtain ⟨H, hH, q, hq, rfl⟩ := mem_prod_iff.mp hrBound
  simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hrRule
  apply kpair_mem_internalSetModusPonensRules.mpr
  exact ⟨⟨subset_trans (mem_power_iff.mp hH) hCD, hCD _ hq⟩, hrRule⟩

/-- Uniform soundness of this concrete rule set, including nonstandard
native sentence codes. No choice or external well-foundedness is used. -/
theorem internalSetModusPonensRules_sound (A C : V) :
    IsInternalSetRuleSoundOn A (internalSetModusPonensRules C) := by
  intro H q hRule hH
  exact (kpair_mem_internalSetModusPonensRules.mp hRule).2.sound hH

/-- A model of the specified native axioms rules out a native finite proof
of falsum using this rule set. This is not a claim about a full ZF calculus. -/
theorem internalSetRuleConsistent_modusPonens_of_model {A T C : V}
    (hT : internalSetModelsTheory A T) :
    InternalSetRuleConsistent T (internalSetModusPonensRules C) :=
  internalSetRuleConsistent_of_model hT (internalSetModusPonensRules_sound A C)

end LO.FirstOrder.SetTheory

