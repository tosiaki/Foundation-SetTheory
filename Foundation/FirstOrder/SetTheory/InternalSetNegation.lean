module

public import Foundation.FirstOrder.SetTheory.RankRecursion
public import Foundation.FirstOrder.SetTheory.InternalSetSyntax
public import Foundation.FirstOrder.SetTheory.SetNumeralEquality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem definableFunction_if {k : ℕ}
    {P : (Fin k → V) → Prop} {f g : (Fin k → V) → V}
    (hP : Language.Definable ℒₛₑₜ P)
    (hf : Language.DefinableFunction ℒₛₑₜ f)
    (hg : Language.DefinableFunction ℒₛₑₜ g) :
    Language.DefinableFunction ℒₛₑₜ
      (fun w ↦ @ite V (P w) (Classical.propDecidable _) (f w) (g w)) := by
  classical
  have hR : Language.Definable ℒₛₑₜ (fun w : Fin (k + 1) → V ↦
      (P (w ·.succ) ∧ w 0 = f (w ·.succ)) ∨
        (¬ P (w ·.succ) ∧ w 0 = g (w ·.succ))) :=
    ((Language.Definable.retraction hP Fin.succ).and hf).or
      ((Language.Definable.retraction hP Fin.succ).not.and hg)
  apply Language.Definable.of_iff hR
  intro w
  change w 0 = (if P (w ·.succ) then f (w ·.succ) else g (w ·.succ)) ↔ _
  by_cases h : P (w ·.succ) <;> simp [h]

/-- The total native negation step. Atom payloads are kept intact, while
compound children are read from the lower-rank history. An unrecognized
outer constructor tag receives the empty-set default. -/
noncomputable def internalSetNegStep (p h : V) : V := by
  classical
  exact if kpair.π₁ p = (0 : V) then ⟨(1 : V), kpair.π₂ p⟩ₖ else
    if kpair.π₁ p = (1 : V) then ⟨(0 : V), kpair.π₂ p⟩ₖ else
    if kpair.π₁ p = (2 : V) then internalSetFalsum else
    if kpair.π₁ p = (3 : V) then internalSetVerum else
    if kpair.π₁ p = (4 : V) then
      internalSetOr (h ‘ (kpair.π₁ (kpair.π₂ p))) (h ‘ (kpair.π₂ (kpair.π₂ p))) else
    if kpair.π₁ p = (5 : V) then
      internalSetAnd (h ‘ (kpair.π₁ (kpair.π₂ p))) (h ‘ (kpair.π₂ (kpair.π₂ p))) else
    if kpair.π₁ p = (6 : V) then internalSetExs (h ‘ (kpair.π₂ p)) else
    if kpair.π₁ p = (7 : V) then internalSetAll (h ‘ (kpair.π₂ p)) else ∅

instance internalSetNegStep.definable : ℒₛₑₜ-function₂[V] internalSetNegStep := by
  unfold internalSetNegStep
  apply definableFunction_if (by definability)
  · definability
  · apply definableFunction_if (by definability)
    · definability
    · apply definableFunction_if (by definability)
      · definability
      · apply definableFunction_if (by definability)
        · definability
        · apply definableFunction_if (by definability)
          · definability
          · apply definableFunction_if (by definability)
            · definability
            · apply definableFunction_if (by definability)
              · definability
              · apply definableFunction_if (by definability)
                · definability
                · definability

private theorem negStep_rel (r t u h : V) :
    internalSetNegStep (internalSetRel r t u) h = internalSetNRel r t u := by
  simp [internalSetNegStep, internalSetRel, internalSetNRel]

private theorem negStep_nrel (r t u h : V) :
    internalSetNegStep (internalSetNRel r t u) h = internalSetRel r t u := by
  simp [internalSetNegStep, internalSetRel, internalSetNRel]

private theorem negStep_verum (h : V) :
    internalSetNegStep internalSetVerum h = internalSetFalsum := by
  simp [internalSetNegStep, internalSetVerum]

private theorem negStep_falsum (h : V) :
    internalSetNegStep internalSetFalsum h = internalSetVerum := by
  simp [internalSetNegStep, internalSetFalsum]

private theorem negStep_and (p q h : V) :
    internalSetNegStep (internalSetAnd p q) h = internalSetOr (h ‘ p) (h ‘ q) := by
  simp [internalSetNegStep, internalSetAnd]

private theorem negStep_or (p q h : V) :
    internalSetNegStep (internalSetOr p q) h = internalSetAnd (h ‘ p) (h ‘ q) := by
  simp [internalSetNegStep, internalSetOr]

private theorem negStep_all (p h : V) :
    internalSetNegStep (internalSetAll p) h = internalSetExs (h ‘ p) := by
  simp [internalSetNegStep, internalSetAll]

private theorem negStep_exs (p h : V) :
    internalSetNegStep (internalSetExs p) h = internalSetAll (h ‘ p) := by
  simp [internalSetNegStep, internalSetExs]

variable [V ⊧ₘ* 𝗭𝗙]

/-- Uniform native negation, defined by internal rank recursion. Its
definition does not recurse externally over the elements of the model. -/
noncomputable def internalSetNeg (p : V) : V :=
  rankRecursion internalSetNegStep internalSetNegStep.definable p

instance internalSetNeg.definable : ℒₛₑₜ-function₁[V] internalSetNeg :=
  rankRecursion.definable internalSetNegStep internalSetNegStep.definable

private noncomputable def internalSetNegHistory (p : V) : V :=
  classFunctionRestriction internalSetNeg internalSetNeg.definable (cumulativeHierarchy (rank p))

private theorem internalSetNeg_eq (p : V) :
    internalSetNeg p = internalSetNegStep p (internalSetNegHistory p) :=
  rankRecursion_eq internalSetNegStep internalSetNegStep.definable p

private theorem negHistory_value {p c : V} (h : rank c ∈ rank p) :
    (internalSetNegHistory p) ‘ c = internalSetNeg c :=
  rankRecursion_history_value internalSetNegStep internalSetNegStep.definable h

@[simp] theorem internalSetNeg_rel (r t u : V) :
    internalSetNeg (internalSetRel r t u) = internalSetNRel r t u := by
  rw [internalSetNeg_eq, negStep_rel]

@[simp] theorem internalSetNeg_nrel (r t u : V) :
    internalSetNeg (internalSetNRel r t u) = internalSetRel r t u := by
  rw [internalSetNeg_eq, negStep_nrel]

@[simp] theorem internalSetNeg_verum : internalSetNeg (internalSetVerum : V) = internalSetFalsum := by
  rw [internalSetNeg_eq, negStep_verum]

@[simp] theorem internalSetNeg_falsum : internalSetNeg (internalSetFalsum : V) = internalSetVerum := by
  rw [internalSetNeg_eq, negStep_falsum]

@[simp] theorem internalSetNeg_and (p q : V) :
    internalSetNeg (internalSetAnd p q) = internalSetOr (internalSetNeg p) (internalSetNeg q) := by
  rw [internalSetNeg_eq, negStep_and,
    negHistory_value (rank_lt_internalSetAnd_left p q),
    negHistory_value (rank_lt_internalSetAnd_right p q)]

@[simp] theorem internalSetNeg_or (p q : V) :
    internalSetNeg (internalSetOr p q) = internalSetAnd (internalSetNeg p) (internalSetNeg q) := by
  rw [internalSetNeg_eq, negStep_or,
    negHistory_value (rank_lt_internalSetOr_left p q),
    negHistory_value (rank_lt_internalSetOr_right p q)]

@[simp] theorem internalSetNeg_all (p : V) :
    internalSetNeg (internalSetAll p) = internalSetExs (internalSetNeg p) := by
  rw [internalSetNeg_eq, negStep_all, negHistory_value (rank_lt_internalSetAll p)]

@[simp] theorem internalSetNeg_exs (p : V) :
    internalSetNeg (internalSetExs p) = internalSetAll (internalSetNeg p) := by
  rw [internalSetNeg_eq, negStep_exs, negHistory_value (rank_lt_internalSetExs p)]

/-- On quotations, the uniform native operation agrees with the existing
external NNF negation. This is a compatibility theorem, not its definition. -/
theorem internalSetNeg_quoteFormula {ξ : Type*} (freeCode : ξ → V) {n : ℕ}
    (φ : Semiformula ℒₛₑₜ ξ n) :
    internalSetNeg (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode φ) =
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode (∼φ) := by
  induction φ with
  | rel r v => cases r <;> exact internalSetNeg_rel _ _ _
  | nrel r v => cases r <;> exact internalSetNeg_nrel _ _ _
  | verum => exact internalSetNeg_verum
  | falsum => exact internalSetNeg_falsum
  | and φ ψ ihφ ihψ =>
    change internalSetNeg (internalSetAnd _ _) = internalSetOr _ _
    rw [internalSetNeg_and, ihφ, ihψ]
    simp only [Semiformula.neg_eq]
  | or φ ψ ihφ ihψ =>
    change internalSetNeg (internalSetOr _ _) = internalSetAnd _ _
    rw [internalSetNeg_or, ihφ, ihψ]
    simp only [Semiformula.neg_eq]
  | all φ ih =>
    change internalSetNeg (internalSetAll _) = internalSetExs _
    rw [internalSetNeg_all, ih]
    simp only [Semiformula.neg_eq]
  | exs φ ih =>
    change internalSetNeg (internalSetExs _) = internalSetAll _
    rw [internalSetNeg_exs, ih]
    simp only [Semiformula.neg_eq]

@[simp] theorem internalSetNeg_quoteSetSentence (σ : Sentence ℒₛₑₜ) :
    internalSetNeg (SetSyntaxQuotation.quoteSetSentence (V := V) σ) =
      SetSyntaxQuotation.quoteSetSentence (∼σ) :=
  internalSetNeg_quoteFormula Empty.elim σ

end LO.FirstOrder.SetTheory
