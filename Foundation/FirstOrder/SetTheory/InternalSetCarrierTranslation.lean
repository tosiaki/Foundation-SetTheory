module

public import Foundation.FirstOrder.SetTheory.InternalSetCarrierElimination

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

open scoped Classical

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem carrierTranslation_definable_if {m : ℕ}
    {P : (Fin m → V) → Prop} {f g : (Fin m → V) → V}
    (hP : Language.Definable ℒₛₑₜ P)
    (hf : Language.DefinableFunction ℒₛₑₜ f)
    (hg : Language.DefinableFunction ℒₛₑₜ g) :
    Language.DefinableFunction ℒₛₑₜ
      (fun w ↦ @ite V (P w) (Classical.propDecidable _) (f w) (g w)) := by
  have hR : Language.Definable ℒₛₑₜ (fun w : Fin (m + 1) → V ↦
      (P (w ·.succ) ∧ w 0 = f (w ·.succ)) ∨
        (¬ P (w ·.succ) ∧ w 0 = g (w ·.succ))) :=
    ((Language.Definable.retraction hP Fin.succ).and hf).or
      ((Language.Definable.retraction hP Fin.succ).not.and hg)
  apply Language.Definable.of_iff hR
  intro w
  change w 0 = (if P (w ·.succ) then f (w ·.succ) else g (w ·.succ)) ↔ _
  by_cases h : P (w ·.succ) <;> simp [h]

/-- Negative atomic carrier replacement is a fixed finite piece of
syntax, not a call to a recursive negation operation. -/
noncomputable def internalCarrierNAtom (k r t u : V) : V :=
  if t = internalSetFvar k then
    if r = (0 : V) ∧ u = internalSetFvar k then internalSetFalsum else internalSetVerum
  else if u = internalSetFvar k then
    if r = (1 : V) then internalSetFalsum else internalSetVerum
  else internalSetNRel r t u

instance internalCarrierNAtom.definable : ℒₛₑₜ-function₄[V] internalCarrierNAtom := by
  have hd : ℒₛₑₜ-relation₅[V] (fun z k r t u ↦
      (t = internalSetFvar k ∧ r = (0 : V) ∧ u = internalSetFvar k ∧ z = internalSetFalsum) ∨
      (t = internalSetFvar k ∧ ¬(r = (0 : V) ∧ u = internalSetFvar k) ∧ z = internalSetVerum) ∨
      (t ≠ internalSetFvar k ∧ u = internalSetFvar k ∧ r = (1 : V) ∧ z = internalSetFalsum) ∨
      (t ≠ internalSetFvar k ∧ u = internalSetFvar k ∧ r ≠ (1 : V) ∧ z = internalSetVerum) ∨
      (t ≠ internalSetFvar k ∧ u ≠ internalSetFvar k ∧ z = internalSetNRel r t u)) := by
    definability
  apply hd.of_iff
  intro w
  change w 0 = internalCarrierNAtom (w 1) (w 2) (w 3) (w 4) ↔ _
  unfold internalCarrierNAtom
  split_ifs <;> simp_all

/-- A total raw native syntax step. Atomic payload projections are fixed;
compound children are read from the supplied lower-rank graph. Quantifier
constructors are preserved literally. There is no bounded-formula parsing,
semantic truth test, or implicit recursive compiler call in this step. -/
noncomputable def internalSetCarrierTranslationStep (k p H : V) : V :=
  if kpair.π₁ p = (0 : V) then
    internalCarrierAtom k (kpair.π₁ (kpair.π₂ (kpair.π₂ p)))
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))) else
  if kpair.π₁ p = (1 : V) then
    internalCarrierNAtom k (kpair.π₁ (kpair.π₂ (kpair.π₂ p)))
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))) else
  if kpair.π₁ p = (2 : V) then internalSetVerum else
  if kpair.π₁ p = (3 : V) then internalSetFalsum else
  if kpair.π₁ p = (4 : V) then
    internalSetAnd (H ‘ (kpair.π₁ (kpair.π₂ p))) (H ‘ (kpair.π₂ (kpair.π₂ p))) else
  if kpair.π₁ p = (5 : V) then
    internalSetOr (H ‘ (kpair.π₁ (kpair.π₂ p))) (H ‘ (kpair.π₂ (kpair.π₂ p))) else
  if kpair.π₁ p = (6 : V) then internalSetAll (H ‘ (kpair.π₂ p)) else
  if kpair.π₁ p = (7 : V) then internalSetExs (H ‘ (kpair.π₂ p)) else ∅

instance internalSetCarrierTranslationStep.definable :
    ℒₛₑₜ-function₃[V] internalSetCarrierTranslationStep := by
  unfold internalSetCarrierTranslationStep
  apply carrierTranslation_definable_if (by definability)
  · exact Language.DefinableFunction₄.comp (F := internalCarrierAtom)
      (.projection 0) (by definability) (by definability) (by definability)
  · apply carrierTranslation_definable_if (by definability)
    · exact Language.DefinableFunction₄.comp (F := internalCarrierNAtom)
        (.projection 0) (by definability) (by definability) (by definability)
    · apply carrierTranslation_definable_if (by definability)
      · definability
      · apply carrierTranslation_definable_if (by definability)
        · definability
        · apply carrierTranslation_definable_if (by definability)
          · definability
          · apply carrierTranslation_definable_if (by definability)
            · definability
            · apply carrierTranslation_definable_if (by definability)
              · definability
              · apply carrierTranslation_definable_if (by definability) <;> definability

private theorem carrierTranslationStep_partial_definable (k : V) :
    ℒₛₑₜ-function₂[V] (internalSetCarrierTranslationStep k) :=
  Language.DefinableFunction₃.comp (.const k) (.projection 0) (.projection 1)

private theorem carrierTranslationStep_rel (k r t u H : V) :
    internalSetCarrierTranslationStep k (internalSetRel r t u) H =
      internalCarrierAtom k r t u := by
  simp [internalSetCarrierTranslationStep,internalSetRel]

private theorem carrierTranslationStep_nrel (k r t u H : V) :
    internalSetCarrierTranslationStep k (internalSetNRel r t u) H =
      internalCarrierNAtom k r t u := by
  simp [internalSetCarrierTranslationStep,internalSetNRel]

private theorem carrierTranslationStep_verum (k H : V) :
    internalSetCarrierTranslationStep k internalSetVerum H = internalSetVerum := by
  simp [internalSetCarrierTranslationStep,internalSetVerum]

private theorem carrierTranslationStep_falsum (k H : V) :
    internalSetCarrierTranslationStep k internalSetFalsum H = internalSetFalsum := by
  simp [internalSetCarrierTranslationStep,internalSetFalsum]

private theorem carrierTranslationStep_and (k p q H : V) :
    internalSetCarrierTranslationStep k (internalSetAnd p q) H =
      internalSetAnd (H ‘ p) (H ‘ q) := by
  simp [internalSetCarrierTranslationStep,internalSetAnd]

private theorem carrierTranslationStep_or (k p q H : V) :
    internalSetCarrierTranslationStep k (internalSetOr p q) H =
      internalSetOr (H ‘ p) (H ‘ q) := by
  simp [internalSetCarrierTranslationStep,internalSetOr]

private theorem carrierTranslationStep_all (k p H : V) :
    internalSetCarrierTranslationStep k (internalSetAll p) H =
      internalSetAll (H ‘ p) := by
  simp [internalSetCarrierTranslationStep,internalSetAll]

private theorem carrierTranslationStep_exs (k p H : V) :
    internalSetCarrierTranslationStep k (internalSetExs p) H =
      internalSetExs (H ‘ p) := by
  simp [internalSetCarrierTranslationStep,internalSetExs]

variable [V ⊧ₘ* 𝗭𝗙]

/-- The fixed negative piece agrees with native NNF negation on the
positive replacement, for every raw atom payload. -/
theorem internalCarrierNAtom_eq_neg (k r t u : V) :
    internalCarrierNAtom k r t u = internalSetNeg (internalCarrierAtom k r t u) := by
  unfold internalCarrierNAtom internalCarrierAtom
  split_ifs <;> simp only [internalSetNeg_verum,internalSetNeg_falsum,internalSetNeg_rel]

/-- A deterministic native carrier translation. Rank recursion is internal
to the ambient model, so native formula depths need not be standard. -/
noncomputable def internalSetCarrierTranslation (k p : V) : V :=
  rankRecursion (internalSetCarrierTranslationStep k)
    (by definability) p

instance internalSetCarrierTranslation.definable :
    ℒₛₑₜ-function₂[V] internalSetCarrierTranslation :=
  rankRecursion_parameter_definable internalSetCarrierTranslationStep
    internalSetCarrierTranslationStep.definable

private noncomputable def carrierTranslationHistory (k p : V) : V :=
  classFunctionRestriction (internalSetCarrierTranslation k) (by definability)
    (cumulativeHierarchy (rank p))

private theorem carrierTranslation_eq (k p : V) :
    internalSetCarrierTranslation k p =
      internalSetCarrierTranslationStep k p (carrierTranslationHistory k p) :=
  rankRecursion_eq (internalSetCarrierTranslationStep k)
    (carrierTranslationStep_partial_definable k) p

private theorem carrierTranslationHistory_value {k p c : V} (h : rank c ∈ rank p) :
    (carrierTranslationHistory k p) ‘ c = internalSetCarrierTranslation k c :=
  rankRecursion_history_value (internalSetCarrierTranslationStep k)
    (carrierTranslationStep_partial_definable k) h

@[simp] theorem internalSetCarrierTranslation_rel (k r t u : V) :
    internalSetCarrierTranslation k (internalSetRel r t u) =
      internalCarrierAtom k r t u := by
  rw [carrierTranslation_eq,carrierTranslationStep_rel]

@[simp] theorem internalSetCarrierTranslation_nrel (k r t u : V) :
    internalSetCarrierTranslation k (internalSetNRel r t u) =
      internalCarrierNAtom k r t u := by
  rw [carrierTranslation_eq,carrierTranslationStep_nrel]

@[simp] theorem internalSetCarrierTranslation_verum (k : V) :
    internalSetCarrierTranslation k (internalSetVerum : V) = internalSetVerum := by
  rw [carrierTranslation_eq,carrierTranslationStep_verum]

@[simp] theorem internalSetCarrierTranslation_falsum (k : V) :
    internalSetCarrierTranslation k (internalSetFalsum : V) = internalSetFalsum := by
  rw [carrierTranslation_eq,carrierTranslationStep_falsum]

@[simp] theorem internalSetCarrierTranslation_and (k p q : V) :
    internalSetCarrierTranslation k (internalSetAnd p q) =
      internalSetAnd (internalSetCarrierTranslation k p) (internalSetCarrierTranslation k q) := by
  rw [carrierTranslation_eq,carrierTranslationStep_and,
    carrierTranslationHistory_value (rank_lt_internalSetAnd_left p q),
    carrierTranslationHistory_value (rank_lt_internalSetAnd_right p q)]

@[simp] theorem internalSetCarrierTranslation_or (k p q : V) :
    internalSetCarrierTranslation k (internalSetOr p q) =
      internalSetOr (internalSetCarrierTranslation k p) (internalSetCarrierTranslation k q) := by
  rw [carrierTranslation_eq,carrierTranslationStep_or,
    carrierTranslationHistory_value (rank_lt_internalSetOr_left p q),
    carrierTranslationHistory_value (rank_lt_internalSetOr_right p q)]

@[simp] theorem internalSetCarrierTranslation_all (k p : V) :
    internalSetCarrierTranslation k (internalSetAll p) =
      internalSetAll (internalSetCarrierTranslation k p) := by
  rw [carrierTranslation_eq,carrierTranslationStep_all,
    carrierTranslationHistory_value (rank_lt_internalSetAll p)]

@[simp] theorem internalSetCarrierTranslation_exs (k p : V) :
    internalSetCarrierTranslation k (internalSetExs p) =
      internalSetExs (internalSetCarrierTranslation k p) := by
  rw [carrierTranslation_eq,carrierTranslationStep_exs,
    carrierTranslationHistory_value (rank_lt_internalSetExs p)]

end LO.FirstOrder.SetTheory

