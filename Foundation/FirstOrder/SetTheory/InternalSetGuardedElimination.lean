module

public import Foundation.FirstOrder.SetTheory.InternalSetDeterministicAtomicElimination
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionIteration
public import Foundation.FirstOrder.SetTheory.RankRecursion
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

open scoped Classical

/-- Hole, ordinary names, initial context, and operation argument terms.
No syntax program or evaluator is encoded as an element of the seed. -/
noncomputable def internalSetGuardedEliminationSeed (s X n t : V) : V :=
  ⟨s,⟨X,⟨n,t⟩ₖ⟩ₖ⟩ₖ

instance internalSetGuardedEliminationSeed.definable :
    ℒₛₑₜ-function₄[V] internalSetGuardedEliminationSeed := by
  unfold internalSetGuardedEliminationSeed
  definability

/-- Native context after d binder lifts. The unused initial bound map
is empty; the operation argument map is carried in the free-map slot. -/
noncomputable def internalSetGuardedEliminationContextAt (q d : V) : V :=
  internalSetSubstContextAt (kpair.π₁ (kpair.π₂ q))
    (kpair.π₁ (kpair.π₂ (kpair.π₂ q))) ∅
    (kpair.π₂ (kpair.π₂ (kpair.π₂ q))) d

noncomputable def internalSetGuardedEliminationTermsAt (q d : V) : V :=
  internalSetSubstFreeAt (kpair.π₁ (kpair.π₂ q))
    (kpair.π₁ (kpair.π₂ (kpair.π₂ q))) ∅
    (kpair.π₂ (kpair.π₂ (kpair.π₂ q))) d

instance internalSetGuardedEliminationContextAt.definable :
    ℒₛₑₜ-function₂[V] internalSetGuardedEliminationContextAt := by
  unfold internalSetGuardedEliminationContextAt
  exact Language.DefinableFunction₅.comp (F := internalSetSubstContextAt)
    (by definability) (by definability) (.const ∅) (by definability) (.projection 1)

instance internalSetGuardedEliminationTermsAt.definable :
    ℒₛₑₜ-function₂[V] internalSetGuardedEliminationTermsAt := by
  unfold internalSetGuardedEliminationTermsAt
  exact Language.DefinableFunction₅.comp (F := internalSetSubstFreeAt)
    (by definability) (by definability) (.const ∅) (by definability) (.projection 1)

@[simp] theorem internalSetGuardedEliminationContextAt_zero (q : V) :
    internalSetGuardedEliminationContextAt q 0 = kpair.π₁ (kpair.π₂ (kpair.π₂ q)) := by
  simp only [internalSetGuardedEliminationContextAt,internalSetSubstContextAt_zero]

@[simp] theorem internalSetGuardedEliminationTermsAt_zero (q : V) :
    internalSetGuardedEliminationTermsAt q 0 = kpair.π₂ (kpair.π₂ (kpair.π₂ q)) := by
  simp only [internalSetGuardedEliminationTermsAt,internalSetSubstFreeAt_zero]

theorem internalSetGuardedEliminationContextAt_succ (q : V) {d : V} (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationContextAt q (succ d) =
      succ (internalSetGuardedEliminationContextAt q d) :=
  internalSetSubstContextAt_succ _ _ _ _ hd

theorem internalSetGuardedEliminationTermsAt_succ (q : V) {d : V} (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationTermsAt q (succ d) =
      internalSetShiftMap (kpair.π₁ (kpair.π₂ q))
        (internalSetGuardedEliminationContextAt q d)
        (internalSetGuardedEliminationTermsAt q d) :=
  internalSetSubstFreeAt_succ _ _ _ _ hd

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem guardedElimination_definable_if {m : ℕ}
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

/-- The raw guarded fold. Binary reads are at d; guarded quantifiers
read only their right body (three second projections) at succ d.
The guard is retained literally unless its RHS is the operation hole.
Malformed raw inputs have explicit totalized behavior but no grammar
claim. In particular the guard itself is never recursively compiled. -/
noncomputable def internalSetGuardedEliminationStepAt (E : V → V → V → V → V)
    (q p H d : V) : V :=
  if kpair.π₁ p = (0 : V) then
    internalSetEnumeratorAtom E (kpair.π₁ q) (kpair.π₁ (kpair.π₂ q))
      (internalSetGuardedEliminationContextAt q d)
      (kpair.π₁ (kpair.π₂ (kpair.π₂ p)))
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))))
      (internalSetGuardedEliminationTermsAt q d) else
  if kpair.π₁ p = (1 : V) then
    internalSetEnumeratorNAtom E (kpair.π₁ q) (kpair.π₁ (kpair.π₂ q))
      (internalSetGuardedEliminationContextAt q d)
      (kpair.π₁ (kpair.π₂ (kpair.π₂ p)))
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))))
      (internalSetGuardedEliminationTermsAt q d) else
  if kpair.π₁ p = (2 : V) then internalSetVerum else
  if kpair.π₁ p = (3 : V) then internalSetFalsum else
  if kpair.π₁ p = (4 : V) then
    internalSetAnd ((H ‘ (kpair.π₁ (kpair.π₂ p))) ‘ d)
      ((H ‘ (kpair.π₂ (kpair.π₂ p))) ‘ d) else
  if kpair.π₁ p = (5 : V) then
    internalSetOr ((H ‘ (kpair.π₁ (kpair.π₂ p))) ‘ d)
      ((H ‘ (kpair.π₂ (kpair.π₂ p))) ‘ d) else
  if kpair.π₁ p = (6 : V) then
    let guard := kpair.π₁ (kpair.π₂ (kpair.π₂ p))
    let body := (H ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))) ‘ (succ d)
    if kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ guard)))) =
        internalSetFvar (kpair.π₁ q) then
      internalSetEnumeratorBall E (kpair.π₁ (kpair.π₂ q))
        (internalSetGuardedEliminationContextAt q d) (internalSetGuardedEliminationTermsAt q d) body
    else internalSetAll (internalSetOr guard body) else
  if kpair.π₁ p = (7 : V) then
    let guard := kpair.π₁ (kpair.π₂ (kpair.π₂ p))
    let body := (H ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))) ‘ (succ d)
    if kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ guard)))) =
        internalSetFvar (kpair.π₁ q) then
      E (kpair.π₁ (kpair.π₂ q))
        (internalSetGuardedEliminationContextAt q d) (internalSetGuardedEliminationTermsAt q d) body
    else internalSetExs (internalSetAnd guard body) else ∅

instance internalSetGuardedEliminationStepAt.definable (E : V → V → V → V → V)
    [ℒₛₑₜ-function₄[V] E] :
    ℒₛₑₜ-function₄[V] (internalSetGuardedEliminationStepAt E) := by
  have hQ : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 4 → V ↦ kpair.π₁ (w 0)) :=
    Language.DefinableFunction₁.comp (F := kpair.π₁) (.projection 0)
  have hX : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 4 → V ↦ kpair.π₁ (kpair.π₂ (w 0))) :=
    Language.DefinableFunction₁.comp (F := kpair.π₁)
      (Language.DefinableFunction₁.comp (F := kpair.π₂) (.projection 0))
  have hN : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 4 → V ↦ internalSetGuardedEliminationContextAt (w 0) (w 3)) :=
    Language.DefinableFunction₂.comp (F := internalSetGuardedEliminationContextAt) (.projection 0) (.projection 3)
  have hT : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 4 → V ↦ internalSetGuardedEliminationTermsAt (w 0) (w 3)) :=
    Language.DefinableFunction₂.comp (F := internalSetGuardedEliminationTermsAt) (.projection 0) (.projection 3)
  have hRest : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 4 → V ↦ kpair.π₂ (kpair.π₂ (w 1))) :=
    Language.DefinableFunction₁.comp (F := kpair.π₂)
      (Language.DefinableFunction₁.comp (F := kpair.π₂) (.projection 1))
  have hR : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 4 → V ↦ kpair.π₁ (kpair.π₂ (kpair.π₂ (w 1)))) :=
    Language.DefinableFunction₁.comp (F := kpair.π₁) hRest
  have hTail : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 4 → V ↦ kpair.π₂ (kpair.π₂ (kpair.π₂ (w 1)))) :=
    Language.DefinableFunction₁.comp (F := kpair.π₂) hRest
  have hZ : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 4 → V ↦ kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (w 1))))) :=
    Language.DefinableFunction₁.comp (F := kpair.π₁) hTail
  have hU : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 4 → V ↦ kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ (w 1)))))) :=
    Language.DefinableFunction₁.comp (F := kpair.π₁)
      (Language.DefinableFunction₁.comp (F := kpair.π₂) hTail)
  let args : Fin 7 → (Fin 4 → V) → V := ![
    (fun w ↦ kpair.π₁ (w 0)),(fun w ↦ kpair.π₁ (kpair.π₂ (w 0))),
    (fun w ↦ internalSetGuardedEliminationContextAt (w 0) (w 3)),
    (fun w ↦ kpair.π₁ (kpair.π₂ (kpair.π₂ (w 1)))),
    (fun w ↦ kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (w 1))))),
    (fun w ↦ kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ (w 1)))))),
    (fun w ↦ internalSetGuardedEliminationTermsAt (w 0) (w 3))]
  have hArgs : ∀ i, Language.DefinableFunction ℒₛₑₜ (args i) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hQ,hX,hN,hR,hZ,hU,hT,fun i ↦ Fin.elim0 i⟩
  have hAtom := Language.DefinableFunction.substitution (f := args)
    (internalSetEnumeratorAtom.definable E) hArgs
  have hNAtom := Language.DefinableFunction.substitution (f := args)
    (internalSetEnumeratorNAtom.definable E) hArgs
  have hTag (j : ℕ) : Language.Definable ℒₛₑₜ
      (fun w : Fin 4 → V ↦ kpair.π₁ (w 1) = (j : V)) :=
    Language.DefinableRel.comp (P := Eq)
      (Language.DefinableFunction₁.comp (F := kpair.π₁) (.projection 1)) (.const (j : V))
  have hLeft : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 4 → V ↦ value (value (w 2) (kpair.π₁ (kpair.π₂ (w 1)))) (w 3)) :=
    Language.DefinableFunction₂.comp (F := value)
      (Language.DefinableFunction₂.comp (F := value) (.projection 2)
        (Language.DefinableFunction₁.comp (F := kpair.π₁)
          (Language.DefinableFunction₁.comp (F := kpair.π₂) (.projection 1))))
      (.projection 3)
  have hRight : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 4 → V ↦ value (value (w 2) (kpair.π₂ (kpair.π₂ (w 1)))) (w 3)) :=
    Language.DefinableFunction₂.comp (F := value)
      (Language.DefinableFunction₂.comp (F := value) (.projection 2) hRest) (.projection 3)
  have hBody : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 4 → V ↦ value (value (w 2) (kpair.π₂ (kpair.π₂ (kpair.π₂ (w 1))))) (succ (w 3))) :=
    Language.DefinableFunction₂.comp (F := value)
      (Language.DefinableFunction₂.comp (F := value) (.projection 2) hTail)
      (Language.DefinableFunction₁.comp (F := succ) (.projection 3))
  have hHole : Language.Definable ℒₛₑₜ
      (fun w : Fin 4 → V ↦
        let g := kpair.π₁ (kpair.π₂ (kpair.π₂ (w 1)))
        kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ g)))) =
          internalSetFvar (kpair.π₁ (w 0))) :=
    Language.DefinableRel.comp (P := Eq)
      (Language.DefinableFunction₁.comp (F := kpair.π₁)
        (Language.DefinableFunction₁.comp (F := kpair.π₂)
          (Language.DefinableFunction₁.comp (F := kpair.π₂)
            (Language.DefinableFunction₁.comp (F := kpair.π₂)
              (Language.DefinableFunction₁.comp (F := kpair.π₂) hR)))))
      (Language.DefinableFunction₁.comp (F := internalSetFvar) hQ)
  unfold internalSetGuardedEliminationStepAt
  apply guardedElimination_definable_if (hTag 0)
  · exact hAtom
  · apply guardedElimination_definable_if (hTag 1)
    · exact hNAtom
    · apply guardedElimination_definable_if (hTag 2)
      · exact .const _
      · apply guardedElimination_definable_if (hTag 3)
        · exact .const _
        · apply guardedElimination_definable_if (hTag 4)
          · exact Language.DefinableFunction₂.comp (F := internalSetAnd) hLeft hRight
          · apply guardedElimination_definable_if (hTag 5)
            · exact Language.DefinableFunction₂.comp (F := internalSetOr) hLeft hRight
            · apply guardedElimination_definable_if (hTag 6)
              · apply guardedElimination_definable_if hHole
                · exact Language.DefinableFunction₄.comp (F := internalSetEnumeratorBall E) hX hN hT hBody
                · exact Language.DefinableFunction₁.comp (F := internalSetAll)
                    (Language.DefinableFunction₂.comp (F := internalSetOr) hR hBody)
              · apply guardedElimination_definable_if (hTag 7)
                · apply guardedElimination_definable_if hHole
                  · exact Language.DefinableFunction₄.comp (F := E) hX hN hT hBody
                  · exact Language.DefinableFunction₁.comp (F := internalSetExs)
                      (Language.DefinableFunction₂.comp (F := internalSetAnd) hR hBody)
                · exact .const ∅

variable (E : V → V → V → V → V) [ℒₛₑₜ-function₄[V] E]

/-- The full depth table is used for native rank recursion only.
Finite certificates must later retain only requested child/depth reads. -/
noncomputable def internalSetGuardedEliminationStep (q p H : V) : V :=
  classFunctionRestriction (internalSetGuardedEliminationStepAt E q p H)
    (Language.DefinableFunction₄.comp (F := internalSetGuardedEliminationStepAt E)
      (.const q) (.const p) (.const H) (.projection 0)) ω

instance internalSetGuardedEliminationStep.definable :
    ℒₛₑₜ-function₃[V] (internalSetGuardedEliminationStep E) := by
  have hStep : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 6 → V ↦ internalSetGuardedEliminationStepAt E (w 3) (w 4) (w 5) (w 0)) :=
    Language.DefinableFunction₄.comp (F := internalSetGuardedEliminationStepAt E)
      (.projection 3) (.projection 4) (.projection 5) (.projection 0)
  have hd : ℒₛₑₜ-relation₄[V] (fun z q p H ↦ ∀ x,
      x ∈ z ↔ ∃ d ∈ (ω : V), x = ⟨d,internalSetGuardedEliminationStepAt E q p H d⟩ₖ) := by
    definability
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff,internalSetGuardedEliminationStep,mem_classFunctionRestriction]
  rfl

noncomputable def internalSetGuardedEliminationTable (q p : V) : V :=
  rankRecursion (internalSetGuardedEliminationStep E q) (by definability) p

instance internalSetGuardedEliminationTable.definable :
    ℒₛₑₜ-function₂[V] (internalSetGuardedEliminationTable E) :=
  rankRecursion_parameter_definable (internalSetGuardedEliminationStep E)
    (internalSetGuardedEliminationStep.definable E)

/-- Exact lower-rank formula history; its values are depth tables. -/
noncomputable def internalSetGuardedEliminationHistory (q p : V) : V :=
  classFunctionRestriction (internalSetGuardedEliminationTable E q) (by definability)
    (cumulativeHierarchy (rank p))

theorem internalSetGuardedEliminationTable_eq (q p : V) :
    internalSetGuardedEliminationTable E q p =
      internalSetGuardedEliminationStep E q p (internalSetGuardedEliminationHistory E q p) :=
  rankRecursion_eq (internalSetGuardedEliminationStep E q) (by definability) p

theorem internalSetGuardedEliminationHistory_value {q p c : V} (h : rank c ∈ rank p) :
    (internalSetGuardedEliminationHistory E q p) ‘ c = internalSetGuardedEliminationTable E q c :=
  rankRecursion_history_value (internalSetGuardedEliminationStep E q) (by definability) h

noncomputable def internalSetGuardedEliminationPackedAt (q d p : V) : V :=
  (internalSetGuardedEliminationTable E q p) ‘ d

instance internalSetGuardedEliminationPackedAt.definable :
    ℒₛₑₜ-function₃[V] (internalSetGuardedEliminationPackedAt E) := by
  unfold internalSetGuardedEliminationPackedAt
  exact Language.DefinableFunction₂.comp (F := value)
    (Language.DefinableFunction₂.comp (F := internalSetGuardedEliminationTable E)
      (.projection 0) (.projection 2)) (.projection 1)

theorem internalSetGuardedEliminationPackedAt_eq {q d p : V} (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationPackedAt E q d p =
      internalSetGuardedEliminationStepAt E q p (internalSetGuardedEliminationHistory E q p) d := by
  unfold internalSetGuardedEliminationPackedAt
  rw [internalSetGuardedEliminationTable_eq]
  unfold internalSetGuardedEliminationStep
  exact value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hd,rfl⟩)

noncomputable def internalSetGuardedEliminationAt (s X n t d p : V) : V :=
  internalSetGuardedEliminationPackedAt E (internalSetGuardedEliminationSeed s X n t) d p

instance internalSetGuardedEliminationAt.definable :
    Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 6 → V ↦ internalSetGuardedEliminationAt E (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)) := by
  unfold internalSetGuardedEliminationAt
  exact Language.DefinableFunction₃.comp (F := internalSetGuardedEliminationPackedAt E)
    (Language.DefinableFunction₄.comp (F := internalSetGuardedEliminationSeed)
      (.projection 0) (.projection 1) (.projection 2) (.projection 3))
    (.projection 4) (.projection 5)

theorem internalSetGuardedEliminationAt_parameter_definable (s X n t : V) :
    ℒₛₑₜ-function₂[V] (internalSetGuardedEliminationAt E s X n t) :=
  Language.DefinableFunction₃.comp (F := internalSetGuardedEliminationPackedAt E)
    (.const (internalSetGuardedEliminationSeed s X n t)) (.projection 0) (.projection 1)

/-- The requested output is depth zero, never the whole omega table. -/
noncomputable def internalSetGuardedElimination (s X n t p : V) : V :=
  internalSetGuardedEliminationAt E s X n t 0 p

instance internalSetGuardedElimination.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalSetGuardedElimination E) := by
  unfold internalSetGuardedElimination internalSetGuardedEliminationAt
  exact Language.DefinableFunction₃.comp (F := internalSetGuardedEliminationPackedAt E)
    (Language.DefinableFunction₄.comp (F := internalSetGuardedEliminationSeed)
      (.projection 0) (.projection 1) (.projection 2) (.projection 3))
    (.const 0) (.projection 4)

omit [ℒₛₑₜ-function₄[V] E] in
private theorem guardedStep_rel (q r z u H d : V) :
    internalSetGuardedEliminationStepAt E q (internalSetRel r z u) H d =
      internalSetEnumeratorAtom E (kpair.π₁ q) (kpair.π₁ (kpair.π₂ q))
        (internalSetGuardedEliminationContextAt q d) r z u (internalSetGuardedEliminationTermsAt q d) := by
  simp [internalSetGuardedEliminationStepAt,internalSetRel]

omit [ℒₛₑₜ-function₄[V] E] in
private theorem guardedStep_nrel (q r z u H d : V) :
    internalSetGuardedEliminationStepAt E q (internalSetNRel r z u) H d =
      internalSetEnumeratorNAtom E (kpair.π₁ q) (kpair.π₁ (kpair.π₂ q))
        (internalSetGuardedEliminationContextAt q d) r z u (internalSetGuardedEliminationTermsAt q d) := by
  simp [internalSetGuardedEliminationStepAt,internalSetNRel]

omit [ℒₛₑₜ-function₄[V] E] in
private theorem guardedStep_and (q p r H d : V) :
    internalSetGuardedEliminationStepAt E q (internalSetAnd p r) H d =
      internalSetAnd ((H ‘ p) ‘ d) ((H ‘ r) ‘ d) := by
  simp [internalSetGuardedEliminationStepAt,internalSetAnd]

omit [ℒₛₑₜ-function₄[V] E] in
private theorem guardedStep_or (q p r H d : V) :
    internalSetGuardedEliminationStepAt E q (internalSetOr p r) H d =
      internalSetOr ((H ‘ p) ‘ d) ((H ‘ r) ‘ d) := by
  simp [internalSetGuardedEliminationStepAt,internalSetOr]

@[simp] theorem internalSetGuardedEliminationAt_rel {s X n t d r z u : V}
    (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationAt E s X n t d (internalSetRel r z u) =
      internalSetEnumeratorAtom E s X
        (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d)
        r z u (internalSetGuardedEliminationTermsAt (internalSetGuardedEliminationSeed s X n t) d) := by
  rw [internalSetGuardedEliminationAt,internalSetGuardedEliminationPackedAt_eq E hd,guardedStep_rel]
  simp only [internalSetGuardedEliminationSeed,kpair.π₁_kpair,kpair.π₂_kpair]

@[simp] theorem internalSetGuardedEliminationAt_nrel {s X n t d r z u : V}
    (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationAt E s X n t d (internalSetNRel r z u) =
      internalSetEnumeratorNAtom E s X
        (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d)
        r z u (internalSetGuardedEliminationTermsAt (internalSetGuardedEliminationSeed s X n t) d) := by
  rw [internalSetGuardedEliminationAt,internalSetGuardedEliminationPackedAt_eq E hd,guardedStep_nrel]
  simp only [internalSetGuardedEliminationSeed,kpair.π₁_kpair,kpair.π₂_kpair]

@[simp] theorem internalSetGuardedEliminationAt_verum {s X n t d : V} (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationAt E s X n t d internalSetVerum = internalSetVerum := by
  rw [internalSetGuardedEliminationAt,internalSetGuardedEliminationPackedAt_eq E hd]
  simp [internalSetGuardedEliminationStepAt,internalSetVerum]

@[simp] theorem internalSetGuardedEliminationAt_falsum {s X n t d : V} (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationAt E s X n t d internalSetFalsum = internalSetFalsum := by
  rw [internalSetGuardedEliminationAt,internalSetGuardedEliminationPackedAt_eq E hd]
  simp [internalSetGuardedEliminationStepAt,internalSetFalsum]

@[simp] theorem internalSetGuardedEliminationAt_and {s X n t d p r : V}
    (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationAt E s X n t d (internalSetAnd p r) =
      internalSetAnd (internalSetGuardedEliminationAt E s X n t d p)
        (internalSetGuardedEliminationAt E s X n t d r) := by
  rw [internalSetGuardedEliminationAt,internalSetGuardedEliminationPackedAt_eq E hd]
  rw [guardedStep_and,internalSetGuardedEliminationHistory_value E (rank_lt_internalSetAnd_left p r),
    internalSetGuardedEliminationHistory_value E (rank_lt_internalSetAnd_right p r)]
  rfl

@[simp] theorem internalSetGuardedEliminationAt_or {s X n t d p r : V}
    (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationAt E s X n t d (internalSetOr p r) =
      internalSetOr (internalSetGuardedEliminationAt E s X n t d p)
        (internalSetGuardedEliminationAt E s X n t d r) := by
  rw [internalSetGuardedEliminationAt,internalSetGuardedEliminationPackedAt_eq E hd]
  rw [guardedStep_or,internalSetGuardedEliminationHistory_value E (rank_lt_internalSetOr_left p r),
    internalSetGuardedEliminationHistory_value E (rank_lt_internalSetOr_right p r)]
  rfl

omit [ℒₛₑₜ-function₄[V] E] in
private theorem guardedStep_membershipBall (q u p H d : V) :
    internalSetGuardedEliminationStepAt E q (internalSetMembershipBall u p) H d =
      if internalSetTermShift u = internalSetFvar (kpair.π₁ q) then
        internalSetEnumeratorBall E (kpair.π₁ (kpair.π₂ q))
          (internalSetGuardedEliminationContextAt q d) (internalSetGuardedEliminationTermsAt q d)
          ((H ‘ p) ‘ (succ d))
      else internalSetMembershipBall u ((H ‘ p) ‘ (succ d)) := by
  simp [internalSetGuardedEliminationStepAt,internalSetMembershipBall,
    internalSetAll,internalSetOr,internalSetNRel]

omit [ℒₛₑₜ-function₄[V] E] in
private theorem guardedStep_membershipBex (q u p H d : V) :
    internalSetGuardedEliminationStepAt E q (internalSetMembershipBex u p) H d =
      if internalSetTermShift u = internalSetFvar (kpair.π₁ q) then
        E (kpair.π₁ (kpair.π₂ q))
          (internalSetGuardedEliminationContextAt q d) (internalSetGuardedEliminationTermsAt q d)
          ((H ‘ p) ‘ (succ d))
      else internalSetMembershipBex u ((H ‘ p) ‘ (succ d)) := by
  simp [internalSetGuardedEliminationStepAt,internalSetMembershipBex,
    internalSetExs,internalSetAnd,internalSetRel]

theorem internalSetGuardedEliminationAt_membershipBall {s X n t d u p : V}
    (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationAt E s X n t d (internalSetMembershipBall u p) =
      if internalSetTermShift u = internalSetFvar s then
        internalSetEnumeratorBall E X
          (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d)
          (internalSetGuardedEliminationTermsAt (internalSetGuardedEliminationSeed s X n t) d)
          (internalSetGuardedEliminationAt E s X n t (succ d) p)
      else internalSetMembershipBall u (internalSetGuardedEliminationAt E s X n t (succ d) p) := by
  rw [internalSetGuardedEliminationAt,internalSetGuardedEliminationPackedAt_eq E hd,
    guardedStep_membershipBall,internalSetGuardedEliminationHistory_value E (rank_lt_internalSetMembershipBall_body u p)]
  simp only [internalSetGuardedEliminationSeed,kpair.π₁_kpair,kpair.π₂_kpair]
  rfl

theorem internalSetGuardedEliminationAt_membershipBex {s X n t d u p : V}
    (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationAt E s X n t d (internalSetMembershipBex u p) =
      if internalSetTermShift u = internalSetFvar s then
        E X
          (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d)
          (internalSetGuardedEliminationTermsAt (internalSetGuardedEliminationSeed s X n t) d)
          (internalSetGuardedEliminationAt E s X n t (succ d) p)
      else internalSetMembershipBex u (internalSetGuardedEliminationAt E s X n t (succ d) p) := by
  rw [internalSetGuardedEliminationAt,internalSetGuardedEliminationPackedAt_eq E hd,
    guardedStep_membershipBex,internalSetGuardedEliminationHistory_value E (rank_lt_internalSetMembershipBex_body u p)]
  simp only [internalSetGuardedEliminationSeed,kpair.π₁_kpair,kpair.π₂_kpair]
  rfl

end LO.FirstOrder.SetTheory

