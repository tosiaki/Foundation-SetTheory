module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionIteration
public import Foundation.FirstOrder.SetTheory.RankRecursion
public import Foundation.FirstOrder.SetTheory.SetNumeralEquality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def internalSetSubstBoundPackedAt (s k : V) : V :=
  internalSetSubstBoundAt (kpair.π₁ s) (kpair.π₁ (kpair.π₂ s))
    (kpair.π₁ (kpair.π₂ (kpair.π₂ s))) (kpair.π₂ (kpair.π₂ (kpair.π₂ s))) k

instance internalSetSubstBoundPackedAt.definable : ℒₛₑₜ-function₂[V] internalSetSubstBoundPackedAt :=
  Language.DefinableFunction₅.comp (F := internalSetSubstBoundAt)
    (by definability) (by definability) (by definability) (by definability)
    (Language.DefinableFunction.projection 1)

noncomputable def internalSetSubstFreePackedAt (s k : V) : V :=
  internalSetSubstFreeAt (kpair.π₁ s) (kpair.π₁ (kpair.π₂ s))
    (kpair.π₁ (kpair.π₂ (kpair.π₂ s))) (kpair.π₂ (kpair.π₂ (kpair.π₂ s))) k

instance internalSetSubstFreePackedAt.definable : ℒₛₑₜ-function₂[V] internalSetSubstFreePackedAt :=
  Language.DefinableFunction₅.comp (F := internalSetSubstFreeAt)
    (by definability) (by definability) (by definability) (by definability)
    (Language.DefinableFunction.projection 1)

noncomputable def internalSetSubstTermPackedAt (s k t : V) : V :=
  internalSetTermSubst (internalSetSubstBoundPackedAt s k) (internalSetSubstFreePackedAt s k) t

instance internalSetSubstTermPackedAt.definable : ℒₛₑₜ-function₃[V] internalSetSubstTermPackedAt := by
  unfold internalSetSubstTermPackedAt
  exact Language.DefinableFunction₃.comp (F := internalSetTermSubst)
    (Language.DefinableFunction₂.comp (F := internalSetSubstBoundPackedAt)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1))
    (Language.DefinableFunction₂.comp (F := internalSetSubstFreePackedAt)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1))
    (Language.DefinableFunction.projection 2)

/-- One native substitution step at a binder depth. Recursive children are
native depth tables supplied by the lower-rank history. -/
noncomputable def internalSetSubstStepAt (s p h k : V) : V := by
  classical
  exact if kpair.π₁ p = (0 : V) then
      internalSetRel (kpair.π₁ (kpair.π₂ (kpair.π₂ p)))
        (internalSetSubstTermPackedAt s k (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))))
        (internalSetSubstTermPackedAt s k (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))))) else
    if kpair.π₁ p = (1 : V) then
      internalSetNRel (kpair.π₁ (kpair.π₂ (kpair.π₂ p)))
        (internalSetSubstTermPackedAt s k (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))))
        (internalSetSubstTermPackedAt s k (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))))) else
    if kpair.π₁ p = (2 : V) then internalSetVerum else
    if kpair.π₁ p = (3 : V) then internalSetFalsum else
    if kpair.π₁ p = (4 : V) then
      internalSetAnd ((h ‘ (kpair.π₁ (kpair.π₂ p))) ‘ k)
        ((h ‘ (kpair.π₂ (kpair.π₂ p))) ‘ k) else
    if kpair.π₁ p = (5 : V) then
      internalSetOr ((h ‘ (kpair.π₁ (kpair.π₂ p))) ‘ k)
        ((h ‘ (kpair.π₂ (kpair.π₂ p))) ‘ k) else
    if kpair.π₁ p = (6 : V) then internalSetAll ((h ‘ (kpair.π₂ p)) ‘ (succ k)) else
    if kpair.π₁ p = (7 : V) then internalSetExs ((h ‘ (kpair.π₂ p)) ‘ (succ k)) else ∅

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem substDefinable_if {k : ℕ}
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

instance internalSetSubstStepAt.definable : ℒₛₑₜ-function₄[V] internalSetSubstStepAt := by
  unfold internalSetSubstStepAt
  apply substDefinable_if (by definability)
  · definability
  · apply substDefinable_if (by definability)
    · definability
    · apply substDefinable_if (by definability)
      · definability
      · apply substDefinable_if (by definability)
        · definability
        · apply substDefinable_if (by definability)
          · definability
          · apply substDefinable_if (by definability)
            · definability
            · apply substDefinable_if (by definability)
              · definability
              · apply substDefinable_if (by definability)
                · definability
                · definability

variable [V ⊧ₘ* 𝗭𝗙]

/-- The recursive step returns a native table over all internal natural
binder depths, rather than a single fixed-context formula. -/
noncomputable def internalSetSubstStep (s p h : V) : V :=
  classFunctionRestriction (internalSetSubstStepAt s p h)
    (Language.DefinableFunction₄.comp (F := internalSetSubstStepAt)
      (Language.DefinableFunction.const s) (Language.DefinableFunction.const p)
      (Language.DefinableFunction.const h) (Language.DefinableFunction.projection 0)) ω

instance internalSetSubstStep.definable : ℒₛₑₜ-function₃[V] internalSetSubstStep := by
  have hStep : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 6 → V ↦ internalSetSubstStepAt (w 3) (w 4) (w 5) (w 0)) :=
    Language.DefinableFunction₄.comp (F := internalSetSubstStepAt)
      (Language.DefinableFunction.projection 3) (Language.DefinableFunction.projection 4)
      (Language.DefinableFunction.projection 5) (Language.DefinableFunction.projection 0)
  have hd : ℒₛₑₜ-relation₄[V] (fun z s p h ↦ ∀ x,
      x ∈ z ↔ ∃ k ∈ (ω : V), x = ⟨k, internalSetSubstStepAt s p h k⟩ₖ) := by
    definability
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, internalSetSubstStep, mem_classFunctionRestriction]
  rfl

/-- Native rank recursion supplies substitution tables for all formula
codes, including internally finite codes of nonstandard models. -/
noncomputable def internalSetSubstTable (s p : V) : V :=
  rankRecursion (internalSetSubstStep s) (by definability) p

instance internalSetSubstTable.definable : ℒₛₑₜ-function₂[V] internalSetSubstTable :=
  rankRecursion_parameter_definable internalSetSubstStep internalSetSubstStep.definable

private noncomputable def substHistory (s p : V) : V :=
  classFunctionRestriction (internalSetSubstTable s) (by definability)
    (cumulativeHierarchy (rank p))

private theorem substTable_eq (s p : V) :
    internalSetSubstTable s p = internalSetSubstStep s p (substHistory s p) :=
  rankRecursion_eq (internalSetSubstStep s) (by definability) p

private theorem substHistory_value {s p c : V} (hc : rank c ∈ rank p) :
    (substHistory s p) ‘ c = internalSetSubstTable s c :=
  rankRecursion_history_value (internalSetSubstStep s) (by definability) hc

/-- Packed form of simultaneous capture-avoiding substitution. -/
noncomputable def internalSetSubstPackedAt (s k p : V) : V :=
  (internalSetSubstTable s p) ‘ k

instance internalSetSubstPackedAt.definable : ℒₛₑₜ-function₃[V] internalSetSubstPackedAt := by
  unfold internalSetSubstPackedAt
  definability

/-- Substitution at native binder depth k; b and f supply the initial
bound- and free-variable term maps into context m over free names Y. -/
noncomputable def internalSetSubstAt (Y m b f k p : V) : V :=
  internalSetSubstPackedAt ⟨Y, ⟨m, ⟨b, f⟩ₖ⟩ₖ⟩ₖ k p

/-- All six native arguments vary simultaneously. Packing is only an
implementation device, not a restriction to fixed substitution maps. -/
instance internalSetSubstAt.definable : Language.DefinableFunction ℒₛₑₜ
    (fun w : Fin 6 → V ↦ internalSetSubstAt (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)) := by
  unfold internalSetSubstAt
  exact Language.DefinableFunction₃.comp (F := internalSetSubstPackedAt)
    (by definability) (Language.DefinableFunction.projection 4)
    (Language.DefinableFunction.projection 5)

instance internalSetSubstAt_parameter_definable (Y m b f : V) :
    ℒₛₑₜ-function₂[V] (internalSetSubstAt Y m b f) := by
  unfold internalSetSubstAt
  definability

/-- Simultaneous capture-avoiding substitution in a native formula. -/
noncomputable def internalSetSubst (Y m b f p : V) : V :=
  internalSetSubstAt Y m b f 0 p

instance internalSetSubst.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalSetSubst (V := V)) := by
  unfold internalSetSubst internalSetSubstAt
  exact Language.DefinableFunction₃.comp (F := internalSetSubstPackedAt)
    (by definability) (Language.DefinableFunction.const 0)
    (Language.DefinableFunction.projection 4)

private theorem substAt_eq {Y m b f k p : V} (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k p =
      internalSetSubstStepAt ⟨Y, ⟨m, ⟨b, f⟩ₖ⟩ₖ⟩ₖ p
        (substHistory ⟨Y, ⟨m, ⟨b, f⟩ₖ⟩ₖ⟩ₖ p) k := by
  unfold internalSetSubstAt internalSetSubstPackedAt
  rw [substTable_eq]
  unfold internalSetSubstStep
  exact value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hk, rfl⟩)


omit [V ⊧ₘ* 𝗭𝗙] in
private theorem substStep_rel (s r t u h k : V) :
    internalSetSubstStepAt s (internalSetRel r t u) h k =
      internalSetRel r (internalSetSubstTermPackedAt s k t)
        (internalSetSubstTermPackedAt s k u) := by
  simp [internalSetSubstStepAt, internalSetRel]

theorem internalSetSubstAt_rel {Y m b f k r t u : V} (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k (internalSetRel r t u) =
      internalSetRel r
        (internalSetTermSubst (internalSetSubstBoundAt Y m b f k)
          (internalSetSubstFreeAt Y m b f k) t)
        (internalSetTermSubst (internalSetSubstBoundAt Y m b f k)
          (internalSetSubstFreeAt Y m b f k) u) := by
  rw [substAt_eq hk, substStep_rel]
  simp only [internalSetSubstTermPackedAt, internalSetSubstBoundPackedAt,
    internalSetSubstFreePackedAt, kpair.π₁_kpair, kpair.π₂_kpair]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem substStep_nrel (s r t u h k : V) :
    internalSetSubstStepAt s (internalSetNRel r t u) h k =
      internalSetNRel r (internalSetSubstTermPackedAt s k t)
        (internalSetSubstTermPackedAt s k u) := by
  simp [internalSetSubstStepAt, internalSetNRel]

theorem internalSetSubstAt_nrel {Y m b f k r t u : V} (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k (internalSetNRel r t u) =
      internalSetNRel r
        (internalSetTermSubst (internalSetSubstBoundAt Y m b f k)
          (internalSetSubstFreeAt Y m b f k) t)
        (internalSetTermSubst (internalSetSubstBoundAt Y m b f k)
          (internalSetSubstFreeAt Y m b f k) u) := by
  rw [substAt_eq hk, substStep_nrel]
  simp only [internalSetSubstTermPackedAt, internalSetSubstBoundPackedAt,
    internalSetSubstFreePackedAt, kpair.π₁_kpair, kpair.π₂_kpair]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem substStep_verum (s h k : V) :
    internalSetSubstStepAt s internalSetVerum h k = internalSetVerum := by
  simp [internalSetSubstStepAt, internalSetVerum]

theorem internalSetSubstAt_verum {Y m b f k : V} (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k internalSetVerum = internalSetVerum := by
  rw [substAt_eq hk, substStep_verum]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem substStep_falsum (s h k : V) :
    internalSetSubstStepAt s internalSetFalsum h k = internalSetFalsum := by
  simp [internalSetSubstStepAt, internalSetFalsum]

theorem internalSetSubstAt_falsum {Y m b f k : V} (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k internalSetFalsum = internalSetFalsum := by
  rw [substAt_eq hk, substStep_falsum]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem substStep_and (s p q h k : V) :
    internalSetSubstStepAt s (internalSetAnd p q) h k =
      internalSetAnd ((h ‘ p) ‘ k) ((h ‘ q) ‘ k) := by
  simp [internalSetSubstStepAt, internalSetAnd]

theorem internalSetSubstAt_and {Y m b f k p q : V} (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k (internalSetAnd p q) =
      internalSetAnd (internalSetSubstAt Y m b f k p)
        (internalSetSubstAt Y m b f k q) := by
  rw [substAt_eq hk, substStep_and,
    substHistory_value (rank_lt_internalSetAnd_left p q),
    substHistory_value (rank_lt_internalSetAnd_right p q)]
  rfl

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem substStep_or (s p q h k : V) :
    internalSetSubstStepAt s (internalSetOr p q) h k =
      internalSetOr ((h ‘ p) ‘ k) ((h ‘ q) ‘ k) := by
  simp [internalSetSubstStepAt, internalSetOr]

theorem internalSetSubstAt_or {Y m b f k p q : V} (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k (internalSetOr p q) =
      internalSetOr (internalSetSubstAt Y m b f k p)
        (internalSetSubstAt Y m b f k q) := by
  rw [substAt_eq hk, substStep_or,
    substHistory_value (rank_lt_internalSetOr_left p q),
    substHistory_value (rank_lt_internalSetOr_right p q)]
  rfl

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem substStep_all (s p h k : V) :
    internalSetSubstStepAt s (internalSetAll p) h k =
      internalSetAll ((h ‘ p) ‘ (succ k)) := by
  simp [internalSetSubstStepAt, internalSetAll]

theorem internalSetSubstAt_all {Y m b f k p : V} (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k (internalSetAll p) =
      internalSetAll (internalSetSubstAt Y m b f (succ k) p) := by
  rw [substAt_eq hk, substStep_all,
    substHistory_value (rank_lt_internalSetAll p)]
  rfl

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem substStep_exs (s p h k : V) :
    internalSetSubstStepAt s (internalSetExs p) h k =
      internalSetExs ((h ‘ p) ‘ (succ k)) := by
  simp [internalSetSubstStepAt, internalSetExs]

theorem internalSetSubstAt_exs {Y m b f k p : V} (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k (internalSetExs p) =
      internalSetExs (internalSetSubstAt Y m b f (succ k) p) := by
  rw [substAt_eq hk, substStep_exs,
    substHistory_value (rank_lt_internalSetExs p)]
  rfl

end LO.FirstOrder.SetTheory

