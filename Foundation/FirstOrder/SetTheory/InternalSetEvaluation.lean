module

public import Foundation.FirstOrder.SetTheory.RankRecursion
public import Foundation.FirstOrder.SetTheory.InternalFiniteAssignments
public import Foundation.FirstOrder.SetTheory.InternalSetFormula
public import Foundation.FirstOrder.SetTheory.SetNumeralEquality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The two native atomic interpretations. The separate grammar guard
ensures that the relation code is equality `0` or membership `1`. -/
def InternalSetAtomicTruth (ε v r t u : V) : Prop :=
  (r = (0 : V) ∧ internalSetTermValue ε v t = internalSetTermValue ε v u) ∨
    (r = (1 : V) ∧ internalSetTermValue ε v t ∈ internalSetTermValue ε v u)

instance InternalSetAtomicTruth.definable :
    Language.DefinableRel₅ ℒₛₑₜ (InternalSetAtomicTruth (V := V)) := by
  unfold InternalSetAtomicTruth
  definability

@[simp] theorem internalSetAtomicTruth_eq (ε v t u : V) :
    InternalSetAtomicTruth ε v (0 : V) t u ↔
      internalSetTermValue ε v t = internalSetTermValue ε v u := by
  simp [InternalSetAtomicTruth]

@[simp] theorem internalSetAtomicTruth_mem (ε v t u : V) :
    InternalSetAtomicTruth ε v (1 : V) t u ↔
      internalSetTermValue ε v t ∈ internalSetTermValue ε v u := by
  simp [InternalSetAtomicTruth]

/-- Prepend using the assignment's native domain. This packages the
composition needed by uniform truth clauses. -/
noncomputable def assignmentPrependAtDomain (A a v : V) : V :=
  assignmentPrepend A (domain v) a v

instance assignmentPrependAtDomain.definable : ℒₛₑₜ-function₃[V] assignmentPrependAtDomain := by
  exact Language.DefinableFunction₄.comp (F := assignmentPrepend)
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction₁.comp (F := domain) (Language.DefinableFunction.projection 2))
    (Language.DefinableFunction.projection 1)
    (Language.DefinableFunction.projection 2)

/-- One truth step, looking up immediate subformulas in a lower-rank
history. Exact constructor equalities reject malformed native trees.
Universal quantification is vacuously true over an empty carrier. -/
def InternalSetTruthClause (A ε p h v : V) : Prop :=
  (∃ r t u, p = internalSetRel r t u ∧ InternalSetAtomicTruth ε v r t u) ∨
  (∃ r t u, p = internalSetNRel r t u ∧ ¬ InternalSetAtomicTruth ε v r t u) ∨
  p = internalSetVerum ∨
  (p = internalSetFalsum ∧ False) ∨
  (∃ a b, p = internalSetAnd a b ∧ v ∈ h ‘ a ∧ v ∈ h ‘ b) ∨
  (∃ a b, p = internalSetOr a b ∧ (v ∈ h ‘ a ∨ v ∈ h ‘ b)) ∨
  (∃ a, p = internalSetAll a ∧
    ∀ x ∈ A, assignmentPrependAtDomain A x v ∈ h ‘ a) ∨
  (∃ a, p = internalSetExs a ∧
    ∃ x ∈ A, assignmentPrependAtDomain A x v ∈ h ‘ a)

instance InternalSetTruthClause.definable :
    Language.DefinableRel₅ ℒₛₑₜ (InternalSetTruthClause (V := V)) := by
  unfold InternalSetTruthClause
  apply Language.Definable.or
  · definability
  · apply Language.Definable.or
    · definability
    · apply Language.Definable.or
      · definability
      · apply Language.Definable.or
        · definability
        · apply Language.Definable.or
          · definability
          · apply Language.Definable.or
            · definability
            · apply Language.Definable.or
              · definability
              · definability

private theorem truthClause_rel (A ε h v r t u : V) :
    InternalSetTruthClause A ε (internalSetRel r t u) h v ↔ InternalSetAtomicTruth ε v r t u := by
  simp [InternalSetTruthClause, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetFalsum, internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

private theorem truthClause_nrel (A ε h v r t u : V) :
    InternalSetTruthClause A ε (internalSetNRel r t u) h v ↔ ¬ InternalSetAtomicTruth ε v r t u := by
  simp [InternalSetTruthClause, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetFalsum, internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

private theorem truthClause_verum (A ε h v : V) :
    InternalSetTruthClause A ε internalSetVerum h v := by
  exact Or.inr (Or.inr (Or.inl rfl))

private theorem truthClause_falsum (A ε h v : V) :
    ¬ InternalSetTruthClause A ε internalSetFalsum h v := by
  simp [InternalSetTruthClause, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetFalsum, internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

private theorem truthClause_and (A ε h v p q : V) :
    InternalSetTruthClause A ε (internalSetAnd p q) h v ↔ v ∈ h ‘ p ∧ v ∈ h ‘ q := by
  simp [InternalSetTruthClause, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetFalsum, internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

private theorem truthClause_or (A ε h v p q : V) :
    InternalSetTruthClause A ε (internalSetOr p q) h v ↔ v ∈ h ‘ p ∨ v ∈ h ‘ q := by
  simp [InternalSetTruthClause, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetFalsum, internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

private theorem truthClause_all (A ε h v p : V) :
    InternalSetTruthClause A ε (internalSetAll p) h v ↔
      ∀ x ∈ A, assignmentPrepend A (domain v) x v ∈ h ‘ p := by
  simp [InternalSetTruthClause, assignmentPrependAtDomain, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetFalsum, internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

private theorem truthClause_exs (A ε h v p : V) :
    InternalSetTruthClause A ε (internalSetExs p) h v ↔
      ∃ x ∈ A, assignmentPrepend A (domain v) x v ∈ h ‘ p := by
  simp [InternalSetTruthClause, assignmentPrependAtDomain, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetFalsum, internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

variable [V ⊧ₘ* 𝗭𝗙]

/-- Packed parameter `q=⟨A,⟨X,ε⟩⟩`: the step is simultaneously definable
in the carrier, free-variable context, assignment, code, and history. -/
noncomputable def internalSetTruthStep (q p h : V) : V :=
  {v ∈ internalFiniteAssignments (kpair.π₁ q);
    IsInternalSetFormula (kpair.π₁ (kpair.π₂ q)) (domain v) p ∧
      InternalSetTruthClause (kpair.π₁ q) (kpair.π₂ (kpair.π₂ q)) p h v}

instance internalSetTruthStep.definable : ℒₛₑₜ-function₃[V] internalSetTruthStep := by
  have hd : ℒₛₑₜ-relation₄[V] (fun Y q p h ↦ ∀ v,
      v ∈ Y ↔ v ∈ internalFiniteAssignments (kpair.π₁ q) ∧
        IsInternalSetFormula (kpair.π₁ (kpair.π₂ q)) (domain v) p ∧
          InternalSetTruthClause (kpair.π₁ q) (kpair.π₂ (kpair.π₂ q)) p h v) := by
    apply Language.Definable.all
    apply Language.Definable.biconditional
    · definability
    · apply Language.Definable.and
      · definability
      · apply Language.Definable.and
        · definability
        · exact Language.DefinableRel₅.comp (P := InternalSetTruthClause)
            (Language.DefinableFunction₁.comp (F := kpair.π₁)
              (Language.DefinableFunction.projection 2))
            (Language.DefinableFunction₁.comp (F := kpair.π₂)
              (Language.DefinableFunction₁.comp (F := kpair.π₂)
                (Language.DefinableFunction.projection 2)))
            (Language.DefinableFunction.projection 3)
            (Language.DefinableFunction.projection 4)
            (Language.DefinableFunction.projection 0)
  apply hd.of_iff
  intro w
  change w 0 = internalSetTruthStep (w 1) (w 2) (w 3) ↔ _
  simp only [mem_ext_iff, internalSetTruthStep, mem_sep_iff]

theorem internalSetTruthStep_parameter_definable (q : V) :
    ℒₛₑₜ-function₂[V] (internalSetTruthStep q) :=
  Language.DefinableFunction₃.comp (F := internalSetTruthStep)
    (Language.DefinableFunction.const q)
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1)

/-- Uniform native truth assignment set for an arbitrary internal code.
This is an internal rank recursion, not recursion on external Lean syntax
and not an external well-foundedness assumption on the ambient model. -/
noncomputable def internalSetTruthAssignments (A X ε p : V) : V :=
  rankRecursion (internalSetTruthStep ⟨A, ⟨X, ε⟩ₖ⟩ₖ)
    (internalSetTruthStep_parameter_definable _) p

instance internalSetTruthAssignments.definable :
    ℒₛₑₜ-function₄[V] internalSetTruthAssignments := by
  letI := rankRecursion_parameter_definable (internalSetTruthStep (V := V))
    internalSetTruthStep.definable
  unfold internalSetTruthAssignments
  exact Language.DefinableFunction₂.comp
    (F := fun q p ↦ rankRecursion (internalSetTruthStep q)
      (internalSetTruthStep_parameter_definable q) p)
    (Language.DefinableFunction₂.comp (F := kpair)
      (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction₂.comp (F := kpair)
        (Language.DefinableFunction.projection 1)
        (Language.DefinableFunction.projection 2)))
    (Language.DefinableFunction.projection 3)

private theorem internalSetTruthAssignments_parameter_definable (A X ε : V) :
    ℒₛₑₜ-function₁[V] (internalSetTruthAssignments A X ε) :=
  Language.DefinableFunction₄.comp (F := internalSetTruthAssignments)
    (Language.DefinableFunction.const A) (Language.DefinableFunction.const X)
    (Language.DefinableFunction.const ε) (Language.DefinableFunction.projection 0)

/-- Genuine uniform native evaluation. Its five arguments are all internal
sets. The truth set enforces native finite bound-assignment validity and
the formula grammar. Free-parameter validity `ε ∈ A ^ X` is a separate
assumption: for arbitrary `ε` this is a totalized semantic extension. -/
def InternalSetEval (A X ε v p : V) : Prop := v ∈ internalSetTruthAssignments A X ε p

instance InternalSetEval.definable : Language.DefinableRel₅ ℒₛₑₜ (InternalSetEval (V := V)) := by
  unfold InternalSetEval
  exact Language.DefinableRel.comp (P := Membership.mem)
    (Language.DefinableFunction₄.comp (F := internalSetTruthAssignments)
      (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction.projection 1)
      (Language.DefinableFunction.projection 2)
      (Language.DefinableFunction.projection 4))
    (Language.DefinableFunction.projection 3)

private noncomputable def internalSetTruthHistory (A X ε p : V) : V :=
  classFunctionRestriction (internalSetTruthAssignments A X ε)
    (internalSetTruthAssignments_parameter_definable A X ε)
    (cumulativeHierarchy (rank p))

private theorem internalSetTruthAssignments_eq (A X ε p : V) :
    internalSetTruthAssignments A X ε p =
      internalSetTruthStep ⟨A, ⟨X, ε⟩ₖ⟩ₖ p (internalSetTruthHistory A X ε p) := by
  exact rankRecursion_eq (internalSetTruthStep ⟨A, ⟨X, ε⟩ₖ⟩ₖ)
    (internalSetTruthStep_parameter_definable _) p

private theorem internalSetTruthHistory_value (A X ε : V) {c p : V}
    (h : rank c ∈ rank p) :
    (internalSetTruthHistory A X ε p) ‘ c = internalSetTruthAssignments A X ε c :=
  rankRecursion_history_value (internalSetTruthStep ⟨A, ⟨X, ε⟩ₖ⟩ₖ)
    (internalSetTruthStep_parameter_definable _) h

private theorem internalSetEval_iff (A X ε v p : V) :
    InternalSetEval A X ε v p ↔ v ∈ internalFiniteAssignments A ∧
      IsInternalSetFormula X (domain v) p ∧
        InternalSetTruthClause A ε p (internalSetTruthHistory A X ε p) v := by
  unfold InternalSetEval
  rw [internalSetTruthAssignments_eq]
  simp only [internalSetTruthStep, mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair]

theorem internalSetTruthAssignments_subset (A X ε p : V) :
    internalSetTruthAssignments A X ε p ⊆ internalFiniteAssignments A := by
  intro v hv
  exact ((internalSetEval_iff A X ε v p).mp hv).1

theorem InternalSetEval.assignment {A X ε v p : V} (h : InternalSetEval A X ε v p) :
    IsInternalAssignment A (domain v) v :=
  mem_internalFiniteAssignments_iff.mp ((internalSetEval_iff A X ε v p).mp h).1

theorem InternalSetEval.formula {A X ε v p : V} (h : InternalSetEval A X ε v p) :
    IsInternalSetFormula X (domain v) p := ((internalSetEval_iff A X ε v p).mp h).2.1

theorem internalSetEval_rel {A X ε n v r t u : V} (hv : IsInternalAssignment A n v)
    (hr : r ∈ (2 : V)) (ht : IsInternalSetTerm X n t) (hu : IsInternalSetTerm X n u) :
    InternalSetEval A X ε v (internalSetRel r t u) ↔ InternalSetAtomicTruth ε v r t u := by
  rw [internalSetEval_iff, truthClause_rel]
  simp only [hv.mem_internalFiniteAssignments, hv.domain_eq,
    isInternalSetFormula_rel_iff, hv.1, hr, ht, hu, and_self, true_and]

theorem internalSetEval_nrel {A X ε n v r t u : V} (hv : IsInternalAssignment A n v)
    (hr : r ∈ (2 : V)) (ht : IsInternalSetTerm X n t) (hu : IsInternalSetTerm X n u) :
    InternalSetEval A X ε v (internalSetNRel r t u) ↔ ¬ InternalSetAtomicTruth ε v r t u := by
  rw [internalSetEval_iff, truthClause_nrel]
  simp only [hv.mem_internalFiniteAssignments, hv.domain_eq,
    isInternalSetFormula_nrel_iff, hv.1, hr, ht, hu, and_self, true_and]

theorem internalSetEval_verum {A X ε n v : V} (hv : IsInternalAssignment A n v) :
    InternalSetEval A X ε v internalSetVerum := by
  rw [internalSetEval_iff]
  exact ⟨hv.mem_internalFiniteAssignments,
    isInternalSetFormula_verum_iff.mpr (by simpa only [hv.domain_eq] using hv.1),
    truthClause_verum _ _ _ _⟩

theorem internalSetEval_falsum (A X ε v : V) :
    ¬ InternalSetEval A X ε v internalSetFalsum := by
  intro h
  exact truthClause_falsum _ _ _ _ ((internalSetEval_iff A X ε v internalSetFalsum).mp h).2.2

theorem internalSetEval_and {A X ε n v p q : V} (hv : IsInternalAssignment A n v)
    (hp : IsInternalSetFormula X n p) (hq : IsInternalSetFormula X n q) :
    InternalSetEval A X ε v (internalSetAnd p q) ↔
      InternalSetEval A X ε v p ∧ InternalSetEval A X ε v q := by
  rw [internalSetEval_iff, truthClause_and,
    internalSetTruthHistory_value A X ε (rank_lt_internalSetAnd_left p q),
    internalSetTruthHistory_value A X ε (rank_lt_internalSetAnd_right p q)]
  simp only [hv.mem_internalFiniteAssignments, hv.domain_eq,
    isInternalSetFormula_and_iff, hp, hq, and_self, true_and, InternalSetEval]

theorem internalSetEval_or {A X ε n v p q : V} (hv : IsInternalAssignment A n v)
    (hp : IsInternalSetFormula X n p) (hq : IsInternalSetFormula X n q) :
    InternalSetEval A X ε v (internalSetOr p q) ↔
      InternalSetEval A X ε v p ∨ InternalSetEval A X ε v q := by
  rw [internalSetEval_iff, truthClause_or,
    internalSetTruthHistory_value A X ε (rank_lt_internalSetOr_left p q),
    internalSetTruthHistory_value A X ε (rank_lt_internalSetOr_right p q)]
  simp only [hv.mem_internalFiniteAssignments, hv.domain_eq,
    isInternalSetFormula_or_iff, hp, hq, and_self, true_and, InternalSetEval]

theorem internalSetEval_all {A X ε n v p : V} (hv : IsInternalAssignment A n v)
    (hp : IsInternalSetFormula X (succ n) p) :
    InternalSetEval A X ε v (internalSetAll p) ↔
      ∀ a ∈ A, InternalSetEval A X ε (assignmentPrepend A n a v) p := by
  rw [internalSetEval_iff, truthClause_all,
    internalSetTruthHistory_value A X ε (rank_lt_internalSetAll p)]
  simp only [hv.mem_internalFiniteAssignments, hv.domain_eq,
    isInternalSetFormula_all_iff, hv.1, hp, and_self, true_and, InternalSetEval]

theorem internalSetEval_exs {A X ε n v p : V} (hv : IsInternalAssignment A n v)
    (hp : IsInternalSetFormula X (succ n) p) :
    InternalSetEval A X ε v (internalSetExs p) ↔
      ∃ a ∈ A, InternalSetEval A X ε (assignmentPrepend A n a v) p := by
  rw [internalSetEval_iff, truthClause_exs,
    internalSetTruthHistory_value A X ε (rank_lt_internalSetExs p)]
  simp only [hv.mem_internalFiniteAssignments, hv.domain_eq,
    isInternalSetFormula_exs_iff, hv.1, hp, and_self, true_and, InternalSetEval]

end LO.FirstOrder.SetTheory
