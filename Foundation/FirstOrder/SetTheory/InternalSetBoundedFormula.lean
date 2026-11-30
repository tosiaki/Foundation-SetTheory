module

public import Foundation.FirstOrder.SetTheory.InternalSetMembershipQuantifierSubstitution
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A bounded quantifier checks a genuine term in the old context and
consults the lower-rank history at the body in the successor context. -/
def internalBoundedFormulaBallClause (X n code H : V) : Prop :=
  ∃ t p, code = internalSetMembershipBall t p ∧
    IsInternalSetTerm X n t ∧ succ n ∈ H ‘ p

def internalBoundedFormulaBexClause (X n code H : V) : Prop :=
  ∃ t p, code = internalSetMembershipBex t p ∧
    IsInternalSetTerm X n t ∧ succ n ∈ H ‘ p

instance internalBoundedFormulaBallClause.definable :
    ℒₛₑₜ-relation₄[V] internalBoundedFormulaBallClause := by
  unfold internalBoundedFormulaBallClause
  definability

instance internalBoundedFormulaBexClause.definable :
    ℒₛₑₜ-relation₄[V] internalBoundedFormulaBexClause := by
  unfold internalBoundedFormulaBexClause
  definability

def internalBoundedFormulaStepBody (X n code H : V) : Prop :=
  internalSetFormulaRelClause X n code ∨ internalSetFormulaNRelClause X n code ∨
  code = internalSetVerum ∨ code = internalSetFalsum ∨
  internalSetFormulaAndClause n code H ∨ internalSetFormulaOrClause n code H ∨
  internalBoundedFormulaBallClause X n code H ∨
  internalBoundedFormulaBexClause X n code H

instance internalBoundedFormulaStepBody.definable :
    ℒₛₑₜ-relation₄[V] internalBoundedFormulaStepBody := by
  unfold internalBoundedFormulaStepBody
  definability

/-- Context-table step for the native membership-bounded fragment.
There are no unrestricted quantifier clauses. -/
noncomputable def internalBoundedFormulaStep (X code H : V) : V :=
  {n ∈ (ω : V); internalBoundedFormulaStepBody X n code H}

instance internalBoundedFormulaStep.definable :
    ℒₛₑₜ-function₃[V] internalBoundedFormulaStep := by
  have hd : ℒₛₑₜ-relation₄[V] (fun Y X code H ↦
      ∀ n, n ∈ Y ↔ n ∈ (ω : V) ∧ internalBoundedFormulaStepBody X n code H) := by
    definability
  apply hd.of_iff
  intro v
  simp only [mem_ext_iff, internalBoundedFormulaStep, mem_sep_iff]
  rfl

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalBoundedFormulaStep_partial_definable (X : V) :
    ℒₛₑₜ-function₂[V] (internalBoundedFormulaStep X) :=
  Language.DefinableFunction₃.comp
    (Language.DefinableFunction.const X)
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1)

/-- Native rank recursion, with native context lengths as values.
This definition does not recurse on external quotations. -/
noncomputable def internalBoundedFormulaContexts (X code : V) : V :=
  rankRecursion (internalBoundedFormulaStep X)
    (internalBoundedFormulaStep_partial_definable X) code

instance internalBoundedFormulaContexts.definable :
    ℒₛₑₜ-function₂[V] internalBoundedFormulaContexts :=
  rankRecursion_parameter_definable internalBoundedFormulaStep
    internalBoundedFormulaStep.definable

/-- The genuinely internal syntactic Delta-zero fragment of the existing
pure set-language codes. All native finite contexts and depths are included. -/
def IsInternalBoundedFormula (X n code : V) : Prop :=
  n ∈ internalBoundedFormulaContexts X code

instance IsInternalBoundedFormula.definable :
    ℒₛₑₜ-relation₃[V] IsInternalBoundedFormula := by
  unfold IsInternalBoundedFormula
  definability

noncomputable def internalBoundedFormulaHistory (X code : V) : V :=
  classFunctionRestriction (internalBoundedFormulaContexts X) (by definability)
    (cumulativeHierarchy (rank code))

theorem internalBoundedFormulaContexts_eq (X code : V) :
    internalBoundedFormulaContexts X code =
      internalBoundedFormulaStep X code (internalBoundedFormulaHistory X code) :=
  rankRecursion_eq (internalBoundedFormulaStep X) (by definability) code

theorem internalBoundedFormulaHistory_value {X child code : V}
    (h : rank child ∈ rank code) :
    (internalBoundedFormulaHistory X code) ‘ child =
      internalBoundedFormulaContexts X child :=
  rankRecursion_history_value (internalBoundedFormulaStep X) (by definability) h

theorem internalBoundedFormulaContexts_subset_omega (X code : V) :
    internalBoundedFormulaContexts X code ⊆ (ω : V) := by
  rw [internalBoundedFormulaContexts_eq]
  intro n hn
  exact (mem_sep_iff.mp hn).1

theorem IsInternalBoundedFormula.context_mem_omega {X n code : V}
    (h : IsInternalBoundedFormula X n code) : n ∈ (ω : V) :=
  internalBoundedFormulaContexts_subset_omega X code n h

theorem rank_lt_internalSetMembershipBall_body (t p : V) :
    rank p ∈ rank (internalSetMembershipBall t p) :=
  (rank_isOrdinal (internalSetMembershipBall t p)).transitive _
    (rank_lt_internalSetAll _) _ (rank_lt_internalSetOr_right _ p)

theorem rank_lt_internalSetMembershipBex_body (t p : V) :
    rank p ∈ rank (internalSetMembershipBex t p) :=
  (rank_isOrdinal (internalSetMembershipBex t p)).transitive _
    (rank_lt_internalSetExs _) _ (rank_lt_internalSetAnd_right _ p)

/-- Exact native constructor decomposition. In particular an unrestricted
quantifier is admitted only when it has a valid membership guard. -/
theorem IsInternalBoundedFormula.cases {X n p : V}
    (hp : IsInternalBoundedFormula X n p) :
    (∃ r t u, p = internalSetRel r t u ∧ r ∈ (2 : V) ∧
      IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u) ∨
    (∃ r t u, p = internalSetNRel r t u ∧ r ∈ (2 : V) ∧
      IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u) ∨
    p = internalSetVerum ∨ p = internalSetFalsum ∨
    (∃ a b, p = internalSetAnd a b ∧
      IsInternalBoundedFormula X n a ∧ IsInternalBoundedFormula X n b) ∨
    (∃ a b, p = internalSetOr a b ∧
      IsInternalBoundedFormula X n a ∧ IsInternalBoundedFormula X n b) ∨
    (∃ t a, p = internalSetMembershipBall t a ∧
      IsInternalSetTerm X n t ∧ IsInternalBoundedFormula X (succ n) a) ∨
    (∃ t a, p = internalSetMembershipBex t a ∧
      IsInternalSetTerm X n t ∧ IsInternalBoundedFormula X (succ n) a) := by
  have hStep : n ∈ internalBoundedFormulaStep X p
      (internalBoundedFormulaHistory X p) :=
    (internalBoundedFormulaContexts_eq X p) ▸ hp
  have hBody := (mem_sep_iff.mp hStep).2
  unfold internalBoundedFormulaStepBody internalSetFormulaRelClause
    internalSetFormulaNRelClause internalSetFormulaAndClause internalSetFormulaOrClause
    internalBoundedFormulaBallClause internalBoundedFormulaBexClause at hBody
  rcases hBody with h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · obtain ⟨a,b,rfl,ha,hb⟩ := h
    rw [internalBoundedFormulaHistory_value (rank_lt_internalSetAnd_left a b)] at ha
    rw [internalBoundedFormulaHistory_value (rank_lt_internalSetAnd_right a b)] at hb
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a,b,rfl,ha,hb⟩))))
  · obtain ⟨a,b,rfl,ha,hb⟩ := h
    rw [internalBoundedFormulaHistory_value (rank_lt_internalSetOr_left a b)] at ha
    rw [internalBoundedFormulaHistory_value (rank_lt_internalSetOr_right a b)] at hb
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a,b,rfl,ha,hb⟩)))))
  · obtain ⟨t,a,rfl,ht,ha⟩ := h
    rw [internalBoundedFormulaHistory_value (rank_lt_internalSetMembershipBall_body t a)] at ha
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨t,a,rfl,ht,ha⟩))))))
  · obtain ⟨t,a,rfl,ht,ha⟩ := h
    rw [internalBoundedFormulaHistory_value (rank_lt_internalSetMembershipBex_body t a)] at ha
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨t,a,rfl,ht,ha⟩))))))

private theorem bounded_of_step {X n p : V} (hn : n ∈ (ω : V))
    (h : internalBoundedFormulaStepBody X n p (internalBoundedFormulaHistory X p)) :
    IsInternalBoundedFormula X n p := by
  unfold IsInternalBoundedFormula
  rw [internalBoundedFormulaContexts_eq]
  exact mem_sep_iff.mpr ⟨hn,h⟩

theorem IsInternalBoundedFormula.rel {X n r t u : V}
    (hr : r ∈ (2 : V)) (ht : IsInternalSetTerm X n t)
    (hu : IsInternalSetTerm X n u) :
    IsInternalBoundedFormula X n (internalSetRel r t u) :=
  bounded_of_step ht.1 (Or.inl ⟨r,t,u,rfl,hr,ht,hu⟩)

theorem IsInternalBoundedFormula.nrel {X n r t u : V}
    (hr : r ∈ (2 : V)) (ht : IsInternalSetTerm X n t)
    (hu : IsInternalSetTerm X n u) :
    IsInternalBoundedFormula X n (internalSetNRel r t u) :=
  bounded_of_step ht.1 (Or.inr (Or.inl ⟨r,t,u,rfl,hr,ht,hu⟩))

theorem IsInternalBoundedFormula.verum {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalBoundedFormula X n internalSetVerum :=
  bounded_of_step hn (Or.inr (Or.inr (Or.inl rfl)))

theorem IsInternalBoundedFormula.falsum {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalBoundedFormula X n internalSetFalsum :=
  bounded_of_step hn (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

theorem IsInternalBoundedFormula.and {X n p q : V}
    (hp : IsInternalBoundedFormula X n p) (hq : IsInternalBoundedFormula X n q) :
    IsInternalBoundedFormula X n (internalSetAnd p q) := by
  apply bounded_of_step hp.context_mem_omega
  apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
  refine ⟨p,q,rfl,?_,?_⟩
  · rw [internalBoundedFormulaHistory_value (rank_lt_internalSetAnd_left p q)]
    exact hp
  · rw [internalBoundedFormulaHistory_value (rank_lt_internalSetAnd_right p q)]
    exact hq

theorem IsInternalBoundedFormula.or {X n p q : V}
    (hp : IsInternalBoundedFormula X n p) (hq : IsInternalBoundedFormula X n q) :
    IsInternalBoundedFormula X n (internalSetOr p q) := by
  apply bounded_of_step hp.context_mem_omega
  apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
  refine ⟨p,q,rfl,?_,?_⟩
  · rw [internalBoundedFormulaHistory_value (rank_lt_internalSetOr_left p q)]
    exact hp
  · rw [internalBoundedFormulaHistory_value (rank_lt_internalSetOr_right p q)]
    exact hq

theorem IsInternalBoundedFormula.ball {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalSetMembershipBall t p) := by
  apply bounded_of_step ht.1
  apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
  refine ⟨t,p,rfl,ht,?_⟩
  rw [internalBoundedFormulaHistory_value (rank_lt_internalSetMembershipBall_body t p)]
  exact hp

theorem IsInternalBoundedFormula.bex {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalSetMembershipBex t p) := by
  apply bounded_of_step ht.1
  apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
  refine ⟨t,p,rfl,ht,?_⟩
  rw [internalBoundedFormulaHistory_value (rank_lt_internalSetMembershipBex_body t p)]
  exact hp


@[simp] theorem isInternalBoundedFormula_rel_iff {X n r t u : V} :
    IsInternalBoundedFormula X n (internalSetRel r t u) ↔
      n ∈ (ω : V) ∧ r ∈ (2 : V) ∧ IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u := by
  constructor
  · intro hp
    have h := hp.cases
    have hh : r ∈ (2 : V) ∧ IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u := by
      simpa [internalSetRel, internalSetNRel, internalSetVerum, internalSetFalsum,
      internalSetAnd, internalSetOr, internalSetAll, internalSetExs,
      internalSetMembershipBall, internalSetMembershipBex, kpair_iff] using h
    exact ⟨hp.context_mem_omega,hh⟩
  · rintro ⟨_,hr,ht,hu⟩
    exact IsInternalBoundedFormula.rel hr ht hu

@[simp] theorem isInternalBoundedFormula_nrel_iff {X n r t u : V} :
    IsInternalBoundedFormula X n (internalSetNRel r t u) ↔
      n ∈ (ω : V) ∧ r ∈ (2 : V) ∧ IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u := by
  constructor
  · intro hp
    have h := hp.cases
    have hh : r ∈ (2 : V) ∧ IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u := by
      simpa [internalSetRel, internalSetNRel, internalSetVerum, internalSetFalsum,
      internalSetAnd, internalSetOr, internalSetAll, internalSetExs,
      internalSetMembershipBall, internalSetMembershipBex, kpair_iff] using h
    exact ⟨hp.context_mem_omega,hh⟩
  · rintro ⟨_,hr,ht,hu⟩
    exact IsInternalBoundedFormula.nrel hr ht hu

@[simp] theorem isInternalBoundedFormula_verum_iff {X n : V} :
    IsInternalBoundedFormula X n internalSetVerum ↔ n ∈ (ω : V) :=
  ⟨IsInternalBoundedFormula.context_mem_omega,IsInternalBoundedFormula.verum⟩

@[simp] theorem isInternalBoundedFormula_falsum_iff {X n : V} :
    IsInternalBoundedFormula X n internalSetFalsum ↔ n ∈ (ω : V) :=
  ⟨IsInternalBoundedFormula.context_mem_omega,IsInternalBoundedFormula.falsum⟩

@[simp] theorem isInternalBoundedFormula_and_iff {X n p q : V} :
    IsInternalBoundedFormula X n (internalSetAnd p q) ↔
      IsInternalBoundedFormula X n p ∧ IsInternalBoundedFormula X n q := by
  constructor
  · intro hp
    have h := hp.cases
    simpa [internalSetRel, internalSetNRel, internalSetVerum, internalSetFalsum,
      internalSetAnd, internalSetOr, internalSetAll, internalSetExs,
      internalSetMembershipBall, internalSetMembershipBex, kpair_iff] using h
  · rintro ⟨hp,hq⟩
    exact hp.and hq

@[simp] theorem isInternalBoundedFormula_or_iff {X n p q : V} :
    IsInternalBoundedFormula X n (internalSetOr p q) ↔
      IsInternalBoundedFormula X n p ∧ IsInternalBoundedFormula X n q := by
  constructor
  · intro hp
    have h := hp.cases
    simpa [internalSetRel, internalSetNRel, internalSetVerum, internalSetFalsum,
      internalSetAnd, internalSetOr, internalSetAll, internalSetExs,
      internalSetMembershipBall, internalSetMembershipBex, kpair_iff] using h
  · rintro ⟨hp,hq⟩
    exact hp.or hq

/-- The bound must be a term of the source context. No condition on
the behavior of total term shifting on malformed objects is assumed. -/
@[simp] theorem isInternalBoundedFormula_ball_iff {X n t p : V}
    (ht : IsInternalSetTerm X n t) :
    IsInternalBoundedFormula X n (internalSetMembershipBall t p) ↔
      IsInternalBoundedFormula X (succ n) p := by
  constructor
  · intro hp
    have h := hp.cases
    have hh : ∃ u, internalSetTermShift t = internalSetTermShift u ∧
        IsInternalSetTerm X n u ∧ IsInternalBoundedFormula X (succ n) p := by
      simpa [internalSetRel, internalSetNRel, internalSetVerum, internalSetFalsum,
      internalSetAnd, internalSetOr, internalSetAll, internalSetExs,
      internalSetMembershipBall, internalSetMembershipBex, kpair_iff] using h
    exact hh.choose_spec.2.2
  · exact IsInternalBoundedFormula.ball ht

/-- The bound must be a term of the source context. No condition on
the behavior of total term shifting on malformed objects is assumed. -/
@[simp] theorem isInternalBoundedFormula_bex_iff {X n t p : V}
    (ht : IsInternalSetTerm X n t) :
    IsInternalBoundedFormula X n (internalSetMembershipBex t p) ↔
      IsInternalBoundedFormula X (succ n) p := by
  constructor
  · intro hp
    have h := hp.cases
    have hh : ∃ u, internalSetTermShift t = internalSetTermShift u ∧
        IsInternalSetTerm X n u ∧ IsInternalBoundedFormula X (succ n) p := by
      simpa [internalSetRel, internalSetNRel, internalSetVerum, internalSetFalsum,
      internalSetAnd, internalSetOr, internalSetAll, internalSetExs,
      internalSetMembershipBall, internalSetMembershipBex, kpair_iff] using h
    exact hh.choose_spec.2.2
  · exact IsInternalBoundedFormula.bex ht

end LO.FirstOrder.SetTheory
