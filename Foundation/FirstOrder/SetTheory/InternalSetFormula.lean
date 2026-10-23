module

public import Foundation.FirstOrder.SetTheory.RankRecursion
public import Foundation.FirstOrder.SetTheory.InternalSetSyntax
public import Foundation.FirstOrder.SetTheory.SetNumeralEquality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

def internalSetFormulaRelClause (X n code : V) : Prop :=
  ∃ r t u, code = internalSetRel r t u ∧ r ∈ (2 : V) ∧
    IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u
def internalSetFormulaNRelClause (X n code : V) : Prop :=
  ∃ r t u, code = internalSetNRel r t u ∧ r ∈ (2 : V) ∧
    IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u
def internalSetFormulaAndClause (n code H : V) : Prop :=
  ∃ p q, code = internalSetAnd p q ∧ n ∈ H ‘ p ∧ n ∈ H ‘ q
def internalSetFormulaOrClause (n code H : V) : Prop :=
  ∃ p q, code = internalSetOr p q ∧ n ∈ H ‘ p ∧ n ∈ H ‘ q
def internalSetFormulaAllClause (n code H : V) : Prop :=
  ∃ p, code = internalSetAll p ∧ succ n ∈ H ‘ p
def internalSetFormulaExsClause (n code H : V) : Prop :=
  ∃ p, code = internalSetExs p ∧ succ n ∈ H ‘ p

instance internalSetFormulaRelClause.definable :
    ℒₛₑₜ-relation₃[V] internalSetFormulaRelClause := by
  unfold internalSetFormulaRelClause
  definability
instance internalSetFormulaNRelClause.definable :
    ℒₛₑₜ-relation₃[V] internalSetFormulaNRelClause := by
  unfold internalSetFormulaNRelClause
  definability
instance internalSetFormulaAndClause.definable :
    ℒₛₑₜ-relation₃[V] internalSetFormulaAndClause := by
  unfold internalSetFormulaAndClause
  definability
instance internalSetFormulaOrClause.definable :
    ℒₛₑₜ-relation₃[V] internalSetFormulaOrClause := by
  unfold internalSetFormulaOrClause
  definability
instance internalSetFormulaAllClause.definable :
    ℒₛₑₜ-relation₃[V] internalSetFormulaAllClause := by
  unfold internalSetFormulaAllClause
  definability
instance internalSetFormulaExsClause.definable :
    ℒₛₑₜ-relation₃[V] internalSetFormulaExsClause := by
  unfold internalSetFormulaExsClause
  definability

def internalSetFormulaStepBody (X n code H : V) : Prop :=
  internalSetFormulaRelClause X n code ∨ internalSetFormulaNRelClause X n code ∨
  code = internalSetVerum ∨ code = internalSetFalsum ∨
  internalSetFormulaAndClause n code H ∨ internalSetFormulaOrClause n code H ∨
  internalSetFormulaAllClause n code H ∨ internalSetFormulaExsClause n code H

instance internalSetFormulaStepBody.definable :
    ℒₛₑₜ-relation₄[V] internalSetFormulaStepBody := by
  unfold internalSetFormulaStepBody
  definability

/-- The native grammar step only consults the lower-rank history.
Its values are sets of internal finite context lengths. -/
noncomputable def internalSetFormulaStep (X code H : V) : V :=
  {n ∈ (ω : V); internalSetFormulaStepBody X n code H}

instance internalSetFormulaStep.definable :
    ℒₛₑₜ-function₃[V] internalSetFormulaStep := by
  have hd : ℒₛₑₜ-relation₄[V] (fun Y X code H ↦
      ∀ n, n ∈ Y ↔ n ∈ (ω : V) ∧ internalSetFormulaStepBody X n code H) := by
    definability
  apply hd.of_iff
  intro v
  simp only [mem_ext_iff, internalSetFormulaStep, mem_sep_iff]
  rfl

theorem internalSetFormulaStep_partial_definable (X : V) :
    ℒₛₑₜ-function₂[V] (internalSetFormulaStep X) :=
  Language.DefinableFunction₃.comp
    (Language.DefinableFunction.const X)
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1)

variable [V ⊧ₘ* 𝗭𝗙]

/-- A single uniform native rank recursion, not an external recursion
over quotations. It includes nonstandard finite contexts and codes. -/
noncomputable def internalSetFormulaContexts (X code : V) : V :=
  rankRecursion (internalSetFormulaStep X) (internalSetFormulaStep_partial_definable X) code

instance internalSetFormulaContexts.definable :
    ℒₛₑₜ-function₂[V] internalSetFormulaContexts :=
  rankRecursion_parameter_definable internalSetFormulaStep internalSetFormulaStep.definable

def IsInternalSetFormula (X n code : V) : Prop :=
  n ∈ internalSetFormulaContexts X code

instance IsInternalSetFormula.definable :
    ℒₛₑₜ-relation₃[V] IsInternalSetFormula := by
  unfold IsInternalSetFormula
  definability

/-- All lower-rank formula-context values, with their native codes as keys. -/
noncomputable def internalSetFormulaHistory (X code : V) : V :=
  classFunctionRestriction (internalSetFormulaContexts X) (by definability)
    (cumulativeHierarchy (rank code))

theorem internalSetFormulaContexts_eq (X code : V) :
    internalSetFormulaContexts X code =
      internalSetFormulaStep X code (internalSetFormulaHistory X code) := by
  exact rankRecursion_eq (internalSetFormulaStep X) (by definability) code

theorem internalSetFormulaHistory_value {X child code : V}
    (h : rank child ∈ rank code) :
    (internalSetFormulaHistory X code) ‘ (child) = internalSetFormulaContexts X child := by
  exact rankRecursion_history_value (internalSetFormulaStep X) (by definability) h

theorem internalSetFormulaContexts_subset_omega (X code : V) :
    internalSetFormulaContexts X code ⊆ (ω : V) := by
  rw [internalSetFormulaContexts_eq]
  intro n hn
  exact (mem_sep_iff.mp hn).1

theorem IsInternalSetFormula.context_mem_omega {X n code : V}
    (h : IsInternalSetFormula X n code) : n ∈ (ω : V) :=
  internalSetFormulaContexts_subset_omega X code n h

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem internalSetFormulaStep_rel_iff (X n H : V) (r t u : V) :
    n ∈ internalSetFormulaStep X (internalSetRel r t u) H ↔
      n ∈ (ω : V) ∧ r ∈ (2 : V) ∧ IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u := by
  simp [internalSetFormulaStep, internalSetFormulaStepBody,
    internalSetFormulaRelClause, internalSetFormulaNRelClause,
    internalSetFormulaAndClause, internalSetFormulaOrClause,
    internalSetFormulaAllClause, internalSetFormulaExsClause,
    internalSetRel, internalSetNRel,
    internalSetVerum, internalSetFalsum, internalSetAnd, internalSetOr,
    internalSetAll, internalSetExs, kpair_iff]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem internalSetFormulaStep_nrel_iff (X n H : V) (r t u : V) :
    n ∈ internalSetFormulaStep X (internalSetNRel r t u) H ↔
      n ∈ (ω : V) ∧ r ∈ (2 : V) ∧ IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u := by
  simp [internalSetFormulaStep, internalSetFormulaStepBody,
    internalSetFormulaRelClause, internalSetFormulaNRelClause,
    internalSetFormulaAndClause, internalSetFormulaOrClause,
    internalSetFormulaAllClause, internalSetFormulaExsClause,
    internalSetRel, internalSetNRel,
    internalSetVerum, internalSetFalsum, internalSetAnd, internalSetOr,
    internalSetAll, internalSetExs, kpair_iff]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem internalSetFormulaStep_verum_iff (X n H : V)  :
    n ∈ internalSetFormulaStep X (internalSetVerum) H ↔
      n ∈ (ω : V) := by
  simp [internalSetFormulaStep, internalSetFormulaStepBody,
    internalSetFormulaRelClause, internalSetFormulaNRelClause,
    internalSetFormulaAndClause, internalSetFormulaOrClause,
    internalSetFormulaAllClause, internalSetFormulaExsClause,
    internalSetRel, internalSetNRel,
    internalSetVerum, internalSetFalsum, internalSetAnd, internalSetOr,
    internalSetAll, internalSetExs, kpair_iff]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem internalSetFormulaStep_falsum_iff (X n H : V)  :
    n ∈ internalSetFormulaStep X (internalSetFalsum) H ↔
      n ∈ (ω : V) := by
  simp [internalSetFormulaStep, internalSetFormulaStepBody,
    internalSetFormulaRelClause, internalSetFormulaNRelClause,
    internalSetFormulaAndClause, internalSetFormulaOrClause,
    internalSetFormulaAllClause, internalSetFormulaExsClause,
    internalSetRel, internalSetNRel,
    internalSetVerum, internalSetFalsum, internalSetAnd, internalSetOr,
    internalSetAll, internalSetExs, kpair_iff]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem internalSetFormulaStep_and_iff (X n H : V) (p q : V) :
    n ∈ internalSetFormulaStep X (internalSetAnd p q) H ↔
      n ∈ (ω : V) ∧ n ∈ H ‘ p ∧ n ∈ H ‘ q := by
  simp [internalSetFormulaStep, internalSetFormulaStepBody,
    internalSetFormulaRelClause, internalSetFormulaNRelClause,
    internalSetFormulaAndClause, internalSetFormulaOrClause,
    internalSetFormulaAllClause, internalSetFormulaExsClause,
    internalSetRel, internalSetNRel,
    internalSetVerum, internalSetFalsum, internalSetAnd, internalSetOr,
    internalSetAll, internalSetExs, kpair_iff]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem internalSetFormulaStep_or_iff (X n H : V) (p q : V) :
    n ∈ internalSetFormulaStep X (internalSetOr p q) H ↔
      n ∈ (ω : V) ∧ n ∈ H ‘ p ∧ n ∈ H ‘ q := by
  simp [internalSetFormulaStep, internalSetFormulaStepBody,
    internalSetFormulaRelClause, internalSetFormulaNRelClause,
    internalSetFormulaAndClause, internalSetFormulaOrClause,
    internalSetFormulaAllClause, internalSetFormulaExsClause,
    internalSetRel, internalSetNRel,
    internalSetVerum, internalSetFalsum, internalSetAnd, internalSetOr,
    internalSetAll, internalSetExs, kpair_iff]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem internalSetFormulaStep_all_iff (X n H : V) (p : V) :
    n ∈ internalSetFormulaStep X (internalSetAll p) H ↔
      n ∈ (ω : V) ∧ succ n ∈ H ‘ p := by
  simp [internalSetFormulaStep, internalSetFormulaStepBody,
    internalSetFormulaRelClause, internalSetFormulaNRelClause,
    internalSetFormulaAndClause, internalSetFormulaOrClause,
    internalSetFormulaAllClause, internalSetFormulaExsClause,
    internalSetRel, internalSetNRel,
    internalSetVerum, internalSetFalsum, internalSetAnd, internalSetOr,
    internalSetAll, internalSetExs, kpair_iff]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem internalSetFormulaStep_exs_iff (X n H : V) (p : V) :
    n ∈ internalSetFormulaStep X (internalSetExs p) H ↔
      n ∈ (ω : V) ∧ succ n ∈ H ‘ p := by
  simp [internalSetFormulaStep, internalSetFormulaStepBody,
    internalSetFormulaRelClause, internalSetFormulaNRelClause,
    internalSetFormulaAndClause, internalSetFormulaOrClause,
    internalSetFormulaAllClause, internalSetFormulaExsClause,
    internalSetRel, internalSetNRel,
    internalSetVerum, internalSetFalsum, internalSetAnd, internalSetOr,
    internalSetAll, internalSetExs, kpair_iff]

@[simp] theorem isInternalSetFormula_rel_iff {X n r t u : V} :
    IsInternalSetFormula X n (internalSetRel r t u) ↔
      n ∈ (ω : V) ∧ r ∈ (2 : V) ∧ IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u := by
  unfold IsInternalSetFormula
  rw [internalSetFormulaContexts_eq, internalSetFormulaStep_rel_iff]

@[simp] theorem isInternalSetFormula_nrel_iff {X n r t u : V} :
    IsInternalSetFormula X n (internalSetNRel r t u) ↔
      n ∈ (ω : V) ∧ r ∈ (2 : V) ∧ IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u := by
  unfold IsInternalSetFormula
  rw [internalSetFormulaContexts_eq, internalSetFormulaStep_nrel_iff]

@[simp] theorem isInternalSetFormula_verum_iff {X n : V} :
    IsInternalSetFormula X n internalSetVerum ↔ n ∈ (ω : V) := by
  unfold IsInternalSetFormula
  rw [internalSetFormulaContexts_eq, internalSetFormulaStep_verum_iff]

@[simp] theorem isInternalSetFormula_falsum_iff {X n : V} :
    IsInternalSetFormula X n internalSetFalsum ↔ n ∈ (ω : V) := by
  unfold IsInternalSetFormula
  rw [internalSetFormulaContexts_eq, internalSetFormulaStep_falsum_iff]

@[simp] theorem isInternalSetFormula_and_iff {X n p q : V} :
    IsInternalSetFormula X n (internalSetAnd p q) ↔
      IsInternalSetFormula X n p ∧ IsInternalSetFormula X n q := by
  unfold IsInternalSetFormula
  rw [internalSetFormulaContexts_eq, internalSetFormulaStep_and_iff,
    internalSetFormulaHistory_value (rank_lt_internalSetAnd_left p q),
    internalSetFormulaHistory_value (rank_lt_internalSetAnd_right p q)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨IsInternalSetFormula.context_mem_omega h.1, h⟩⟩

@[simp] theorem isInternalSetFormula_or_iff {X n p q : V} :
    IsInternalSetFormula X n (internalSetOr p q) ↔
      IsInternalSetFormula X n p ∧ IsInternalSetFormula X n q := by
  unfold IsInternalSetFormula
  rw [internalSetFormulaContexts_eq, internalSetFormulaStep_or_iff,
    internalSetFormulaHistory_value (rank_lt_internalSetOr_left p q),
    internalSetFormulaHistory_value (rank_lt_internalSetOr_right p q)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨IsInternalSetFormula.context_mem_omega h.1, h⟩⟩

@[simp] theorem isInternalSetFormula_all_iff {X n p : V} :
    IsInternalSetFormula X n (internalSetAll p) ↔
      n ∈ (ω : V) ∧ IsInternalSetFormula X (succ n) p := by
  unfold IsInternalSetFormula
  rw [internalSetFormulaContexts_eq, internalSetFormulaStep_all_iff,
    internalSetFormulaHistory_value (rank_lt_internalSetAll p)]

@[simp] theorem isInternalSetFormula_exs_iff {X n p : V} :
    IsInternalSetFormula X n (internalSetExs p) ↔
      n ∈ (ω : V) ∧ IsInternalSetFormula X (succ n) p := by
  unfold IsInternalSetFormula
  rw [internalSetFormulaContexts_eq, internalSetFormulaStep_exs_iff,
    internalSetFormulaHistory_value (rank_lt_internalSetExs p)]

/-- External quotation is an embedding into the uniform native grammar.
The induction here proves a bridge for quoted formulas; it is not the
definition of native formula validity. -/
theorem IsInternalSetFormula.quoteFormula {ξ : Type*} (freeCode : ξ → V)
    {X : V} (hFree : ∀ x, freeCode x ∈ X) {n : ℕ}
    (φ : Semiformula ℒₛₑₜ ξ n) :
    IsInternalSetFormula X (n : V)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode φ) := by
  induction φ using Semiformula.rec' with
  | @hverum n =>
    rw [quoteSetFormula_verum]
    exact isInternalSetFormula_verum_iff.mpr (ofNat_mem_ω n)
  | @hfalsum n =>
    rw [quoteSetFormula_falsum]
    exact isInternalSetFormula_falsum_iff.mpr (ofNat_mem_ω n)
  | @hrel n k r v =>
    cases r <;> rw [quoteSetFormula_rel] <;>
      exact isInternalSetFormula_rel_iff.mpr
        ⟨ofNat_mem_ω n, by simp [SetSyntaxQuotation.setRelCode],
          IsInternalSetTerm.quoteTerm freeCode hFree (v 0),
          IsInternalSetTerm.quoteTerm freeCode hFree (v 1)⟩
  | @hnrel n k r v =>
    cases r <;> rw [quoteSetFormula_nrel] <;>
      exact isInternalSetFormula_nrel_iff.mpr
        ⟨ofNat_mem_ω n, by simp [SetSyntaxQuotation.setRelCode],
          IsInternalSetTerm.quoteTerm freeCode hFree (v 0),
          IsInternalSetTerm.quoteTerm freeCode hFree (v 1)⟩
  | @hand n p q ihp ihq =>
    rw [quoteSetFormula_and]
    exact isInternalSetFormula_and_iff.mpr ⟨ihp, ihq⟩
  | @hor n p q ihp ihq =>
    rw [quoteSetFormula_or]
    exact isInternalSetFormula_or_iff.mpr ⟨ihp, ihq⟩
  | @hall n p ih =>
    rw [quoteSetFormula_all]
    exact isInternalSetFormula_all_iff.mpr ⟨ofNat_mem_ω n, ih⟩
  | @hexs n p ih =>
    rw [quoteSetFormula_exs]
    exact isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω n, ih⟩

theorem isInternalSetFormula_quoteSetSemisentence (X : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ n) :
    IsInternalSetFormula X (n : V) (SetSyntaxQuotation.quoteSetSemisentence φ) :=
  IsInternalSetFormula.quoteFormula Empty.elim (by intro x; exact Empty.elim x) φ

end LO.FirstOrder.SetTheory

