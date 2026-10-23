module

public import Foundation.FirstOrder.SetTheory.InternalSetFormulaCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetSyntaxDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetTerms
public import Foundation.FirstOrder.SetTheory.InternalSetSatisfaction

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Fixed parameter-free recognition of a positive atomic formula. -/
def internalSetFormulaRelClause.dfn : Semisentence ℒₛₑₜ 3 := f“X n p.
  ∃ r t u, p = !internalSetRel.dfn r t u ∧
    r ∈ !((SetCodeExpr.nat 2).name) ∧
    !IsInternalSetTerm.dfn X n t ∧ !IsInternalSetTerm.dfn X n u”

/-- Fixed parameter-free recognition of a negative atomic formula. -/
def internalSetFormulaNRelClause.dfn : Semisentence ℒₛₑₜ 3 := f“X n p.
  ∃ r t u, p = !internalSetNRel.dfn r t u ∧
    r ∈ !((SetCodeExpr.nat 2).name) ∧
    !IsInternalSetTerm.dfn X n t ∧ !IsInternalSetTerm.dfn X n u”

/-- A local parsing clause is expressed entirely in the membership
language. Child obligations refer to native context/code pairs in C. -/
def internalSetFormulaCertificateClause.dfn : Semisentence ℒₛₑₜ 4 := f“X C n p.
  n ∈ !isω ∧ (
    !internalSetFormulaRelClause.dfn X n p ∨
    !internalSetFormulaNRelClause.dfn X n p ∨
    p = !internalSetVerum.dfn ∨ p = !internalSetFalsum.dfn ∨
    (∃ a b, p = !internalSetAnd.dfn a b ∧
      !kpair.dfn n a ∈ C ∧ !kpair.dfn n b ∈ C) ∨
    (∃ a b, p = !internalSetOr.dfn a b ∧
      !kpair.dfn n a ∈ C ∧ !kpair.dfn n b ∈ C) ∨
    (∃ a, p = !internalSetAll.dfn a ∧ !kpair.dfn (!succ.dfn n) a ∈ C) ∨
    (∃ a, p = !internalSetExs.dfn a ∧ !kpair.dfn (!succ.dfn n) a ∈ C))”

/-- One fixed certificate formula, independent of the ambient model. -/
def IsInternalSetFormulaCertificate.dfn : Semisentence ℒₛₑₜ 2 := f“X C.
  ∀ n p, !kpair.dfn n p ∈ C → !internalSetFormulaCertificateClause.dfn X C n p”

/-- Uniform parameter-free native grammar. Its witness is a set of local
parsing obligations, not a model-dependent defining formula or an external
list of standard syntax trees. -/
def IsInternalSetFormula.dfn : Semisentence ℒₛₑₜ 3 := f“X n p.
  ∃ C, !IsInternalSetFormulaCertificate.dfn X C ∧ !kpair.dfn n p ∈ C”

/-- Empty free-name and bound contexts are formula-named sets, not new
constant symbols of the pure membership language. -/
def IsInternalSetSentence.dfn : Semisentence ℒₛₑₜ 1 := f“p.
  ∃ e, !isEmpty e ∧ !IsInternalSetFormula.dfn e e p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

instance internalSetFormulaRelClause.defined :
    ℒₛₑₜ-relation₃[V] internalSetFormulaRelClause via internalSetFormulaRelClause.dfn :=
  ⟨fun v ↦ by simp [internalSetFormulaRelClause.dfn, internalSetFormulaRelClause]⟩

instance internalSetFormulaNRelClause.defined :
    ℒₛₑₜ-relation₃[V] internalSetFormulaNRelClause via internalSetFormulaNRelClause.dfn :=
  ⟨fun v ↦ by simp [internalSetFormulaNRelClause.dfn, internalSetFormulaNRelClause]⟩

instance internalSetFormulaCertificateClause.defined :
    ℒₛₑₜ-relation₄[V] internalSetFormulaCertificateClause
      via internalSetFormulaCertificateClause.dfn :=
  ⟨fun v ↦ by simp [internalSetFormulaCertificateClause.dfn,
    internalSetFormulaCertificateClause, internalSetFormulaRelClause,
    internalSetFormulaNRelClause]⟩

instance IsInternalSetFormulaCertificate.defined :
    ℒₛₑₜ-relation[V] IsInternalSetFormulaCertificate via IsInternalSetFormulaCertificate.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetFormulaCertificate.dfn, IsInternalSetFormulaCertificate]⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- Internal Foundation proves this fixed certificate formula equivalent
to the earlier native rank-recursive grammar, including nonstandard codes. -/
instance IsInternalSetFormula.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetFormula via IsInternalSetFormula.dfn :=
  ⟨fun v ↦ by
    simpa [IsInternalSetFormula.dfn] using
      (isInternalSetFormula_iff_certificate (X := v 0) (n := v 1) (p := v 2)).symm⟩

instance IsInternalSetSentence.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetSentence via IsInternalSetSentence.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetSentence.dfn, IsInternalSetSentence, zero_def]⟩

end LO.FirstOrder.SetTheory

