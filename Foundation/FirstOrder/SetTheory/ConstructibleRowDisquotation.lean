module

public import Foundation.FirstOrder.SetTheory.ConstructibleRowRealizedAtomicComparison
public import Foundation.FirstOrder.SetTheory.ConstructibleRowQuantifiedComparison
public import Foundation.FirstOrder.SetTheory.ConstructibleRowComparisonRankDischarge

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula

/-- Every native formula admits disquotation at any sufficiently large row.
This is internal grammar induction: the formula, free labels, binder depth,
and substitutions need not arise by quoting external Lean expressions. -/
theorem IsInternalSetFormula.constructibleRowComparison {D n q a ca : V}
    (hq : IsInternalSetFormula D n q) (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a) :
    ConstructibleRowComparison (realizedRowAdmissible D) G D a ca n q :=
  ConstructibleRowComparison.of_atoms_and_binders (realizedRowAdmissible_definable D) (realizedRowAdmissible_fresh D)
    ha hca (isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula)
    (ConstructibleRowComparison.realized_atoms ha hca) (RankTaggedBinder.realizedComparison_quantified ha hca) hq

/-- Use the same program row for several formulas. A name for the common
rank bound is introduced and discharged inside the proof. -/
theorem IsInternalSetFormula.constructibleRowDisquotationAt {Γ D n q c p b f ε v a : V}
    (hq : IsInternalSetFormula D n q) (ha : a ∈ (ω : V)) (hr : rank q ∈ a)
    (bound : InternalSetRealizedAssignment Γ n b v)
    (finite : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (rowFiniteGraphAt v) Γ))
    (free : RowFreeReadbacks D Γ f ε)
    (hp : IsInternalSetTerm (ω : V) 0 p) (hc : internalSetHFDecode c = q) (name : RowHFNameIn Γ p c) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ
      (constructibleRowTruth a ε v p) (internalSetSubst (ω : V) 0 b f (internalSetRelativize G q)) := by
  obtain ⟨ca,_,hca⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega (mem_cumulativeHierarchy_omega_of_mem_omega ha)
  exact ConstructibleRowComparison.discharge_rankName (realizedRowAdmissible_fresh D) ha hr
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula) hq (hq.constructibleRowComparison ha hca)
    bound.2.2.1 free.1 free.2.1 bound.2.2.2.1 hp ((realizedRowAdmissible_input ..).mpr ⟨bound,finite,free⟩) hc name

/-- Two actual ZF derivations compare the truth row for q with the
constructible relativization of q specialized at the realized term maps.
The only syntax name in the input is q's own. The caller supplies no
rank name, choice principle, satisfaction assumption, or induction cases. -/
theorem IsInternalSetFormula.constructibleRowDisquotation {Γ D n q c p b f ε v : V}
    (hq : IsInternalSetFormula D n q)
    (bound : InternalSetRealizedAssignment Γ n b v)
    (finite : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (rowFiniteGraphAt v) Γ))
    (free : RowFreeReadbacks D Γ f ε)
    (hp : IsInternalSetTerm (ω : V) 0 p) (hc : internalSetHFDecode c = q) (name : RowHFNameIn Γ p c) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ
      (constructibleRowTruth (succ (rank q)) ε v p) (internalSetSubst (ω : V) 0 b f (internalSetRelativize G q)) :=
  ConstructibleRowComparison.at_formula_rank (realizedRowAdmissible_fresh D) (fun i hi ↦ (free.2.2 i hi).1)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula) hq
    (fun _ _ ha hca ↦ hq.constructibleRowComparison ha hca)
    bound.2.2.1 free.1 free.2.1 bound.2.2.2.1 hp ((realizedRowAdmissible_input ..).mpr ⟨bound,finite,free⟩) hc name

end LO.FirstOrder.SetTheory
