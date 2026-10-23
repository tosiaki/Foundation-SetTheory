module

public import Foundation.FirstOrder.SetTheory.InternalSetAllClosure
public import Foundation.FirstOrder.SetTheory.InternalSetFreeClosureMap
public import Foundation.FirstOrder.SetTheory.InternalSetFreeBoundsQuotation
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionSupportQuotation
public import Foundation.FirstOrder.SetTheory.InternalSetTaitExternalConsequences

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

local notation "qf" => SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
  SetSyntaxQuotation.setRelCode (SetSyntaxQuotation.natCode (V := V))

/-- Close exactly the least native free-name context. Choosing a larger
bound would add vacuous quantifiers and would not agree literally with the
existing external universal-closure syntax. -/
def IsInternalSetUnivClosure (q p : V) : Prop :=
  ∃ k, IsInternalSetLeastFreeBound (0 : V) p k ∧
    q = internalSetAllClosure (internalSetFreeClosureBody p k) k

/-- One fixed formula for native universal closure, not a family indexed
by external formulas or an arbitrary model-specific syntax predicate. -/
def IsInternalSetUnivClosure.dfn : Semisentence ℒₛₑₜ 2 := f“q p.
  ∃ e k t, !(SetCodeExpr.empty.name) e ∧
    !IsInternalSetLeastFreeBound.dfn e p k ∧
    !internalSetFreeClosureBody.dfn t p k ∧ !IsInternalSetAllClosure.dfn q t k”

instance IsInternalSetUnivClosure.defined :
    ℒₛₑₜ-relation[V] IsInternalSetUnivClosure via IsInternalSetUnivClosure.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hEval : V ⊧/v IsInternalSetUnivClosure.dfn ↔
      ∃ k, IsInternalSetLeastFreeBound (0 : V) (v 1) k ∧ k ∈ (ω : V) ∧
        v 0 = internalSetAllClosure (internalSetFreeClosureBody (v 1) k) k := by
    simp [IsInternalSetUnivClosure.dfn, IsInternalSetAllClosure, SetCodeExpr.value, zero_def]
  rw [hEval]
  constructor
  · rintro ⟨k, hk, _, hq⟩
    exact ⟨k, hk, hq⟩
  · rintro ⟨k, hk, hq⟩
    exact ⟨k, hk, hk.1, hq⟩

instance IsInternalSetUnivClosure.definable :
    ℒₛₑₜ-relation[V] IsInternalSetUnivClosure :=
  IsInternalSetUnivClosure.defined.to_definable

theorem IsInternalSetUnivClosure.unique {q r p : V}
    (hq : IsInternalSetUnivClosure q p) (hr : IsInternalSetUnivClosure r p) : q = r := by
  obtain ⟨k, hk, rfl⟩ := hq
  obtain ⟨l, hl, rfl⟩ := hr
  rw [hk.unique hl]

/-- A native universal closure is a sentence, for all native codes and
internally finite contexts, not merely for quotations of external syntax. -/
theorem IsInternalSetUnivClosure.sentence {q p : V}
    (hq : IsInternalSetUnivClosure q p) : IsInternalSetSentence q := by
  obtain ⟨k, hk, rfl⟩ := hq
  exact (hk.2.1.freeClosureBody hk.1).allClosure

theorem IsInternalSetFormula.existsUnique_univClosure {p : V}
    (hp : IsInternalSetFormula (ω : V) (0 : V) p) :
    ∃! q, IsInternalSetUnivClosure q p := by
  obtain ⟨k, hk, _⟩ := hp.existsUnique_leastFreeBound
  refine ⟨internalSetAllClosure (internalSetFreeClosureBody p k) k,
    ⟨k, hk, rfl⟩, ?_⟩
  intro q hq
  exact hq.unique ⟨k, hk, rfl⟩

/-- Closing a sufficient finite free-name context agrees with fixitr.
Compatibility is required only on names occurring in the formula; unused
natural names do not have to belong to the finite native context. -/
theorem internalSetFreeClosureBody_quoteFormula (φ : SyntacticFormula ℒₛₑₜ)
    (k : ℕ) (hφ : φ.fvSup ≤ k) :
    internalSetFreeClosureBody (qf φ) (k : V) = qf (Rew.fixitr 0 k ▹ φ) := by
  have hSupport (i : ℕ) (hi : i ∈ φ.freeVariables) : i < k :=
    (φ.fvSup_le_iff k).mp hφ i hi
  have hR : IsInternalSetRewQuotationOn φ.freeVariables (k : V) (∅ : V) (k : V)
      SetSyntaxQuotation.natCode SetSyntaxQuotation.natCode
      (Rew.fixitr 0 k : SyntacticRew ℒₛₑₜ 0 (0 + k))
      (∅ : V) (internalSetFreeClosureMap (k : V)) := by
    refine ⟨?_, (IsInternalAssignment.empty (internalSetTerms (∅ : V) (k : V))).2,
      internalSetFreeClosureMap_mem_function (ofNat_mem_ω k), ?_, ?_⟩
    · intro i hi
      exact (SetSyntaxQuotation.natCode_mem_iff i k).mpr (hSupport i hi)
    · intro i
      exact Fin.elim0 i
    · intro i hi
      have hiCast : (i : V) ∈ (k : V) :=
        (SetSyntaxQuotation.natCode_mem_iff i k).mpr (hSupport i hi)
      change (internalSetFreeClosureMap (k : V)) ‘ (i : V) = _
      rw [internalSetFreeClosureMap_value hiCast]
      simp [Rew.fixitr_fvar, hSupport i hi, internalSetBvar]
  exact internalSetSubst_quoteFormula_on _ _ (Rew.fixitr 0 k)
    (ofNat_mem_ω k) hR φ (by rfl)

/-- Literal quotation compatibility with the repository's universal closure. -/
theorem IsInternalSetUnivClosure.quoteFormula (φ : SyntacticFormula ℒₛₑₜ) :
    IsInternalSetUnivClosure (SetSyntaxQuotation.quoteSetSentence (V := V) φ.univCl) (qf φ) := by
  refine ⟨(φ.fvSup : V), isInternalSetLeastFreeBound_quoteFormula φ, ?_⟩
  rw [internalSetFreeClosureBody_quoteFormula φ φ.fvSup le_rfl]
  have hClose := internalSetAllClosure_quoteFormula (SetSyntaxQuotation.natCode (V := V))
    (Rew.fixitr 0 φ.fvSup ▹ φ)
  simp only [Nat.zero_add] at hClose
  rw [hClose]
  change SetSyntaxQuotation.quoteSetSentence (V := V) φ.univCl = qf φ.univCl'
  rw [← Semiformula.coe_univCl_eq_univCl', SetSyntaxQuotation.quoteFormula_coe_sentence]

theorem isInternalSetUnivClosure_quoteFormula_iff (φ : SyntacticFormula ℒₛₑₜ) (q : V) :
    IsInternalSetUnivClosure q (qf φ) ↔
      q = SetSyntaxQuotation.quoteSetSentence (V := V) φ.univCl := by
  constructor
  · intro hq
    exact hq.unique (IsInternalSetUnivClosure.quoteFormula φ)
  · rintro rfl
    exact IsInternalSetUnivClosure.quoteFormula φ

end LO.FirstOrder.SetTheory
