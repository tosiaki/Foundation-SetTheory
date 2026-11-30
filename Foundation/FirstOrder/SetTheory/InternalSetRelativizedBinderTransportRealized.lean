module

public import Foundation.FirstOrder.SetTheory.InternalSetRelativizedBinderTransportRow
public import Foundation.FirstOrder.SetTheory.InternalSetRelativizedBinderTransportAssignments
public import Foundation.FirstOrder.SetTheory.InternalSetRealizedAssignmentPrepend

@[expose] public section
namespace LO.FirstOrder.SetTheory.RankTaggedBinder
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)
local notation "PIn" => fun Γ p : V ↦ InternalSetTaitProvable (internalSetZFAxioms : V) (insert p Γ)
local notation "sf" => internalSetTermFreeShift
local notation "sm" => internalSetFreeShiftTuple
local notation "z" => internalSetFvar (0 : V)
local notation "finiteAt" => fun v : V ↦ nativeRuleInstance (quoteNativeTuple ![v]) RealizedAssignment.finiteAssignment

/-- The quantified induction case with all three eigenvariables handled
internally. The recursive call is completely uniform: no assumptions
about fresh names, graph correctness, domain length, or ordinal
standardness occur in its interface. -/
theorem row_fresh_realized (k : Kind) {Γ a ca ε A v t cp D n p d f : V}
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hε : Term ε) (hA : Term A) (hv : Term v) (ht : Term t)
    (hna : RowHFNameIn Γ A ca) (hnt : RowHFNameIn Γ t cp)
    (hr : rank (internalSetHFDecode cp) ∈ a) (hp : IsInternalSetFormula D (succ n) p)
    (hParent : internalSetHFDecode cp = k.quant p)
    (hB : InternalSetRealizedAssignment Γ n d v)
    (hV : PIn Γ (finiteAt v)) (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ D)
    (hF : ∀ i ∈ D, i ∈ (ω : V) ∧ PIn Γ (RealizedAssignment.entry i (f ‘ i) ε))
    (ih : ∀ Δ B F ε' v' A' t' c' : V,
      InternalSetRealizedAssignment Δ (succ n) B v' →
      PIn Δ (finiteAt v') → F ∈ internalSetTerms (ω : V) (0 : V) ^ D →
      Term ε' → Term A' → Term t' →
      (∀ i ∈ D, i ∈ (ω : V) ∧ PIn Δ (RealizedAssignment.entry i (F ‘ i) ε')) →
      RowHFNameIn Δ A' ca → internalSetHFDecode c' = p → RowHFNameIn Δ t' c' → rank p ∈ a →
      EqIn Δ (constructibleRowTruth a ε' v' t') (internalSetSubst (ω : V) 0 B F (internalSetRelativize G p))) :
    EqIn Γ (constructibleRowTruth a ε v t) (internalSetSubst (ω : V) 0 d f (internalSetRelativize G (k.quant p))) := by
  have hz : Term z := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  have hrp : rank p ∈ a := by
    have hlt : rank p ∈ rank (k.quant p) := by cases k with
      | all => exact rank_lt_internalSetAll p
      | exs => exact rank_lt_internalSetExs p
    exact (IsOrdinal.nat ha).transitive _ (hParent ▸ hr) _ hlt
  obtain ⟨cu,_,hcu⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
    ((mem_cumulativeHierarchy_iff_rank_lt IsOrdinal.ω).mpr (IsOrdinal.ω.transitive _ ha _ hrp))
  apply row_fresh k ha hca hε hA hv ht hna hnt hr hp hParent hcu hB.2.2.1 hf
  dsimp only
  intro ha' hu'
  let E := rowHFGuard cu Γ
  let b := nodeTuple (sf ε) (sf A) (sf v) (sf t) z
  have hb : Term (b 2) := hv.termFreeShift
  have old := childName_realized cu b hb hB
  have ho := childName_unary cu b hb hv RealizedAssignment.finiteAssignment hV
  have hg := graphAt_proof (Γ := E) b (rowHFGuard_sequent cu hB.1) hb
  have new := old.prepend_graph hz.termFreeShift hz ho hg
  have hf' := internalSetFreeShiftTuple_mem_function (internalSetFreeShiftTuple_mem_function (internalSetFreeShiftTuple_mem_function hf))
  have free' (i : V) (hi : i ∈ D) := childName_free_entry cu b hb hε hf hi (hF i hi).2
  exact ih (innerContext E b) _ _ (sf (sf (sf ε))) z (sf (sf (sf A))) (sf (sf z)) cu
    new.1 new.2 hf' hε.termFreeShift.termFreeShift.termFreeShift hA.termFreeShift.termFreeShift.termFreeShift
    hz.termFreeShift.termFreeShift (fun i hi ↦ ⟨(hF i hi).1,free' i hi⟩)
    (inner_hfName b hb hA.termFreeShift ha') hcu (inner_hfName b hb hz hu') hrp

end LO.FirstOrder.SetTheory.RankTaggedBinder
