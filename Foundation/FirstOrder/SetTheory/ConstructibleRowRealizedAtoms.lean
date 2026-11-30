module

public import Foundation.FirstOrder.SetTheory.ConstructibleRowRealizedTerms
public import Foundation.FirstOrder.SetTheory.ConstructibleRowAtomCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaRelativization

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "s" => internalSetTermFreeShift
local notation "z" => internalSetFvar (0 : V)
local notation "Proves" => InternalSetTaitProvable (internalSetZFAxioms : V)
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)

/-- One realized variable occurrence, either free or bound. The index is
an internal natural. No syntax-name hypothesis is part of this condition. -/
def RowVariableRead (Γ ε v t x : V) : Prop :=
  ∃ (k : NamedTermKind) (i : V), i ∈ (ω : V) ∧ t = k.code i ∧
    Proves (insert (RealizedAssignment.entry i x (k.environment ε v)) Γ)

namespace RowVariableRead

theorem of_maps {Γ ε v X n b f t : V} (hX : X ⊆ (ω : V))
    (ht : IsInternalSetTerm X n t)
    (hBound : ∀ i ∈ n, Proves (insert (RealizedAssignment.entry i (b ‘ i) v) Γ))
    (hFree : ∀ i ∈ X, Proves (insert (RealizedAssignment.entry i (f ‘ i) ε) Γ)) :
    RowVariableRead Γ ε v t (internalSetTermSubst b f t) := by
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · exact ⟨.bound,i,IsOrdinal.ω.transitive _ ht.1 _ hi,rfl,(internalSetTermSubst_bvar _ _ i).symm ▸ hBound i hi⟩
  · exact ⟨.free,i,hX i hi,rfl,(internalSetTermSubst_fvar _ _ i).symm ▸ hFree i hi⟩

theorem hf {Γ ε v t x : V} (h : RowVariableRead Γ ε v t x) : t ∈ cumulativeHierarchy (ω : V) := by
  obtain ⟨k,i,hi,rfl,_⟩ := h
  have H := mem_cumulativeHierarchy_omega_of_mem_omega hi
  cases k
  · exact internalSetBvar_mem_cumulativeHierarchy_omega H
  · exact internalSetFvar_mem_cumulativeHierarchy_omega H

theorem shiftGuard {Γ ε v t x : V} (h : RowVariableRead Γ ε v t x)
    (hε : Term ε) (hv : Term v) (hx : Term x) (c : V) :
    RowVariableRead (rowHFGuard c Γ) (s ε) (s v) t (s x) := by
  obtain ⟨k,i,hi,rfl,H⟩ := h
  refine ⟨k,i,hi,rfl,?_⟩
  cases k
  · exact RealizedAssignment.entry_shiftGuard hx hv H c
  · exact RealizedAssignment.entry_shiftGuard hx hε H c

theorem value {Γ ε v t x T c : V} (h : RowVariableRead Γ ε v t x)
    (hx : Term x) (hε : Term ε) (hv : Term v) (hT : Term T)
    (hc : internalSetHFDecode c = t) (hn : RowHFNameIn Γ T c) :
    Proves (insert (nativeRuleAt ![x,ε,v,T] internalSetTermValue.dfn) Γ) := by
  obtain ⟨k,i,hi,rfl,H⟩ := h
  exact k.read_of_entry hi hc hx hε hv hT hn H

end RowVariableRead

namespace RankTaggedAtom

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem freshTerm : Term z := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩

private theorem literal_shift (neg : Bool) (r x y : V) :
    internalSetSyntacticShift ((if neg then internalSetNRel else internalSetRel) r x y) =
    (if neg then internalSetNRel else internalSetRel) r (s x) (s y) := by
  cases neg
  · exact internalSetSyntacticShift_rel r x y
  · exact internalSetSyntacticShift_nrel r x y

/-- The induction base with both term names and both index names discharged.
The input proofs read only the slots used by the atom. -/
theorem rowTruth_literal (neg : Bool) {Γ a ca ε A v P cp r t u x y : V}
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a) (hε : Term ε) (hA : Term A)
    (hv : Term v) (hP : Term P) (hx : Term x) (hy : Term y)
    (hNA : RowHFNameIn Γ A ca) (hNP : RowHFNameIn Γ P cp)
    (hc : rank (internalSetHFDecode cp) ∈ a) (hr : r ∈ (2 : V))
    (he : internalSetHFDecode cp = (if neg then internalSetNRel else internalSetRel) r t u)
    (ht : RowVariableRead Γ ε v t x) (hu : RowVariableRead Γ ε v u y) :
    EqIn Γ (constructibleRowTruth a ε v P) ((if neg then internalSetNRel else internalSetRel) r x y) := by
  obtain ⟨ct,_,hct⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega ht.hf
  obtain ⟨cu,_,hcu⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hu.hf
  obtain ⟨R,rfl⟩ : ∃ R : Language.Set.Rel 2, setRelCode 2 R = r := by
    rcases (mem_two_iff r).mp hr with rfl | rfl
    · exact ⟨.eq,rfl⟩
    · exact ⟨.mem,rfl⟩
  have hΓ := hNA.sequent.subset (show Γ ⊆ insert _ Γ by intro q hq; simp [hq])
  have hLit : IsInternalSetOpenFormula ((if neg then internalSetNRel else internalSetRel) (setRelCode 2 R) x y) := by
    cases neg
    · exact isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,hr,hx,hy⟩
    · exact isInternalSetFormula_nrel_iff.mpr ⟨zero_mem_ω,hr,hx,hy⟩
  apply InternalSetSignedEquivalenceIn.withTwoHFNames ct cu (constructibleRowTruth_open ha hε hv hP) hLit hΓ
  dsimp only
  intro hNT hNU
  rw [constructibleRowTruth_shift ha hε hv hP,
    constructibleRowTruth_shift ha hε.termFreeShift hv.termFreeShift hP.termFreeShift,literal_shift,literal_shift]
  let w : Fin 8 → V := ![s (s ε),s (s A),s (s v),s (s P),s z,z,s (s x),s (s y)]
  have hw : ∀ j, Term (w j) := by
    simp only [w,Fin.forall_fin_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.forall_fin_zero,and_true]
    exact ⟨hε.termFreeShift.termFreeShift,hA.termFreeShift.termFreeShift,hv.termFreeShift.termFreeShift,
      hP.termFreeShift.termFreeShift,freshTerm.termFreeShift,freshTerm,hx.termFreeShift.termFreeShift,hy.termFreeShift.termFreeShift⟩
  have L := (ht.shiftGuard hε hv hx ct).shiftGuard hε.termFreeShift hv.termFreeShift hx.termFreeShift cu
  have D := (hu.shiftGuard hε hv hy ct).shiftGuard hε.termFreeShift hv.termFreeShift hy.termFreeShift cu
  have hl : w ∘ leftSlots = ![s (s x),s (s ε),s (s v),s z] := Matrix.fun_eq_vec_four
  have hd : w ∘ rightSlots = ![s (s y),s (s ε),s (s v),z] := Matrix.fun_eq_vec_four
  have np := (hNP.shiftGuard hP ct).shiftGuard hP.termFreeShift cu
  apply constructibleRow_signed neg R ha hca w hw ((hNA.shiftGuard hA ct).shiftGuard hA.termFreeShift cu)
    ![cp,ct,cu] hc (by
      change internalSetHFDecode cp = (if neg then internalSetNRel else internalSetRel)
        (setRelCode 2 R) (internalSetHFDecode ct) (internalSetHFDecode cu)
      rw [hct,hcu]; exact he)
  · exact Fin.cases np (fun j ↦ Fin.cases hNT (fun k ↦ Fin.cases hNU (fun m ↦ Fin.elim0 m) k) j)
  · rw [hl]
    exact L.value hx.termFreeShift.termFreeShift hε.termFreeShift.termFreeShift hv.termFreeShift.termFreeShift freshTerm.termFreeShift hct hNT
  · rw [hd]
    exact D.value hy.termFreeShift.termFreeShift hε.termFreeShift.termFreeShift hv.termFreeShift.termFreeShift freshTerm hcu hNU

/-- Actual atomic case of relativized disquotation with arbitrary native
free and bound substitution maps. There are no auxiliary naming premises. -/
theorem rowTruth_atom_relativized (neg : Bool) {Γ a ca ε A v P cp G X n b f r t u : V}
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a) (hε : Term ε) (hA : Term A)
    (hv : Term v) (hP : Term P) (hNA : RowHFNameIn Γ A ca) (hNP : RowHFNameIn Γ P cp)
    (hc : rank (internalSetHFDecode cp) ∈ a) (hr : r ∈ (2 : V))
    (he : internalSetHFDecode cp = (if neg then internalSetNRel else internalSetRel) r t u)
    (hX : X ⊆ (ω : V)) (ht : IsInternalSetTerm X n t) (hu : IsInternalSetTerm X n u)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ X)
    (hBound : ∀ i ∈ n, Proves (insert (RealizedAssignment.entry i (b ‘ i) v) Γ))
    (hFree : ∀ i ∈ X, Proves (insert (RealizedAssignment.entry i (f ‘ i) ε) Γ)) :
    EqIn Γ (constructibleRowTruth a ε v P)
      (internalSetSubst ω 0 b f (internalSetRelativize G (internalSetHFDecode cp))) := by
  have H := rowTruth_literal neg ha hca hε hA hv hP (ht.subst hb hf) (hu.subst hb hf) hNA hNP hc hr he
    (RowVariableRead.of_maps hX ht hBound hFree) (RowVariableRead.of_maps hX hu hBound hFree)
  rw [he]
  cases neg
  · rw [if_neg (by decide : ¬ false = true),internalSetRelativize_rel,internalSetSubst,internalSetSubstAt_rel zero_mem_ω]
    simpa only [internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero] using H
  · rw [if_pos rfl,internalSetRelativize_nrel,internalSetSubst,internalSetSubstAt_nrel zero_mem_ω]
    simpa only [internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero] using H

end RankTaggedAtom
end LO.FirstOrder.SetTheory
