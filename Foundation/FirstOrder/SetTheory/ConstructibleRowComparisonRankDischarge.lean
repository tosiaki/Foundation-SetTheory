module

public import Foundation.FirstOrder.SetTheory.ConstructibleRowComparisonInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
namespace ConstructibleRowComparison

/-- A rank marker is an implementation detail of the comparison, not an
assumption on the sequent where it will eventually be used. A fresh name is
opened inside both proof directions, used at zero, then eliminated. -/
theorem discharge_rankName {Adm : V → Prop} (fresh : RowComparisonAdmitsFresh Adm)
    {G D a ca n q Γ b f ε v p c : V} (ha : a ∈ (ω : V)) (hr : rank q ∈ a)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hq : IsInternalSetFormula D n q)
    (comparison : ConstructibleRowComparison Adm G D a ca n q)
    (hb : b ∈ internalSetTerms (ω : V) 0 ^ n) (hf : f ∈ internalSetTerms (ω : V) 0 ^ D)
    (hε : IsInternalSetTerm (ω : V) 0 ε) (hv : IsInternalSetTerm (ω : V) 0 v)
    (hp : IsInternalSetTerm (ω : V) 0 p) (hAdm : Adm (rowComparisonInput Γ n b f ε v))
    (hc : internalSetHFDecode c = q) (hNP : RowHFNameIn Γ p c) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ (constructibleRowTruth a ε v p)
      (internalSetSubst (ω : V) 0 b f (internalSetRelativize G q)) := by
  have hΓ : IsInternalSetSequent Γ := hNP.sequent.subset (by intro x hx; simp [hx])
  have hRel := hq.relativize (hG.mono_free (empty_subset D))
  apply InternalSetSignedEquivalenceIn.eliminateHFName ca (constructibleRowTruth_open ha hε hv hp) (hRel.subst zero_mem_ω hb hf) hΓ
  rw [constructibleRowTruth_shift ha hε hv hp,internalSetSyntacticShift_subst_on hRel hb hf]
  exact comparison _ _ _ _ _ _ _ c (internalSetFreeShiftTuple_mem_function hb) (internalSetFreeShiftTuple_mem_function hf)
    hε.termFreeShift hv.termFreeShift (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩) hp.termFreeShift
    (fresh _ _ _ _ _ _ ca hAdm) (rowHFGuard_name ca hΓ) hc (hNP.shiftGuard hp ca) hr

/-- Specialization at the successor of the rank of the *actual* formula.
The domain may be ω or any smaller set of variable names from ω. Neither
a code for the rank nor a fresh term naming it appears in the result. -/
theorem at_formula_rank {Adm : V → Prop} (fresh : RowComparisonAdmitsFresh Adm)
    {G D n q Γ b f ε v p c : V} (hD : D ⊆ (ω : V))
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hq : IsInternalSetFormula D n q)
    (comparison : ∀ a ca, a ∈ (ω : V) → internalSetHFDecode ca = a →
      ConstructibleRowComparison Adm G D a ca n q)
    (hb : b ∈ internalSetTerms (ω : V) 0 ^ n) (hf : f ∈ internalSetTerms (ω : V) 0 ^ D)
    (hε : IsInternalSetTerm (ω : V) 0 ε) (hv : IsInternalSetTerm (ω : V) 0 v)
    (hp : IsInternalSetTerm (ω : V) 0 p) (hAdm : Adm (rowComparisonInput Γ n b f ε v))
    (hc : internalSetHFDecode c = q) (hNP : RowHFNameIn Γ p c) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ (constructibleRowTruth (succ (rank q)) ε v p)
      (internalSetSubst (ω : V) 0 b f (internalSetRelativize G q)) := by
  let a := succ (rank q)
  have ha : a ∈ (ω : V) := (hq.mono_free hD).constructibleTruthRow_certificates.1
  obtain ⟨ca,_,hca⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
    (mem_cumulativeHierarchy_omega_of_mem_omega ha)
  exact discharge_rankName fresh ha (mem_succ_self _) hG hq (comparison a ca ha hca)
    hb hf hε hv hp hAdm hc hNP

end ConstructibleRowComparison
end LO.FirstOrder.SetTheory
