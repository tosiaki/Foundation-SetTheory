module

public import Foundation.FirstOrder.SetTheory.InternalSetHFMemberConsequences
public import Foundation.FirstOrder.SetTheory.InternalSetHFMembersProofs
public import Foundation.FirstOrder.SetTheory.InternalSetMembershipQuantifierSubstitution

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fresh_term :
    IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem term_at {n b i : V}
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hi : i ∈ n) :
    IsInternalSetTerm (ω : V) (0 : V) (b ‘ i) :=
  mem_internalSetTerms.mp (range_subset_of_mem_function hb _ (value_mem_range hb hi))

/-- Membership-name processing and actual membership coverage supply
bounded universal proof compilation. Only the separate bounding
presentation is traversed; all original named parameters remain fixed. -/
theorem InternalSetNamedConsequences.membershipBall_hf {T n c p i : V}
    (hi : i ∈ n) (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hMembers : InternalSetHFMemberConsequences T n c p (c ‘ i))
    (hCoverage : InternalSetNameMembershipCoverage T
      (internalSetHFName (c ‘ i)) (internalSetHFMembersName (c ‘ i))) :
    InternalSetNamedConsequences T n (internalSetHFNameAssignment n c)
      (internalSetMembershipBall (internalSetBvar i) p) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have ht : IsInternalSetTerm (∅ : V) n (internalSetBvar i) :=
    isInternalSetTerm_bvar_iff.mpr ⟨hn,hi⟩
  intro b Γ hb hΓ hNames
  rw [internalSetSubst_membershipBall ht hb p,internalSetTermSubst_bvar]
  apply InternalSetTaitProvable.membershipBall_intro_context (term_at hb hi)
    (internalSetSubstBody_formula hp hb) hΓ
  let b' : V := internalSetFreeShiftTuple b
  let M : V := internalSetRel (1 : V) (internalSetFvar (0 : V)) (b' ‘ i)
  let Δ : V := insert (internalSetNeg M) (internalSetShiftSequent Γ)
  have hb' : b' ∈ internalSetTerms (ω : V) (0 : V) ^ n :=
    internalSetFreeShiftTuple_mem_function hb
  have hM : IsInternalSetOpenFormula M :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,by simp,fresh_term,term_at hb' hi⟩
  have hΔ : IsInternalSetSequent Δ := hΓ.shift.insert hM.neg
  have hShiftNames := internalSetShiftSequent_name_guards hb
    (fun j hj ↦ internalSetHFNameAssignment_formula (c := c) hj) hNames
  have hΔNames : ∀ j ∈ n, internalSetNeg
      (internalSetSyntacticSubst (b' ‘ j) ((internalSetHFNameAssignment n c) ‘ j)) ∈ Δ := by
    intro j hj
    exact mem_insert.mpr (.inr (hShiftNames j hj))
  have hNameF : IsInternalSetOpenFormula
      (internalSetSyntacticSubst (b' ‘ i) (internalSetHFName (c ‘ i))) :=
    ((internalSetHFName_formula _).mono_free (empty_subset _)).syntacticSubst (term_at hb' hi)
  have hGuard := hΔNames i hi
  rw [internalSetHFNameAssignment_value hi] at hGuard
  have hName : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (b' ‘ i) (internalSetHFName (c ‘ i))) Δ) :=
    internalSetTaitProvable_closed
      (p := internalSetSyntacticSubst (b' ‘ i) (internalSetHFName (c ‘ i)))
      (hΔ.insert hNameF) (by simp) (by simp [hGuard])
  have hMem : InternalSetTaitProvable T (insert M Δ) :=
    internalSetTaitProvable_closed (p := M) (hΔ.insert hM) (by simp) (by simp [Δ])
  have hMember := hCoverage.of_instances fresh_term (term_at hb' hi) hName hMem
  have hBody := hMembers.of_instance fresh_term hb' hΔ hΔNames hMember
  let P : V := internalSetSubst (ω : V) 0
    (internalSetBoundCons n (internalSetFvar (0 : V)) b') internalSetFreeIdentityMap p
  have hSwap : insert P Δ =
      insert (internalSetNeg M) (insert P (internalSetShiftSequent Γ)) := by
    ext q
    simp [Δ,or_left_comm]
  have hSigned : InternalSetTaitProvable T
      (insert (internalSetNeg M) (insert P (internalSetShiftSequent Γ))) := hSwap ▸ hBody
  have hOut := hSigned.imp_intro_context hM
  rw [internalSetSyntacticFree_substBody_of_closed hp hb]
  change InternalSetTaitProvable T
    (insert (internalSetOr
      (internalSetNRel (1 : V) (internalSetFvar (0 : V))
        (internalSetTermFreeShift (b ‘ i))) P) (internalSetShiftSequent Γ))
  rw [← internalSetFreeShiftTuple_value hb hi]
  simpa only [internalSetImp,internalSetNeg_rel,M] using hOut

/-- An actual name witness, the compiled body at its presentation, and
an actual signed membership diagram introduce the bounded existential.
No semantic witness is substituted for a native term. -/
theorem InternalSetNamedConsequences.membershipBex_hf {T n c p i d : V}
    (hi : i ∈ n) (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hBody : InternalSetNamedConsequences T (succ n)
      (internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) p)
    (hMember : InternalSetNameRel T (1 : V)
      (internalSetHFName d) (internalSetHFName (c ‘ i)))
    (hExists : InternalSetTaitProvable T ({internalSetExs (internalSetHFName d)} : V)) :
    InternalSetNamedConsequences T n (internalSetHFNameAssignment n c)
      (internalSetMembershipBex (internalSetBvar i) p) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have ht : IsInternalSetTerm (∅ : V) n (internalSetBvar i) :=
    isInternalSetTerm_bvar_iff.mpr ⟨hn,hi⟩
  have hSource := internalSetMembershipBex_source_formula ht hp
  intro b Γ hb hΓ hNames
  let R : V := internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
    (internalSetMembershipBex (internalSetBvar i) p)
  let Θ : V := insert R Γ
  let A : V := internalSetSyntacticSubst (internalSetFvar (0 : V)) (internalSetHFName d)
  let Δ : V := insert (internalSetNeg A) (internalSetShiftSequent Θ)
  let b' : V := internalSetFreeShiftTuple b
  have hR : IsInternalSetOpenFormula R :=
    (hSource.mono_free (empty_subset _)).subst zero_mem_ω hb internalSetFreeIdentityMap_mem_function
  have hΘ : IsInternalSetSequent Θ := hΓ.insert hR
  have hA : IsInternalSetOpenFormula A :=
    ((internalSetHFName_formula d).mono_free (empty_subset _)).syntacticSubst fresh_term
  have hΔ : IsInternalSetSequent Δ := hΘ.shift.insert hA.neg
  have hb' : b' ∈ internalSetTerms (ω : V) (0 : V) ^ n :=
    internalSetFreeShiftTuple_mem_function hb
  have hCons := internalSetBoundCons_mem_function hn hb' fresh_term
  have hOldIncl : internalSetShiftSequent Γ ⊆ Δ := by
    intro q hq
    have hΓΘ : Γ ⊆ Θ := by intro q hq; simp [Θ,hq]
    exact mem_insert.mpr (.inr (internalSetShiftSequent_mono hΓΘ q hq))
  have hShiftNames := internalSetShiftSequent_name_guards hb
    (fun j hj ↦ internalSetHFNameAssignment_formula (c := c) hj) hNames
  have hOldNames : ∀ j ∈ n, internalSetNeg
      (internalSetSyntacticSubst (b' ‘ j) ((internalSetHFNameAssignment n c) ‘ j)) ∈ Δ := by
    intro j hj
    exact hOldIncl _ (hShiftNames j hj)
  have hNewNames : ∀ j ∈ succ n, internalSetNeg
      (internalSetSyntacticSubst
        ((internalSetBoundCons n (internalSetFvar (0 : V)) b') ‘ j)
        ((internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) ‘ j)) ∈ Δ := by
    intro j hj
    rcases internalAssignmentIndex_cases hn hj with rfl | ⟨k,hk,rfl⟩
    · rw [internalSetBoundCons_zero hn hb' fresh_term,
        internalSetHFNameAssignment_rawPrepend_zero hn]
      simp [Δ,A]
    · rw [internalSetBoundCons_succ hn hb' fresh_term hk,
        internalSetHFNameAssignment_rawPrepend_succ hn hk]
      have hOld := hOldNames k hk
      rw [internalSetHFNameAssignment_value hk] at hOld
      exact hOld
  have hPred := hBody (internalSetBoundCons n (internalSetFvar (0 : V)) b') Δ hCons hΔ hNewNames
  have hNameD : InternalSetTaitProvable T (insert A Δ) :=
    internalSetTaitProvable_closed (p := A) (hΔ.insert hA) (by simp) (by simp [Δ])
  have hNameCF : IsInternalSetOpenFormula
      (internalSetSyntacticSubst (b' ‘ i) (internalSetHFName (c ‘ i))) :=
    ((internalSetHFName_formula _).mono_free (empty_subset _)).syntacticSubst (term_at hb' hi)
  have hGuard := hOldNames i hi
  rw [internalSetHFNameAssignment_value hi] at hGuard
  have hNameC : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (b' ‘ i) (internalSetHFName (c ‘ i))) Δ) :=
    internalSetTaitProvable_closed
      (p := internalSetSyntacticSubst (b' ‘ i) (internalSetHFName (c ‘ i)))
      (hΔ.insert hNameCF) (by simp) (by simp [hGuard])
  have hMem := hMember.of_instances fresh_term (term_at hb' hi) hNameD hNameC
  have hPredInst : InternalSetTaitProvable T (insert
      (internalSetSyntacticSubst (internalSetFvar (0 : V))
        (internalSetSubstAt (ω : V) 0 b' internalSetFreeIdentityMap (1 : V) p)) Δ) := by
    rw [internalSetSyntacticSubst_substBody (hp.mono_free (empty_subset _)) hb' fresh_term]
    exact hPred
  have hBex := InternalSetTaitProvable.membershipBex_intro_context (term_at hb' hi)
    (internalSetSubstBody_formula hp hb') fresh_term hMem hPredInst
  have hShiftR : InternalSetTaitProvable T
      (insert (internalSetSyntacticShift R) Δ) := by
    change InternalSetTaitProvable T (insert (internalSetSyntacticShift
      (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetMembershipBex (internalSetBvar i) p))) Δ)
    rw [internalSetSyntacticShift_subst_closed hSource hb,
      internalSetSubst_membershipBex ht hb' p,internalSetTermSubst_bvar]
    exact hBex
  have hPresent : internalSetSyntacticShift R ∈ Δ := by
    have hh : internalSetSyntacticShift R ∈ internalSetShiftSequent Θ :=
      mem_internalSetShiftSequent.mpr ⟨R,by simp [Θ],rfl⟩
    simp [Δ,hh]
  have hCase : InternalSetTaitProvable T Δ := hShiftR.weaken hΔ (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hPresent
    · exact hq)
  have hExistsΘ := hExists.weaken
    (hΘ.insert (isInternalSetSequent_singleton_iff.mp hExists.sequent)) (by simp)
  apply hExistsΘ.exs_elim ((internalSetHFName_formula d).mono_free (empty_subset _)) hΘ
  rw [internalSetSyntacticFree_eq_subst_of_closed (internalSetHFName_formula d)]
  exact hCase

end LO.FirstOrder.SetTheory
