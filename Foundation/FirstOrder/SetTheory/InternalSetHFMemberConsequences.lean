module

public import Foundation.FirstOrder.SetTheory.InternalSetRawAssignmentPrepend
public import Foundation.FirstOrder.SetTheory.InternalSetNamedConsequences
public import Foundation.FirstOrder.SetTheory.InternalSetHFMembersName
public import Foundation.FirstOrder.SetTheory.InternalSetExistentialTupleOpening

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A signed consequence of the membership name, with a separate,
unchanged family of old parameters. All arities, assignments, terms,
contexts, presentations and proof lengths in this relation are native. -/
def InternalSetHFMemberConsequences (T n c p q : V) : Prop :=
  ∀ w b Γ, IsInternalSetTerm (ω : V) (0 : V) w →
    b ∈ internalSetTerms (ω : V) (0 : V) ^ n →
    IsInternalSetSequent Γ →
    (∀ i ∈ n, internalSetNeg (internalSetSyntacticSubst (b ‘ i)
      ((internalSetHFNameAssignment n c) ‘ i)) ∈ Γ) →
      InternalSetTaitProvable T
        (insert (internalSetNeg (internalSetSyntacticSubst w (internalSetHFMembersName q)))
          (insert (internalSetSubst (ω : V) 0 (internalSetBoundCons n w b)
            internalSetFreeIdentityMap p) Γ))

instance InternalSetHFMemberConsequences.definable :
    ℒₛₑₜ-relation₅[V] InternalSetHFMemberConsequences := by
  unfold InternalSetHFMemberConsequences
  definability

theorem InternalSetHFMemberConsequences.mono {T U n c p q : V}
    (h : InternalSetHFMemberConsequences T n c p q) (hTU : T ⊆ U) :
    InternalSetHFMemberConsequences U n c p q := by
  intro w b Γ hw hb hΓ hNames
  exact (h w b Γ hw hb hΓ hNames).mono hTU

private theorem head_consequence {T n c p x w b Γ : V}
    (hn : n ∈ (ω : V))
    (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hHead : InternalSetNamedConsequences T (succ n)
      (internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n x c)) p)
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hΓ : IsInternalSetSequent Γ)
    (hNames : ∀ i ∈ n, internalSetNeg (internalSetSyntacticSubst (b ‘ i)
      ((internalSetHFNameAssignment n c) ‘ i)) ∈ Γ) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst w (internalSetHFName x)))
        (insert (internalSetSubst (ω : V) 0 (internalSetBoundCons n w b)
          internalSetFreeIdentityMap p) Γ)) := by
  let P : V := internalSetSubst (ω : V) 0 (internalSetBoundCons n w b)
    internalSetFreeIdentityMap p
  let A : V := internalSetSyntacticSubst w (internalSetHFName x)
  let Θ : V := insert (internalSetNeg A) (insert P Γ)
  have hCons := internalSetBoundCons_mem_function hn hb hw
  have hP : IsInternalSetOpenFormula P :=
    (hp.mono_free (empty_subset (ω : V))).subst zero_mem_ω hCons
      internalSetFreeIdentityMap_mem_function
  have hA : IsInternalSetOpenFormula A :=
    ((internalSetHFName_formula x).mono_free (empty_subset (ω : V))).syntacticSubst hw
  have hΘ : IsInternalSetSequent Θ := (hΓ.insert hP).insert hA.neg
  have hNewNames : ∀ i ∈ succ n, internalSetNeg
      (internalSetSyntacticSubst ((internalSetBoundCons n w b) ‘ i)
        ((internalSetHFNameAssignment (succ n)
          (internalSetRawAssignmentPrepend n x c)) ‘ i)) ∈ Θ := by
    intro i hi
    rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j,hj,rfl⟩
    · rw [internalSetBoundCons_zero hn hb hw,
        internalSetHFNameAssignment_rawPrepend_zero hn]
      simp [Θ,A]
    · rw [internalSetBoundCons_succ hn hb hw hj,
        internalSetHFNameAssignment_rawPrepend_succ hn hj]
      have hOld := hNames j hj
      rw [internalSetHFNameAssignment_value hj] at hOld
      exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hOld)))
  have hProof := hHead (internalSetBoundCons n w b) Θ hCons hΘ hNewNames
  exact hProof.weaken hΘ (by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · simp
    · exact hz)

/-- Native membership-name exhaustion lifts any supplied body compiler
on decoded members. Rank induction traverses only the bounding
presentation's tail; the old parameter graph, body, term assignment and
side context are never reassigned. The motive uses only native definable
proof relations, not an external evaluation or semantic reflection rule. -/
theorem internalSetHFMemberConsequences_of_body {T n c p q : V}
    (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hBody : ∀ d, internalSetHFDecode d ∈ internalSetHFDecode q →
      InternalSetNamedConsequences T (succ n)
        (internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) p) :
    InternalSetHFMemberConsequences T n c p q := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hAll : ∀ q : V, True →
      (∀ d, internalSetHFDecode d ∈ internalSetHFDecode q →
        InternalSetNamedConsequences T (succ n)
          (internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) p) →
      InternalSetHFMemberConsequences T n c p q := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun q ↦ (∀ d, internalSetHFDecode d ∈ internalSetHFDecode q →
        InternalSetNamedConsequences T (succ n)
          (internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) p) →
        InternalSetHFMemberConsequences T n c p q) (by definability)
    intro q _ ih hEach
    by_cases hq : IsKPair q
    · obtain ⟨x,y,rfl⟩ := hq
      have hHead := hEach x (by
        rw [internalSetHFDecode_kpair]
        exact mem_insert.mpr (.inl rfl))
      have hTail : InternalSetHFMemberConsequences T n c p y :=
        ih y trivial (rank_lt_kpair_right x y) (fun d hd ↦ hEach d (by
          rw [internalSetHFDecode_kpair]
          exact mem_insert.mpr (.inr hd)))
      intro w b Γ hw hb hΓ hNames
      have hHeadProof := head_consequence hn hp hHead hw hb hΓ hNames
      have hTailProof := hTail w b Γ hw hb hΓ hNames
      have hBoth := hHeadProof.and_intro_context hTailProof
      simpa only [internalSetHFMembersName_kpair,internalSetSyntacticSubst,internalSetSubst,
        internalSetSubstAt_or zero_mem_ω,internalSetNeg_or] using hBoth
    · intro w b Γ hw hb hΓ _hNames
      have hP : IsInternalSetOpenFormula
          (internalSetSubst (ω : V) 0 (internalSetBoundCons n w b)
            internalSetFreeIdentityMap p) :=
        (hp.mono_free (empty_subset (ω : V))).subst zero_mem_ω
          (internalSetBoundCons_mem_function hn hb hw) internalSetFreeIdentityMap_mem_function
      rw [internalSetHFMembersName_of_not_pair hq,internalSetSyntacticSubst,internalSetSubst,
        internalSetSubstAt_falsum zero_mem_ω,internalSetNeg_falsum]
      exact internalSetTaitProvable_verum
        ((hΓ.insert hP).insert (isInternalSetFormula_verum_iff.mpr zero_mem_ω)) (by simp)
  exact hAll q trivial hBody

/-- An actual membership-name instance discharges the signed guard by a
native cut. No name existence, unique witness, or external enumeration
of the bounded members is assumed. -/
theorem InternalSetHFMemberConsequences.of_instance {T n c p q w b Γ : V}
    (h : InternalSetHFMemberConsequences T n c p q)
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hΓ : IsInternalSetSequent Γ)
    (hNames : ∀ i ∈ n, internalSetNeg (internalSetSyntacticSubst (b ‘ i)
      ((internalSetHFNameAssignment n c) ‘ i)) ∈ Γ)
    (hMember : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst w (internalSetHFMembersName q)) Γ)) :
    InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 (internalSetBoundCons n w b)
        internalSetFreeIdentityMap p) Γ) := by
  have hSigned := h w b Γ hw hb hΓ hNames
  have hP := hSigned.sequent.2
    (internalSetSubst (ω : V) 0 (internalSetBoundCons n w b) internalSetFreeIdentityMap p) (by simp)
  have hM := hMember.sequent.2
    (internalSetSyntacticSubst w (internalSetHFMembersName q)) (by simp)
  have hMember' := hMember.weaken ((hΓ.insert hP).insert hM) (by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · simp
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hz))))
  exact hMember'.cut hSigned (hΓ.insert hP) hM

end LO.FirstOrder.SetTheory
