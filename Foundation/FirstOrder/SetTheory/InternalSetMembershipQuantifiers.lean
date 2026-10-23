module

public import Foundation.FirstOrder.SetTheory.InternalSetQuantifierTupleRules
public import Foundation.FirstOrder.SetTheory.InternalSetTaitContextualTransport

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Membership-bounded universal quantification over a native term.
The inserted binder shifts the bound indices of the bounding term. -/
noncomputable def internalSetMembershipBall (s p : V) : V :=
  internalSetAll (internalSetOr
    (internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift s)) p)

/-- Membership-bounded existential quantification over a native term. -/
noncomputable def internalSetMembershipBex (s p : V) : V :=
  internalSetExs (internalSetAnd
    (internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift s)) p)

instance internalSetMembershipBall.definable :
    ℒₛₑₜ-function₂[V] internalSetMembershipBall := by
  unfold internalSetMembershipBall
  definability

instance internalSetMembershipBex.definable :
    ℒₛₑₜ-function₂[V] internalSetMembershipBex := by
  unfold internalSetMembershipBex
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem bound_zero_term :
    IsInternalSetTerm (ω : V) (1 : V) (internalSetBvar (0 : V)) :=
  isInternalSetTerm_bvar_iff.mpr ⟨one_mem_ω,by simp [one_def,zero_def]⟩

private theorem ball_body_formula {s p : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    IsInternalSetFormula (ω : V) (1 : V) (internalSetOr
      (internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift s)) p) := by
  exact isInternalSetFormula_or_iff.mpr
    ⟨isInternalSetFormula_nrel_iff.mpr
      ⟨one_mem_ω,by simp,bound_zero_term,by simpa only [num_succ_def,cast_zero_def] using hs.shift⟩,hp⟩

private theorem bex_body_formula {s p : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    IsInternalSetFormula (ω : V) (1 : V) (internalSetAnd
      (internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift s)) p) := by
  exact isInternalSetFormula_and_iff.mpr
    ⟨isInternalSetFormula_rel_iff.mpr
      ⟨one_mem_ω,by simp,bound_zero_term,by simpa only [num_succ_def,cast_zero_def] using hs.shift⟩,hp⟩

theorem internalSetMembershipBall_formula {s p : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    IsInternalSetOpenFormula (internalSetMembershipBall s p) := by
  exact isInternalSetFormula_all_iff.mpr
    ⟨zero_mem_ω,by simpa only [num_succ_def,cast_zero_def] using ball_body_formula hs hp⟩

theorem internalSetMembershipBex_formula {s p : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    IsInternalSetOpenFormula (internalSetMembershipBex s p) := by
  exact isInternalSetFormula_exs_iff.mpr
    ⟨zero_mem_ω,by simpa only [num_succ_def,cast_zero_def] using bex_body_formula hs hp⟩

/-- Literal NNF duality holds even before grammar is supplied. -/
theorem internalSetNeg_membershipBall (s p : V) :
    internalSetNeg (internalSetMembershipBall s p) =
      internalSetMembershipBex s (internalSetNeg p) := by
  simp only [internalSetMembershipBall,internalSetMembershipBex,
    internalSetNeg_all,internalSetNeg_or,internalSetNeg_nrel]

theorem internalSetNeg_membershipBex (s p : V) :
    internalSetNeg (internalSetMembershipBex s p) =
      internalSetMembershipBall s (internalSetNeg p) := by
  simp only [internalSetMembershipBall,internalSetMembershipBex,
    internalSetNeg_exs,internalSetNeg_and,internalSetNeg_rel]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem term_action_shift_zero {s : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s) (b : V) :
    internalSetTermSubst b internalSetFreeIdentityMap (internalSetTermShift s) = s := by
  obtain ⟨i,hi,rfl⟩ := hs.exists_fvar_of_zero
  rw [internalSetTermShift_fvar,internalSetTermSubst_fvar,internalSetFreeIdentityMap_value hi]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem term_action_open_zero {s : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s) (b : V) :
    internalSetTermSubst b internalSetFreeShiftMap (internalSetTermShift s) =
      internalSetTermFreeShift s := by
  obtain ⟨i,_hi,rfl⟩ := hs.exists_fvar_of_zero
  rw [internalSetTermShift_fvar,internalSetTermFreeShift,internalSetTermSubst_fvar,
    internalSetTermSubst_fvar]

/-- A scalar instance of the bounded universal body has the literal
membership guard and the ordinary capture-avoiding body instance. -/
theorem internalSetSyntacticSubst_membershipBallBody {s : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s) (t p : V) :
    internalSetSyntacticSubst t (internalSetOr
      (internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift s)) p) =
      internalSetOr (internalSetNRel (1 : V) t s) (internalSetSyntacticSubst t p) := by
  simp only [internalSetSyntacticSubst,internalSetSubst,
    internalSetSubstAt_or zero_mem_ω,internalSetSubstAt_nrel zero_mem_ω,
    internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero,
    internalSetTermSubst_bvar,internalSetBoundSingletonMap_value,term_action_shift_zero hs]

theorem internalSetSyntacticSubst_membershipBexBody {s : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s) (t p : V) :
    internalSetSyntacticSubst t (internalSetAnd
      (internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift s)) p) =
      internalSetAnd (internalSetRel (1 : V) t s) (internalSetSyntacticSubst t p) := by
  simp only [internalSetSyntacticSubst,internalSetSubst,
    internalSetSubstAt_and zero_mem_ω,internalSetSubstAt_rel zero_mem_ω,
    internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero,
    internalSetTermSubst_bvar,internalSetBoundSingletonMap_value,term_action_shift_zero hs]

/-- Fresh opening shifts all old free labels, including the bound term. -/
theorem internalSetSyntacticFree_membershipBallBody {s : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s) (p : V) :
    internalSetSyntacticFree (internalSetOr
      (internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift s)) p) =
      internalSetOr (internalSetNRel (1 : V) (internalSetFvar (0 : V))
        (internalSetTermFreeShift s)) (internalSetSyntacticFree p) := by
  simp only [internalSetSyntacticFree,internalSetSubst,
    internalSetSubstAt_or zero_mem_ω,internalSetSubstAt_nrel zero_mem_ω,
    internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero,
    internalSetTermSubst_bvar,internalSetBoundSingletonMap_value,term_action_open_zero hs]

theorem internalSetSyntacticFree_membershipBexBody {s : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s) (p : V) :
    internalSetSyntacticFree (internalSetAnd
      (internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift s)) p) =
      internalSetAnd (internalSetRel (1 : V) (internalSetFvar (0 : V))
        (internalSetTermFreeShift s)) (internalSetSyntacticFree p) := by
  simp only [internalSetSyntacticFree,internalSetSubst,
    internalSetSubstAt_and zero_mem_ω,internalSetSubstAt_rel zero_mem_ω,
    internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero,
    internalSetTermSubst_bvar,internalSetBoundSingletonMap_value,term_action_open_zero hs]

/-- Shift free labels while retaining the one existing bound variable.
This is substitution at depth one, not the zero-context shift operation. -/
noncomputable def internalSetBinderFreeShift (p : V) : V :=
  internalSetSubstAt (ω : V) 0 ∅ internalSetFreeShiftMap (1 : V) p

instance internalSetBinderFreeShift.definable :
    ℒₛₑₜ-function₁[V] internalSetBinderFreeShift := by
  unfold internalSetBinderFreeShift
  exact Language.DefinableFunction₂.comp
    (F := internalSetSubstAt (ω : V) 0 ∅ internalSetFreeShiftMap)
    (Language.DefinableFunction.const (1 : V)) (Language.DefinableFunction.projection 0)

theorem IsInternalSetFormula.binderFreeShift {p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    IsInternalSetFormula (ω : V) (1 : V) (internalSetBinderFreeShift p) := by
  have hAll : IsInternalSetOpenFormula (internalSetAll p) :=
    isInternalSetFormula_all_iff.mpr
      ⟨zero_mem_ω,by simpa only [num_succ_def,cast_zero_def] using hp⟩
  have hShift := hAll.syntacticShift
  rw [internalSetSyntacticShift,internalSetSubst_all] at hShift
  simpa only [internalSetBinderFreeShift,num_succ_def,cast_zero_def] using
    (isInternalSetFormula_all_iff.mp hShift).2

theorem internalSetBinderFreeShift_neg {p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    internalSetBinderFreeShift (internalSetNeg p) =
      internalSetNeg (internalSetBinderFreeShift p) :=
  internalSetSubstAt_neg hp one_mem_ω

private theorem one_bound_action :
    internalSetTermSubst
      (internalSetSubstBoundAt (ω : V) 0 ∅ internalSetFreeShiftMap (1 : V))
      (internalSetSubstFreeAt (ω : V) 0 ∅ internalSetFreeShiftMap (1 : V))
      (internalSetBvar (0 : V)) = internalSetBvar (0 : V) := by
  rw [internalSetTermSubst_bvar]
  change (internalSetSubstBoundAt (ω : V) 0 ∅ internalSetFreeShiftMap (succ (0 : V))) ‘ 0 = _
  rw [internalSetSubstBoundAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero]
  exact internalSetBoundLift_zero zero_mem_ω zero_mem_ω
    (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2

private theorem one_free_action {s : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s) :
    internalSetTermSubst
      (internalSetSubstBoundAt (ω : V) 0 ∅ internalSetFreeShiftMap (1 : V))
      (internalSetSubstFreeAt (ω : V) 0 ∅ internalSetFreeShiftMap (1 : V))
      (internalSetTermShift s) = internalSetTermShift (internalSetTermFreeShift s) := by
  obtain ⟨i,hi,rfl⟩ := hs.exists_fvar_of_zero
  simp only [internalSetTermShift_fvar,internalSetTermSubst_fvar]
  change (internalSetSubstFreeAt (ω : V) 0 ∅ internalSetFreeShiftMap (succ (0 : V))) ‘ i = _
  simp only [internalSetSubstFreeAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstContextAt_zero,internalSetSubstFreeAt_zero,
    internalSetShiftMap_value internalSetFreeShiftMap_mem_function hi,
    internalSetFreeShiftMap_value hi,internalSetTermShift_fvar,
    internalSetTermFreeShift,internalSetTermSubst_fvar]

theorem internalSetSyntacticShift_membershipBall {s : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s) (p : V) :
    internalSetSyntacticShift (internalSetMembershipBall s p) =
      internalSetMembershipBall (internalSetTermFreeShift s) (internalSetBinderFreeShift p) := by
  unfold internalSetSyntacticShift internalSetMembershipBall internalSetSubst
  rw [internalSetSubstAt_all zero_mem_ω]
  have hOne : succ (0 : V) = (1 : V) := rfl
  rw [hOne,internalSetSubstAt_or one_mem_ω,internalSetSubstAt_nrel one_mem_ω,
    one_bound_action,one_free_action hs]
  rfl

theorem internalSetSyntacticShift_membershipBex {s : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s) (p : V) :
    internalSetSyntacticShift (internalSetMembershipBex s p) =
      internalSetMembershipBex (internalSetTermFreeShift s) (internalSetBinderFreeShift p) := by
  unfold internalSetSyntacticShift internalSetMembershipBex internalSetSubst
  rw [internalSetSubstAt_exs zero_mem_ω]
  have hOne : succ (0 : V) = (1 : V) := rfl
  rw [hOne,internalSetSubstAt_and one_mem_ω,internalSetSubstAt_rel one_mem_ω,
    one_bound_action,one_free_action hs]
  rfl

/-- Bounded existential introduction is an actual native conjunction
step followed by existential introduction, retaining the common context. -/
theorem InternalSetTaitProvable.membershipBex_intro_context {T Γ s p t : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hMem : InternalSetTaitProvable T (insert (internalSetRel (1 : V) t s) Γ))
    (hP : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ)) :
    InternalSetTaitProvable T (insert (internalSetMembershipBex s p) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hMem.sequent.subset (by intro q hq; simp [hq])
  apply InternalSetTaitProvable.exs_intro_context (bex_body_formula hs hp) ht hΓ
  rw [internalSetSyntacticSubst_membershipBexBody hs]
  exact hMem.and_intro_context hP

/-- Bounded universal elimination uses the supplied membership proof;
no semantic interpretation of either premise replaces a native cut. -/
theorem InternalSetTaitProvable.membershipBall_elim_context {T Γ s p t : V}
    (h : InternalSetTaitProvable T (insert (internalSetMembershipBall s p) Γ))
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hMem : InternalSetTaitProvable T (insert (internalSetRel (1 : V) t s) Γ)) :
    InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ) := by
  have hInst := h.all_elim_context (ball_body_formula hs hp) ht
  rw [internalSetSyntacticSubst_membershipBallBody hs] at hInst
  have hImp : InternalSetTaitProvable T (insert
      (internalSetImp (internalSetRel (1 : V) t s) (internalSetSyntacticSubst t p)) Γ) := by
    simpa only [internalSetImp,internalSetNeg_rel] using hInst
  exact hImp.modusPonens_context hMem

/-- Fresh bounded universal introduction shifts the entire old context,
the bounding term, and the body's pre-existing free names. -/
theorem InternalSetTaitProvable.membershipBall_intro_context {T Γ s p : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T (insert
      (internalSetOr (internalSetNRel (1 : V) (internalSetFvar (0 : V))
        (internalSetTermFreeShift s)) (internalSetSyntacticFree p))
      (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T (insert (internalSetMembershipBall s p) Γ) := by
  apply InternalSetTaitProvable.all_intro_context (ball_body_formula hs hp) hΓ
  simpa only [internalSetSyntacticFree_membershipBallBody hs] using h

/-- The dual bounded existential case rule uses its actual opened body
in the same shifted eigenvariable context as ordinary existential elimination. -/
theorem InternalSetTaitProvable.membershipBex_elim_context {T Γ s p : V}
    (h : InternalSetTaitProvable T (insert (internalSetMembershipBex s p) Γ))
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hΓ : IsInternalSetSequent Γ)
    (hCase : InternalSetTaitProvable T (insert (internalSetNeg
      (internalSetAnd (internalSetRel (1 : V) (internalSetFvar (0 : V))
        (internalSetTermFreeShift s)) (internalSetSyntacticFree p)))
      (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T Γ := by
  apply h.exs_elim (bex_body_formula hs hp) hΓ
  simpa only [internalSetSyntacticFree_membershipBexBody hs] using hCase

end LO.FirstOrder.SetTheory
