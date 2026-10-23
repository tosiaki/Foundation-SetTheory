module

public import Foundation.FirstOrder.SetTheory.InternalSetMembershipQuantifiers
public import Foundation.FirstOrder.SetTheory.InternalSetClosedGraphCallSubstitution
public import Foundation.FirstOrder.SetTheory.MembershipBounded

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The native bounded universal constructor works in every native
source context, not only the zero-target context of its proof rules. -/
theorem internalSetMembershipBall_source_formula {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (succ n) p) :
    IsInternalSetFormula X n (internalSetMembershipBall t p) := by
  have hZero : IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
    apply isInternalSetTerm_bvar_iff.mpr
    refine ⟨ω_succ_closed ht.1,?_⟩
    letI := IsOrdinal.nat ht.1
    have hh : (∅ : V) ∈ succ n :=
      IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
    simpa only [zero_def] using hh
  exact isInternalSetFormula_all_iff.mpr ⟨ht.1,
    isInternalSetFormula_or_iff.mpr
      ⟨isInternalSetFormula_nrel_iff.mpr
        ⟨ω_succ_closed ht.1,by simp,hZero,ht.shift⟩,hp⟩⟩

theorem internalSetMembershipBex_source_formula {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (succ n) p) :
    IsInternalSetFormula X n (internalSetMembershipBex t p) := by
  have hNeg := (internalSetMembershipBall_source_formula ht hp.neg).neg
  simpa only [internalSetNeg_membershipBall,internalSetNeg_neg hp] using hNeg

/-- Simultaneously substituting all old parameters leaves precisely one
bound variable in the body, at any native source arity. -/
theorem internalSetSubstBody_formula {n p b : V}
    (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    IsInternalSetFormula (ω : V) (1 : V)
      (internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V) p) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hAll : IsInternalSetFormula (ω : V) n (internalSetAll p) :=
    isInternalSetFormula_all_iff.mpr ⟨hn,hp.mono_free (empty_subset _)⟩
  have hSub := hAll.subst zero_mem_ω hb internalSetFreeIdentityMap_mem_function
  rw [internalSetSubst_all] at hSub
  simpa only [num_succ_def,cast_zero_def] using (isInternalSetFormula_all_iff.mp hSub).2

/-- Raw simultaneous substitution commutes with bounded universal
quantification. Only the bounding term needs source grammar here; the
body may be an arbitrary raw native object. -/
theorem internalSetSubst_membershipBall {n t b : V}
    (ht : IsInternalSetTerm (∅ : V) n t)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (p : V) :
    internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetMembershipBall t p) =
      internalSetMembershipBall (internalSetTermSubst b internalSetFreeIdentityMap t)
        (internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V) p) := by
  unfold internalSetMembershipBall internalSetSubst
  rw [internalSetSubstAt_all zero_mem_ω]
  rw [internalSetSubstAt_or (ω_succ_closed zero_mem_ω),
    internalSetSubstAt_nrel (ω_succ_closed zero_mem_ω)]
  simp only [internalSetSubstBoundAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstFreeAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero,
    internalSetTermSubst_bvar,internalSetBoundLift_zero ht.1 zero_mem_ω hb,
    internalSetTermSubst_lift_shift ht zero_mem_ω hb
      internalSetFreeIdentityMap_mem_function (empty_subset (ω : V))]
  rfl

theorem internalSetSubst_membershipBex {n t b : V}
    (ht : IsInternalSetTerm (∅ : V) n t)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (p : V) :
    internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetMembershipBex t p) =
      internalSetMembershipBex (internalSetTermSubst b internalSetFreeIdentityMap t)
        (internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V) p) := by
  unfold internalSetMembershipBex internalSetSubst
  rw [internalSetSubstAt_exs zero_mem_ω]
  rw [internalSetSubstAt_and (ω_succ_closed zero_mem_ω),
    internalSetSubstAt_rel (ω_succ_closed zero_mem_ω)]
  simp only [internalSetSubstBoundAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstFreeAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero,
    internalSetTermSubst_bvar,internalSetBoundLift_zero ht.1 zero_mem_ω hb,
    internalSetTermSubst_lift_shift ht zero_mem_ω hb
      internalSetFreeIdentityMap_mem_function (empty_subset (ω : V))]
  rfl

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Quotation of the external bounded constructor is its literal native
constructor. Free-name codes can be arbitrary and noninjective. -/
theorem quoteFormula_membershipBall {ξ : Type*} (freeCode : ξ → V) {n : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode (membershipBall t φ) =
      internalSetMembershipBall
        (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode t)
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
          SetSyntaxQuotation.setRelCode freeCode φ) := by
  simp only [membershipBall,quoteSetFormula_all,quoteSetFormula_or,
    quoteSetFormula_nrel,Matrix.cons_val_zero,Matrix.cons_val_one,
    quoteSetTerm_bvar,Fin.val_zero,cast_zero_def,
    ← internalSetTermShift_quoteTerm,internalSetMembershipBall]
  rfl

omit [V ⊧ₘ* 𝗭𝗙] in
theorem quoteFormula_membershipBex {ξ : Type*} (freeCode : ξ → V) {n : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode (membershipBex t φ) =
      internalSetMembershipBex
        (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode t)
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
          SetSyntaxQuotation.setRelCode freeCode φ) := by
  simp only [membershipBex,quoteSetFormula_exs,quoteSetFormula_and,
    quoteSetFormula_rel,Matrix.cons_val_zero,Matrix.cons_val_one,
    quoteSetTerm_bvar,Fin.val_zero,cast_zero_def,
    ← internalSetTermShift_quoteTerm,internalSetMembershipBex]
  rfl

omit [V ⊧ₘ* 𝗭𝗙] in
theorem quoteSetSemisentence_membershipBall {n : ℕ}
    (t : Semiterm ℒₛₑₜ Empty n) (φ : Semisentence ℒₛₑₜ (n + 1)) :
    SetSyntaxQuotation.quoteSetSemisentence (V := V) (membershipBall t φ) =
      internalSetMembershipBall
        (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode (Empty.elim : Empty → V) t)
        (SetSyntaxQuotation.quoteSetSemisentence φ) :=
  quoteFormula_membershipBall Empty.elim t φ

omit [V ⊧ₘ* 𝗭𝗙] in
theorem quoteSetSemisentence_membershipBex {n : ℕ}
    (t : Semiterm ℒₛₑₜ Empty n) (φ : Semisentence ℒₛₑₜ (n + 1)) :
    SetSyntaxQuotation.quoteSetSemisentence (V := V) (membershipBex t φ) =
      internalSetMembershipBex
        (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode (Empty.elim : Empty → V) t)
        (SetSyntaxQuotation.quoteSetSemisentence φ) :=
  quoteFormula_membershipBex Empty.elim t φ

/-- The fixed external bounded formula compiles to the native bounded
constructor at arbitrary native term assignments, not just quoted terms. -/
theorem internalSetSubst_quoteSetSemisentence_membershipBall {n : ℕ} {b : V}
    (t : Semiterm ℒₛₑₜ Empty n) (φ : Semisentence ℒₛₑₜ (n + 1))
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (n : V)) :
    internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (SetSyntaxQuotation.quoteSetSemisentence (membershipBall t φ)) =
      internalSetMembershipBall
        (internalSetTermSubst b internalSetFreeIdentityMap
          (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode (Empty.elim : Empty → V) t))
        (internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V)
          (SetSyntaxQuotation.quoteSetSemisentence φ)) := by
  rw [quoteSetSemisentence_membershipBall]
  exact internalSetSubst_membershipBall
    (IsInternalSetTerm.quoteTerm Empty.elim (fun x ↦ x.elim) t) hb _

theorem internalSetSubst_quoteSetSemisentence_membershipBex {n : ℕ} {b : V}
    (t : Semiterm ℒₛₑₜ Empty n) (φ : Semisentence ℒₛₑₜ (n + 1))
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (n : V)) :
    internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (SetSyntaxQuotation.quoteSetSemisentence (membershipBex t φ)) =
      internalSetMembershipBex
        (internalSetTermSubst b internalSetFreeIdentityMap
          (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode (Empty.elim : Empty → V) t))
        (internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V)
          (SetSyntaxQuotation.quoteSetSemisentence φ)) := by
  rw [quoteSetSemisentence_membershipBex]
  exact internalSetSubst_membershipBex
    (IsInternalSetTerm.quoteTerm Empty.elim (fun x ↦ x.elim) t) hb _

/-- Shift every old name guard pointwise with its term assignment.
Closed unary names are retained; native free labels in their instances
are shifted by the proof checker's actual context operation. -/
theorem internalSetShiftSequent_name_guards {n a b Γ : V}
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (ha : ∀ i ∈ n, IsInternalSetFormula (∅ : V) (1 : V) (a ‘ i))
    (hNames : ∀ i ∈ n, internalSetNeg (internalSetSyntacticSubst (b ‘ i) (a ‘ i)) ∈ Γ) :
    ∀ i ∈ n, internalSetNeg
      (internalSetSyntacticSubst ((internalSetFreeShiftTuple b) ‘ i) (a ‘ i)) ∈
        internalSetShiftSequent Γ := by
  intro i hi
  have ht : IsInternalSetTerm (ω : V) (0 : V) (b ‘ i) :=
    mem_internalSetTerms.mp (range_subset_of_mem_function hb _ (value_mem_range hb hi))
  have hGuard := ((ha i hi).mono_free (empty_subset (ω : V))).syntacticSubst ht
  have hShift : internalSetSyntacticShift
      (internalSetNeg (internalSetSyntacticSubst (b ‘ i) (a ‘ i))) ∈
        internalSetShiftSequent Γ :=
    mem_internalSetShiftSequent.mpr ⟨_,hNames i hi,rfl⟩
  rw [internalSetSyntacticShift_neg hGuard,
    internalSetSyntacticShift_subst_of_closed (ha i hi) ht] at hShift
  simpa only [internalSetFreeShiftTuple_value hb hi] using hShift

/-- After adding the fresh head, old names occupy the native successor
positions. No term-valued constructor is applied to a raw HF code. -/
theorem internalSetShiftSequent_eigen_name_guards {n a b Γ : V}
    (hn : n ∈ (ω : V))
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (ha : ∀ i ∈ n, IsInternalSetFormula (∅ : V) (1 : V) (a ‘ i))
    (hNames : ∀ i ∈ n, internalSetNeg (internalSetSyntacticSubst (b ‘ i) (a ‘ i)) ∈ Γ) :
    ∀ i ∈ n, internalSetNeg
      (internalSetSyntacticSubst ((internalSetEigenTuple n b) ‘ (succ i)) (a ‘ i)) ∈
        internalSetShiftSequent Γ := by
  intro i hi
  have hOld := internalSetShiftSequent_name_guards hb ha hNames i hi
  simpa only [internalSetEigenTuple_succ hn hb hi,internalSetFreeShiftTuple_value hb hi] using hOld

end LO.FirstOrder.SetTheory
