module

public import Foundation.FirstOrder.SetTheory.InternalSetClosedBoundRenaming
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionOpening
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionIdentity

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetTermShift_eq_self_of_zero {X t : V}
    (ht : IsInternalSetTerm X (0 : V) t) : internalSetTermShift t = t := by
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨i,_hi,rfl⟩
  · simp only [zero_def,not_mem_empty] at hi
  · exact internalSetTermShift_fvar i

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem empty_term_map (X n : V) :
    (∅ : V) ∈ internalSetTerms X n ^ (∅ : V) :=
  (IsInternalAssignment.empty (internalSetTerms X n)).2

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem term_no_bound {X t : V} (ht : IsInternalSetTerm X (0 : V) t) (b f : V) :
    internalSetTermSubst b f t = internalSetTermSubst ∅ f t := by
  apply internalSetTermSubst_eq_of_agree ht
  · intro i hi
    simp only [zero_def,not_mem_empty] at hi
  · intro x _hx
    rfl

omit [V ⊧ₘ* 𝗭𝗙] in
/-- The unary guard is literally a one-atom conjunction with its
trailing verum; no semantic simplification of the guard is used. -/
theorem internalSetClosedGraphGuard_unary {m : ℕ} (σ : Fin 1 → Fin m) :
    SetSyntaxQuotation.quoteSetSemisentence (V := V) (internalSetClosedGraphGuard σ) =
      internalSetAnd
        (internalSetRel (0 : V) (internalSetBvar (0 : V))
          (internalSetBvar (succ ((σ 0).val : V)))) internalSetVerum := by
  simp only [internalSetClosedGraphGuard,Matrix.conj]
  rfl

/-- Substituting a tuple after a unary closed renaming agrees exactly
with substitution of the selected native term. The body is arbitrary
native closed unary syntax, not an external quotation. -/
theorem internalSetSubst_closedBoundRename_unary {m : ℕ} (σ : Fin 1 → Fin m)
    {p b : V} (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V)) :
    internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedBoundRename σ p) =
      internalSetSyntacticSubst (b ‘ ((σ 0).val : V)) p := by
  have hi : ((σ 0).val : V) ∈ (m : V) :=
    (mem_natCast_iff_exists_fin m _).mpr ⟨σ 0,rfl⟩
  have ht : IsInternalSetTerm (ω : V) (0 : V) (b ‘ ((σ 0).val : V)) :=
    mem_internalSetTerms.mp (range_subset_of_mem_function hb _ (value_mem_range hb hi))
  have hCompose : InternalSetSubstMapsComposeOn
      (∅ : V) (1 : V) ∅ (m : V) (internalSetClosedBoundRenamingMap σ) ∅ ∅
      (ω : V) 0 b internalSetFreeIdentityMap ω
      0 (internalSetBoundSingletonMap (b ‘ ((σ 0).val : V))) internalSetFreeIdentityMap ω := by
    refine ⟨ofNat_mem_ω m,zero_mem_ω,zero_mem_ω,
      internalSetClosedBoundRenamingMap_mem_function σ,empty_term_map _ _,hb,
      internalSetFreeIdentityMap_mem_function,internalSetBoundSingletonMap_mem_function ht,
      internalSetFreeIdentityMap_mem_function,empty_subset _,empty_subset _,empty_subset _,?_,?_⟩
    · intro i hi
      have hiZero : i = (0 : V) := by simpa only [one_def,mem_singleton_iff] using hi
      subst i
      have hMap := internalSetClosedBoundRenamingMap_value (V := V) σ (0 : Fin 1)
      change (internalSetClosedBoundRenamingMap σ) ‘ (0 : V) =
        internalSetBvar ((σ 0).val : V) at hMap
      rw [hMap,internalSetTermSubst_bvar,internalSetBoundSingletonMap_value]
    · intro x hx
      exact (not_mem_empty hx).elim
  exact internalSetSubst_comp hp hCompose

/-- Free shifting after substituting a native zero-context term into a
closed unary body shifts just that term, literally on native syntax. -/
theorem internalSetSyntacticShift_subst_of_closed {p t : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSyntacticShift (internalSetSyntacticSubst t p) =
      internalSetSyntacticSubst (internalSetTermFreeShift t) p := by
  have hCompose : InternalSetSubstMapsComposeOn
      (∅ : V) (1 : V) (ω : V) 0
      (internalSetBoundSingletonMap t) internalSetFreeIdentityMap ω
      (ω : V) 0 ∅ internalSetFreeShiftMap ω
      0 (internalSetBoundSingletonMap (internalSetTermFreeShift t)) internalSetFreeIdentityMap ω := by
    refine ⟨zero_mem_ω,zero_mem_ω,zero_mem_ω,
      internalSetBoundSingletonMap_mem_function ht,internalSetFreeIdentityMap_mem_function,?_,
      internalSetFreeShiftMap_mem_function,internalSetBoundSingletonMap_mem_function ht.termFreeShift,
      internalSetFreeIdentityMap_mem_function,empty_subset _,subset_refl _,empty_subset _,?_,?_⟩
    · simpa only [zero_def] using empty_term_map (ω : V) (0 : V)
    · intro i hi
      have hiZero : i = (0 : V) := by simpa only [one_def,mem_singleton_iff] using hi
      subst i
      rw [internalSetBoundSingletonMap_value,internalSetBoundSingletonMap_value]
      rfl
    · intro x hx
      exact (not_mem_empty hx).elim
  exact internalSetSubst_comp hp hCompose

private theorem subst_closed_bound_front {m : ℕ} {p b : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V)) :
    internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V)
        (internalSetClosedBoundRename (fun i : Fin 1 ↦ i.addCast m) p) = p := by
  have hEmpty : (∅ : V) ∈ internalSetTerms (ω : V) (0 : V) ^ (0 : V) := by
    simpa only [zero_def] using empty_term_map (ω : V) (0 : V)
  have hLift := internalSetBoundLift_mem_function (ofNat_mem_ω m) zero_mem_ω hb
  have hLiftEmpty := internalSetBoundLift_mem_function zero_mem_ω zero_mem_ω hEmpty
  have hShift := internalSetShiftMap_mem_function (internalSetFreeIdentityMap_mem_function (V := V))
  have hCompose : InternalSetSubstMapsComposeOn
      (∅ : V) (1 : V) ∅ ((m + 1 : ℕ) : V)
      (internalSetClosedBoundRenamingMap (fun i : Fin 1 ↦ i.addCast m)) ∅ ∅
      (ω : V) (1 : V) (internalSetBoundLift (ω : V) 0 b)
      (internalSetShiftMap (ω : V) 0 internalSetFreeIdentityMap) ω
      (1 : V) (internalSetBoundLift (ω : V) 0 ∅)
      (internalSetShiftMap (ω : V) 0 internalSetFreeIdentityMap) ω := by
    refine ⟨ofNat_mem_ω (m + 1),ofNat_mem_ω 1,ofNat_mem_ω 1,
      internalSetClosedBoundRenamingMap_mem_function _,empty_term_map _ _,?_,?_,?_,?_,
      empty_subset _,empty_subset _,empty_subset _,?_,?_⟩
    · simpa only [num_succ_def,cast_zero_def] using hLift
    · simpa only [num_succ_def,cast_zero_def] using hShift
    · simpa only [num_succ_def,cast_zero_def] using hLiftEmpty
    · simpa only [num_succ_def,cast_zero_def] using hShift
    · intro i hi
      have hiZero : i = (0 : V) := by simpa only [one_def,mem_singleton_iff] using hi
      subst i
      rw [show (0 : V) = ((0 : Fin 1).val : V) from rfl,
        internalSetClosedBoundRenamingMap_value (fun i : Fin 1 ↦ i.addCast m) 0,
        internalSetTermSubst_bvar]
      exact (internalSetBoundLift_zero (ofNat_mem_ω m) zero_mem_ω hb).trans
        (internalSetBoundLift_zero zero_mem_ω zero_mem_ω hEmpty).symm
    · intro x hx
      exact (not_mem_empty hx).elim
  have hFusion : internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V)
      (internalSetClosedBoundRename (fun i : Fin 1 ↦ i.addCast m) p) =
      internalSetSubstAt (ω : V) 0 ∅ internalSetFreeIdentityMap (1 : V) p := by
    apply internalSetSubstAt_comp (D₁ := (∅ : V)) (D₂ := (ω : V)) (D₃ := (ω : V))
      hp zero_mem_ω (ofNat_mem_ω 1) (ofNat_mem_ω 1)
    simpa only [num_succ_def,cast_zero_def,
      internalSetSubstContextAt_succ _ _ _ _ zero_mem_ω,
      internalSetSubstBoundAt_succ _ _ _ _ zero_mem_ω,
      internalSetSubstFreeAt_succ _ _ _ _ zero_mem_ω,
      internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero]
      using hCompose
  rw [hFusion]
  apply internalSetSubstAt_eq_self hp (ofNat_mem_ω 1)
  have hFix : InternalSetSubstMapsFixOn (∅ : V) (1 : V) (ω : V) (1 : V)
      (internalSetBoundLift (ω : V) 0 ∅)
      (internalSetShiftMap (ω : V) 0 internalSetFreeIdentityMap) ω := by
    refine ⟨ofNat_mem_ω 1,?_,?_,empty_subset _,?_,?_⟩
    · simpa only [num_succ_def,cast_zero_def] using hLiftEmpty
    · simpa only [num_succ_def,cast_zero_def] using hShift
    · intro i hi
      have hiZero : i = (0 : V) := by simpa only [one_def,mem_singleton_iff] using hi
      subst i
      exact internalSetBoundLift_zero zero_mem_ω zero_mem_ω hEmpty
    · intro x hx
      exact (not_mem_empty hx).elim
  simpa only [num_succ_def,cast_zero_def,
    internalSetSubstContextAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstBoundAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstFreeAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero]
    using hFix

/-- Literal normalization of a unary graph call under a valid argument
tuple. Bound lifting leaves the zero-context argument's free names
unchanged; free-name shifting occurs only when the resulting binder is opened. -/
theorem internalSetSubst_closedGraphCall_unary {m : ℕ} (σ : Fin 1 → Fin m)
    {p b : V} (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V)) :
    internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (internalSetClosedGraphCall σ p) =
      internalSetAll (internalSetImp
        (internalSetAnd (internalSetRel (0 : V) (internalSetBvar (0 : V))
          (b ‘ ((σ 0).val : V))) internalSetVerum) p) := by
  have hi : ((σ 0).val : V) ∈ (m : V) :=
    (mem_natCast_iff_exists_fin m _).mpr ⟨σ 0,rfl⟩
  have ht : IsInternalSetTerm (ω : V) (0 : V) (b ‘ ((σ 0).val : V)) :=
    mem_internalSetTerms.mp (range_subset_of_mem_function hb _ (value_mem_range hb hi))
  unfold internalSetClosedGraphCall
  rw [show ((1 : ℕ) : V) = succ 0 from rfl,internalSetAllClosure_succ _ zero_mem_ω,
    internalSetAllClosure_zero,internalSetClosedGraphGuard_unary]
  unfold internalSetSubst internalSetImp
  rw [internalSetSubstAt_all zero_mem_ω,internalSetNeg_and,internalSetNeg_rel,
    internalSetNeg_verum,internalSetSubstAt_or (ω_succ_closed zero_mem_ω),
    internalSetSubstAt_or (ω_succ_closed zero_mem_ω),
    internalSetSubstAt_nrel (ω_succ_closed zero_mem_ω),
    internalSetSubstAt_falsum (ω_succ_closed zero_mem_ω)]
  simp only [internalSetSubstBoundAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstFreeAt_zero,internalSetTermSubst_bvar,
    internalSetBoundLift_zero (ofNat_mem_ω m) zero_mem_ω hb,
    internalSetBoundLift_succ (ofNat_mem_ω m) zero_mem_ω hb hi,
    internalSetTermShift_eq_self_of_zero ht]
  have hFront : internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (succ (0 : V))
      (internalSetClosedBoundRename (fun i : Fin 1 ↦ i.addCast m) p) = p := by
    simpa only [num_succ_def,cast_zero_def] using subst_closed_bound_front hp hb
  rw [hFront,internalSetNeg_and,internalSetNeg_rel,internalSetNeg_verum]

/-- The eigenvariable opening of the normalized graph-call body. The
native body need not be a quotation, or even grammatical for this raw identity. -/
theorem internalSetSyntacticFree_unaryGraphBody {p t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSyntacticFree (internalSetImp
      (internalSetAnd (internalSetRel (0 : V) (internalSetBvar (0 : V)) t) internalSetVerum) p) =
      internalSetImp
        (internalSetAnd (internalSetRel (0 : V) (internalSetFvar (0 : V))
          (internalSetTermFreeShift t)) internalSetVerum) (internalSetSyntacticFree p) := by
  have hTerm := term_no_bound ht
    (internalSetBoundSingletonMap (internalSetFvar (0 : V))) internalSetFreeShiftMap
  unfold internalSetSyntacticFree internalSetSubst internalSetImp
  simp only [internalSetNeg_and,internalSetNeg_rel,internalSetNeg_verum,
    internalSetSubstAt_or zero_mem_ω,internalSetSubstAt_nrel zero_mem_ω,
    internalSetSubstAt_falsum zero_mem_ω,internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero,
    internalSetTermSubst_bvar,internalSetBoundSingletonMap_value,hTerm,internalSetTermFreeShift]

/-- Instantiating the normalized graph-call body substitutes its bound
zero and leaves the old zero-context argument unchanged. -/
theorem internalSetSyntacticSubst_unaryGraphBody (s : V) {p t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSyntacticSubst s (internalSetImp
      (internalSetAnd (internalSetRel (0 : V) (internalSetBvar (0 : V)) t) internalSetVerum) p) =
      internalSetImp (internalSetAnd (internalSetRel (0 : V) s t) internalSetVerum)
        (internalSetSyntacticSubst s p) := by
  have hTerm : internalSetTermSubst (internalSetBoundSingletonMap s) internalSetFreeIdentityMap t = t :=
    internalSetTermSubst_eq_self ht (by intro i hi; simp only [zero_def,not_mem_empty] at hi)
      (fun _ hx ↦ internalSetFreeIdentityMap_value hx)
  unfold internalSetSyntacticSubst internalSetSubst internalSetImp
  simp only [internalSetNeg_and,internalSetNeg_rel,internalSetNeg_verum,
    internalSetSubstAt_or zero_mem_ω,internalSetSubstAt_nrel zero_mem_ω,
    internalSetSubstAt_falsum zero_mem_ω,internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero,
    internalSetTermSubst_bvar,internalSetBoundSingletonMap_value,hTerm]

end LO.FirstOrder.SetTheory
