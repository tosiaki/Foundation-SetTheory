module

public import Foundation.FirstOrder.SetTheory.InternalGodelPairCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedFormulaInstantiation
public import Foundation.FirstOrder.SetTheory.BoundedPairEnumeration

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem product_pair_mem {M x y : V}
    (hC : IsClosedUnderGodelOperations (fun a ↦ a ∈ M)) (hx : x ∈ M) (hy : y ∈ M) :
    (⟨x,y⟩ₖ : V) ∈ M := by
  have h := hC.doubleton (hC.doubleton hx hx) (hC.doubleton hx hy)
  have he : doubleton (doubleton x x) (doubleton x y) = (⟨x,y⟩ₖ : V) := by
    unfold kpair
    rw [pair_eq_doubleton,pair_eq_doubleton]
    rfl
  exact he ▸ h

/-- Product elements are obtained by two bounded enumerations and the
genuine native Kuratowski-pair body transformer. -/
theorem internalGodelProdPresentation :
    InternalSetBoundedOperationPresentation (2 : V)
      (fun w : V ↦ (w ‘ (0 : V)) ×ˢ (w ‘ (1 : V))) := by
  apply InternalSetBoundedOperationPresentation.of_bex
  · intro M w _hM hC hw
    exact hC.prod
      (range_subset_of_mem_function hw _ (value_mem_range hw (by simp : (0 : V) ∈ (2 : V))))
      (range_subset_of_mem_function hw _ (value_mem_range hw (by simp : (1 : V) ∈ (2 : V))))
  · intro X n t p ht hp
    have hn : n ∈ (ω : V) :=
      IsOrdinal.ω.transitive _ hp.formula.context_mem_omega _ (mem_succ_self n)
    have ht0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (2 : V))))
    have ht1 : IsInternalSetTerm X n (t ‘ (1 : V)) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (1 : V) ∈ (2 : V))))
    let T : Fin 2 → V := ![internalSetBvar (1 : V),internalSetBvar (0 : V)]
    have hTT : ∀ i, IsInternalSetTerm X (internalSetNativeContext 2 n) (T i) := by
      intro i
      refine Fin.cases ?_ (Fin.cases ?_ (fun j ↦ Fin.elim0 j)) i
      · exact isInternalSetTerm_bvar_iff.mpr
          ⟨internalSetNativeContext_mem_omega hn 2,internalSetNativeContext_prefixIndex hn (1 : Fin 2)⟩
      · exact isInternalSetTerm_bvar_iff.mpr
          ⟨internalSetNativeContext_mem_omega hn 2,internalSetNativeContext_prefixIndex hn (0 : Fin 2)⟩
    have hT := quoteNativeTuple_mem_function T (fun i ↦ mem_internalSetTerms.mpr (hTT i))
    have hLift := internalSetBoundedBodyLift_bounded hn hp 2
    obtain ⟨q,hq⟩ := internalGodelKPairFunctionCertificate.eliminate hT hLift
    have hInner := hq.1.bex ht1.shift
    refine ⟨internalSetMembershipBex (t ‘ (0 : V))
      (internalSetMembershipBex (internalSetTermShift (t ‘ (1 : V))) q),
      hInner.bex ht0,?_⟩
    intro M ε v hM hC hε hv
    have hPair (x y : V) (hx : x ∈ M) (hy : y ∈ M) :
        InternalSetEval M X ε
          (assignmentPrepend M (succ n) y (assignmentPrepend M n x v)) q ↔
        InternalSetEval M X ε (assignmentPrepend M n (⟨x,y⟩ₖ : V) v) p := by
      have hw : ∀ i : Fin 2, (![y,x] : Fin 2 → V) i ∈ M :=
        Fin.cases hy (Fin.cases hx (fun j ↦ Fin.elim0 j))
      have hPref := internalAssignmentPrefix_valid hv hw
      have hE := hq.2 M ε _ hM hC hε hPref
      rw [internalSetSubstitutionValues_quoteNativeTuple T hTT hε hPref] at hE
      have hTerms : (fun i : Fin 2 ↦ internalSetTermValue ε
          (internalAssignmentPrefix M n ![y,x] v) (T i)) = ![x,y] := by
        funext i
        refine Fin.cases ?_ (Fin.cases ?_ (fun j ↦ Fin.elim0 j)) i
        · change internalSetTermValue ε (internalAssignmentPrefix M n ![y,x] v)
            (internalSetBvar (1 : V)) = x
          rw [internalSetTermValue_bvar]
          exact internalAssignmentPrefix_value hv hw (1 : Fin 2)
        · change internalSetTermValue ε (internalAssignmentPrefix M n ![y,x] v)
            (internalSetBvar (0 : V)) = y
          rw [internalSetTermValue_bvar]
          exact internalAssignmentPrefix_value hv hw (0 : Fin 2)
      rw [hTerms] at hE
      have hZero : (quoteNativeTuple ![x,y]) ‘ (0 : V) = x := quoteNativeTuple_value ![x,y] 0
      have hOne : (quoteNativeTuple ![x,y]) ‘ (1 : V) = y := quoteNativeTuple_value ![x,y] 1
      change InternalSetEval M X ε (internalAssignmentPrefix M n ![y,x] v) q ↔
        InternalSetEval M X ε (assignmentPrepend M (internalSetNativeContext 2 n)
          (⟨(quoteNativeTuple ![x,y]) ‘ (0 : V),(quoteNativeTuple ![x,y]) ‘ (1 : V)⟩ₖ : V)
          (internalAssignmentPrefix M n ![y,x] v)) (internalSetBoundedBodyLift 2 X n p) at hE
      rw [hZero,hOne] at hE
      have hB := internalSetEval_boundedBodyLift (k := 2) (w := ![y,x])
        hp.formula hε hv (product_pair_mem hC hx hy) hw
      have hBoth := hE.trans hB
      simpa only [internalAssignmentPrefix,internalSetNativeContext,
        Matrix.cons_val_zero,Matrix.cons_val_succ] using hBoth
    have hExpand : InternalSetEval M X ε v
        (internalSetMembershipBex (t ‘ (0 : V))
          (internalSetMembershipBex (internalSetTermShift (t ‘ (1 : V))) q)) ↔
        ∃ x ∈ M, x ∈ internalSetTermValue ε v (t ‘ (0 : V)) ∧
          ∃ y ∈ M, y ∈ internalSetTermValue ε v (t ‘ (1 : V)) ∧
            InternalSetEval M X ε (assignmentPrepend M n (⟨x,y⟩ₖ : V) v) p := by
      rw [internalSetEval_membershipBex hv ht0 hInner.formula]
      apply exists_congr
      intro x
      apply and_congr_right
      intro hx
      apply and_congr_right
      intro _hxt
      rw [internalSetEval_membershipBex (hv.prepend hx) ht1.shift hq.1.formula,
        internalSetTermValue_shift ht1 hv hx]
      apply exists_congr
      intro y
      apply and_congr_right
      intro hy
      exact and_congr Iff.rfl (hPair x y hx hy)
    rw [hExpand]
    change _ ↔ ∃ a ∈ M, a ∈
      (internalSetSubstitutionValues M ε v t) ‘ (0 : V) ×ˢ
        (internalSetSubstitutionValues M ε v t) ‘ (1 : V) ∧
      InternalSetEval M X ε (assignmentPrepend M n a v) p
    rw [internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (2 : V)),
      internalSetSubstitutionValues_value ht hε hv (by simp : (1 : V) ∈ (2 : V))]
    constructor
    · rintro ⟨x,hx,hxt,y,hy,hyt,hp⟩
      exact ⟨⟨x,y⟩ₖ,product_pair_mem hC hx hy,kpair_mem_iff.mpr ⟨hxt,hyt⟩,hp⟩
    · rintro ⟨a,_ha,ha,hpa⟩
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp ha
      exact ⟨x,hM.transitive _ (ht0.value_mem hε hv) _ hx,hx,
        y,hM.transitive _ (ht1.value_mem hε hv) _ hy,hy,hpa⟩

private def membershipPairFormula : Semisentence ℒₛₑₜ 1 :=
  boundedPairComponents #0 (.rel .mem ![#0,#1])

private theorem membershipPairFormula_bounded : IsMembershipBounded membershipPairFormula :=
  boundedPairComponents_membershipBounded _ (.rel _ _)

private noncomputable def membershipPairTest (X n z : V) : V :=
  internalSetBoundedInstantiateFormula X n membershipPairFormula ![z]

private theorem membershipPairTest_bounded {X n z : V}
    (hz : IsInternalSetTerm X n z) : IsInternalBoundedFormula X n (membershipPairTest X n z) :=
  internalSetBoundedInstantiateFormula_bounded membershipPairFormula_bounded hz.1
    (Fin.cases hz (fun i ↦ Fin.elim0 i))

private theorem membershipPairTest_eval {M X n ε v z : V}
    (hM : IsTransitive M) (hz : IsInternalSetTerm X n z)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (membershipPairTest X n z) ↔
      ∃ a b : V, internalSetTermValue ε v z = ⟨a,b⟩ₖ ∧ a ∈ b := by
  rw [membershipPairTest,internalSetEval_boundedInstantiateFormula hM
    membershipPairFormula_bounded (Fin.cases hz (fun i ↦ Fin.elim0 i)) hε hv,
    membershipPairFormula,eval_boundedPairComponents]
  rfl

/-- Membership-restricted product is product enumeration with a fixed
bounded pair-component test; the arbitrary native body remains unchanged. -/
theorem internalGodelMembershipRestrictionPresentation :
    InternalSetBoundedOperationPresentation (2 : V)
      (fun w : V ↦ membershipRestriction (w ‘ (0 : V)) (w ‘ (1 : V))) := by
  apply InternalSetBoundedOperationPresentation.of_bex
  · intro M w _hM hC hw
    exact hC.membershipRestriction
      (range_subset_of_mem_function hw _ (value_mem_range hw (by simp : (0 : V) ∈ (2 : V))))
      (range_subset_of_mem_function hw _ (value_mem_range hw (by simp : (1 : V) ∈ (2 : V))))
  · intro X n t p ht hp
    have hn : n ∈ (ω : V) :=
      IsOrdinal.ω.transitive _ hp.formula.context_mem_omega _ (mem_succ_self n)
    have hz : IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) :=
      isInternalSetTerm_bvar_iff.mpr ⟨ω_succ_closed hn,
        internalSetNativeContext_prefixIndex hn (0 : Fin 1)⟩
    have hTest := membershipPairTest_bounded hz
    obtain ⟨q,hq,hEval⟩ := internalGodelProdPresentation.bex ht (hTest.and hp)
    refine ⟨q,hq,?_⟩
    intro M ε v hM hC hε hv
    rw [hEval M ε v hM hC hε hv]
    have hBody (a : V) (ha : a ∈ M) :
        InternalSetEval M X ε (assignmentPrepend M n a v)
          (internalSetAnd (membershipPairTest X (succ n) (internalSetBvar (0 : V))) p) ↔
        (∃ x y : V, a = ⟨x,y⟩ₖ ∧ x ∈ y) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p := by
      rw [internalSetEval_and (hv.prepend ha) hTest.formula hp.formula,
        membershipPairTest_eval hM hz hε (hv.prepend ha),
        internalSetTermValue_bvar,assignmentPrepend_zero hv ha]
    constructor
    · rintro ⟨a,ha,hProd,hBoth⟩
      obtain ⟨⟨x,y,rfl,hxy⟩,hpa⟩ := (hBody a ha).mp hBoth
      exact ⟨⟨x,y⟩ₖ,ha,kpair_mem_membershipRestriction_iff.mpr
        ⟨(kpair_mem_iff.mp hProd).1,(kpair_mem_iff.mp hProd).2,hxy⟩,hpa⟩
    · rintro ⟨a,ha,hRestr,hpa⟩
      obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_membershipRestriction_iff.mp hRestr
      exact ⟨⟨x,y⟩ₖ,ha,kpair_mem_iff.mpr ⟨hx,hy⟩,
        (hBody _ ha).mpr ⟨⟨x,y,rfl,hxy⟩,hpa⟩⟩

end LO.FirstOrder.SetTheory
