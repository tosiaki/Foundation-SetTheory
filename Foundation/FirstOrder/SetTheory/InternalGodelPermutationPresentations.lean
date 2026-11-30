module

public import Foundation.FirstOrder.SetTheory.InternalGodelPairCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedPairEnumeration

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Apply a certified finite operation to selected components of a fixed
fresh prefix, then erase that prefix from the old body's environment.
The old native arity and the body are unrestricted native objects. -/
theorem IsInternalSetBoundedFunctionCertificate.eliminate_prefix {k l : ℕ} {F : V → V}
    (C : IsInternalSetBoundedFunctionCertificate (k : V) F)
    (σ : Fin k → Fin l) {X n p : V}
    (hp : IsInternalBoundedFormula X (succ n) p) :
    ∃ q, IsInternalBoundedFormula X (internalSetNativeContext l n) q ∧
      ∀ M ε v, IsTransitive M → IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
        ε ∈ M ^ X → IsInternalAssignment M n v →
        ∀ w : Fin l → V, (∀ i, w i ∈ M) →
          (InternalSetEval M X ε (internalAssignmentPrefix M n w v) q ↔
            InternalSetEval M X ε
              (assignmentPrepend M n (F (quoteNativeTuple (fun i ↦ w (σ i)))) v) p) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive _ hp.formula.context_mem_omega _ (mem_succ_self n)
  let T : Fin k → V := fun i ↦ internalSetBvar (((σ i).val : ℕ) : V)
  have hT : ∀ i, IsInternalSetTerm X (internalSetNativeContext l n) (T i) :=
    fun i ↦ isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn l,internalSetNativeContext_prefixIndex hn (σ i)⟩
  have hMap := quoteNativeTuple_mem_function T (fun i ↦ mem_internalSetTerms.mpr (hT i))
  have hLift := internalSetBoundedBodyLift_bounded hn hp l
  obtain ⟨q,hq⟩ := C.eliminate hMap hLift
  refine ⟨q,hq.1,?_⟩
  intro M ε v hM hC hε hv w hw
  have hPref := internalAssignmentPrefix_valid hv hw
  have hE := hq.2 M ε _ hM hC hε hPref
  rw [internalSetSubstitutionValues_quoteNativeTuple T hT hε hPref] at hE
  have he : (fun i ↦ internalSetTermValue ε (internalAssignmentPrefix M n w v) (T i)) =
      (fun i ↦ w (σ i)) := by
    funext i
    rw [internalSetTermValue_bvar,internalAssignmentPrefix_value hv hw]
  rw [he] at hE
  have hResult := C.value_mem hM hC
    (quoteNativeTuple_mem_function (fun i ↦ w (σ i)) (fun i ↦ hw (σ i)))
  exact hE.trans (internalSetEval_boundedBodyLift hp.formula hε hv hResult hw)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem closed_pair {M x y : V}
    (hC : IsClosedUnderGodelOperations (fun a ↦ a ∈ M)) (hx : x ∈ M) (hy : y ∈ M) :
    (⟨x,y⟩ₖ : V) ∈ M := by
  have h := hC.doubleton (hC.doubleton hx hx) (hC.doubleton hx hy)
  have he : doubleton (doubleton x x) (doubleton x y) = (⟨x,y⟩ₖ : V) := by
    unfold kpair
    rw [pair_eq_doubleton,pair_eq_doubleton]
    rfl
  exact he ▸ h

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem components_mem {M x y : V}
    (hM : IsTransitive M) (hxy : (⟨x,y⟩ₖ : V) ∈ M) : x ∈ M ∧ y ∈ M := by
  have hd : doubleton x y ∈ (⟨x,y⟩ₖ : V) := by simp [kpair,← pair_eq_doubleton]
  have hD := hM.transitive _ hxy _ hd
  exact ⟨hM.transitive _ hD _ (by simp),hM.transitive _ hD _ (by simp)⟩

/-- Converse enumerates only genuine input pairs and substitutes the
reversed pair by the full native pair certificate. -/
theorem internalGodelInversePresentation :
    InternalSetBoundedOperationPresentation (1 : V) (fun w ↦ inverse (w ‘ (0 : V))) := by
  apply InternalSetBoundedOperationPresentation.of_bex
  · intro M w _hM hC hw
    exact hC.inverse (range_subset_of_mem_function hw _ (value_mem_range hw (by simp : (0 : V) ∈ (1 : V))))
  · intro X n t p ht hp
    have ht0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (1 : V))))
    let σ : Fin 2 → Fin 2 := ![1,0]
    obtain ⟨r,hr,hREval⟩ := internalGodelKPairFunctionCertificate.eliminate_prefix σ hp
    obtain ⟨q,hq,hEval⟩ := exists_internalSetBoundedPairRows ht0 hr
    refine ⟨q,hq,?_⟩
    intro M ε v hM hC hε hv
    have heBody (x y : V) (hx : x ∈ M) (hy : y ∈ M) :
        InternalSetEval M X ε (internalAssignmentPrefix M n ![x,y] v) r ↔
          InternalSetEval M X ε (assignmentPrepend M n (⟨y,x⟩ₖ : V) v) p := by
      have hW : ∀ i : Fin 2, (![x,y] : Fin 2 → V) i ∈ M :=
        Fin.cases hx (Fin.cases hy (fun i ↦ Fin.elim0 i))
      have h := hREval M ε v hM hC hε hv ![x,y] hW
      have he : (fun i : Fin 2 ↦ (![x,y] : Fin 2 → V) (σ i)) = ![y,x] := by
        funext i
        exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
      rw [he] at h
      have h0 : (quoteNativeTuple ![y,x]) ‘ (0 : V) = y := quoteNativeTuple_value ![y,x] 0
      have h1 : (quoteNativeTuple ![y,x]) ‘ (1 : V) = x := quoteNativeTuple_value ![y,x] 1
      change _ ↔ InternalSetEval M X ε (assignmentPrepend M n
        (⟨(quoteNativeTuple ![y,x]) ‘ (0 : V),(quoteNativeTuple ![y,x]) ‘ (1 : V)⟩ₖ : V) v) p at h
      rw [h0,h1] at h
      exact h
    rw [hEval M ε v hM hε hv]
    change _ ↔ ∃ a ∈ M, a ∈ inverse ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) ∧ _
    rw [internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (1 : V))]
    constructor
    · rintro ⟨x,hx,y,hy,hxy,hpr⟩
      exact ⟨⟨y,x⟩ₖ,closed_pair hC hy hx,mem_inverse_iff.mpr ⟨x,y,hxy,rfl⟩,
        (heBody x y hx hy).mp hpr⟩
    · rintro ⟨a,_ha,ha,hpa⟩
      obtain ⟨x,y,hxy,rfl⟩ := mem_inverse_iff.mp ha
      obtain ⟨hx,hy⟩ := components_mem hM (hM.transitive _ (ht0.value_mem hε hv) _ hxy)
      exact ⟨x,hx,y,hy,hxy,(heBody x y hx hy).mpr hpa⟩

private noncomputable def tripleOutput (cycle : Bool) (x y z : V) : V :=
  if cycle then ⟨⟨z,x⟩ₖ,y⟩ₖ else ⟨⟨x,z⟩ₖ,y⟩ₖ

/-- The two triple generators share the same bounded decomposition of
a left-nested triple. Only the certified output coordinate selection varies. -/
theorem internalGodelTriplePermutationPresentation (cycle : Bool) :
    InternalSetBoundedOperationPresentation (1 : V)
      (fun w ↦ if cycle then tripleCycle (w ‘ (0 : V)) else tripleSwap (w ‘ (0 : V))) := by
  have h0 : IsInternalSetBoundedFunctionCertificate (4 : V) (fun w : V ↦ w ‘ (0 : V)) :=
    .projection ((SetSyntaxQuotation.natCode_mem_iff 0 4).mpr (by decide))
  have h1 : IsInternalSetBoundedFunctionCertificate (4 : V) (fun w : V ↦ w ‘ (1 : V)) :=
    .projection ((SetSyntaxQuotation.natCode_mem_iff 1 4).mpr (by decide))
  have h3 : IsInternalSetBoundedFunctionCertificate (4 : V) (fun w : V ↦ w ‘ (3 : V)) :=
    .projection ((SetSyntaxQuotation.natCode_mem_iff 3 4).mpr (by decide))
  have D : IsInternalSetBoundedFunctionCertificate (4 : V)
      (fun w ↦ tripleOutput cycle (w ‘ (0 : V)) (w ‘ (1 : V)) (w ‘ (3 : V))) := by
    cases cycle
    · exact (h0.kpair h3).kpair h1
    · exact (h3.kpair h0).kpair h1
  apply InternalSetBoundedOperationPresentation.of_bex
  · intro M w _hM hC hw
    have hw0 := range_subset_of_mem_function hw _ (value_mem_range hw (by simp : (0 : V) ∈ (1 : V)))
    cases cycle
    · exact hC.tripleSwap hw0
    · exact hC.tripleCycle hw0
  · intro X n t p ht hp
    have ht0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (1 : V))))
    have hn := ht0.1
    have hz : IsInternalSetTerm X (internalSetNativeContext 2 n) (internalSetBvar (0 : V)) :=
      isInternalSetTerm_bvar_iff.mpr
        ⟨internalSetNativeContext_mem_omega hn 2,internalSetNativeContext_prefixIndex hn (0 : Fin 2)⟩
    obtain ⟨r,hr,hREval⟩ := D.eliminate_prefix (fun i : Fin 4 ↦ i) hp
    obtain ⟨s,hs,hSEval⟩ := exists_internalSetBoundedPairComponents hz hr
    obtain ⟨q,hq,hEval⟩ := exists_internalSetBoundedPairRows ht0 hs
    refine ⟨q,hq,?_⟩
    intro M ε v hM hC hε hv
    have heBody (x y u z : V) (hx : x ∈ M) (hy : y ∈ M) (hu : u ∈ M) (hzM : z ∈ M) :
        InternalSetEval M X ε
          (internalAssignmentPrefix M (internalSetNativeContext 2 n) ![x,y]
            (internalAssignmentPrefix M n ![u,z] v)) r ↔
          InternalSetEval M X ε (assignmentPrepend M n (tripleOutput cycle x y z) v) p := by
      have hW : ∀ i : Fin 4, (![x,y,u,z] : Fin 4 → V) i ∈ M :=
        Fin.cases hx (Fin.cases hy (Fin.cases hu (Fin.cases hzM (fun i ↦ Fin.elim0 i))))
      have h := hREval M ε v hM hC hε hv ![x,y,u,z] hW
      have h0v : (quoteNativeTuple ![x,y,u,z]) ‘ (0 : V) = x := quoteNativeTuple_value ![x,y,u,z] 0
      have h1v : (quoteNativeTuple ![x,y,u,z]) ‘ (1 : V) = y := quoteNativeTuple_value ![x,y,u,z] 1
      have h3v : (quoteNativeTuple ![x,y,u,z]) ‘ (3 : V) = z := quoteNativeTuple_value ![x,y,u,z] 3
      change _ ↔ InternalSetEval M X ε (assignmentPrepend M n
        (tripleOutput cycle ((quoteNativeTuple ![x,y,u,z]) ‘ (0 : V))
          ((quoteNativeTuple ![x,y,u,z]) ‘ (1 : V)) ((quoteNativeTuple ![x,y,u,z]) ‘ (3 : V))) v) p at h
      rw [h0v,h1v,h3v] at h
      simpa only [internalAssignmentPrefix,internalSetNativeContext,
        Matrix.cons_val_zero,Matrix.cons_val_succ] using h
    have heComponents (u z : V) (hu : u ∈ M) (hzM : z ∈ M) :
        InternalSetEval M X ε (internalAssignmentPrefix M n ![u,z] v) s ↔
          ∃ x ∈ M, ∃ y ∈ M, u = ⟨x,y⟩ₖ ∧
            InternalSetEval M X ε (assignmentPrepend M n (tripleOutput cycle x y z) v) p := by
      have hW : ∀ i : Fin 2, (![u,z] : Fin 2 → V) i ∈ M :=
        Fin.cases hu (Fin.cases hzM (fun i ↦ Fin.elim0 i))
      rw [hSEval M ε _ hM hε (internalAssignmentPrefix_valid hv hW),internalSetTermValue_bvar]
      have hZero := internalAssignmentPrefix_value hv hW (0 : Fin 2)
      change (internalAssignmentPrefix M n ![u,z] v) ‘ (0 : V) = u at hZero
      rw [hZero]
      apply exists_congr
      intro x
      apply and_congr_right
      intro hx
      apply exists_congr
      intro y
      apply and_congr_right
      intro hy
      exact and_congr Iff.rfl (heBody x y u z hx hy hu hzM)
    rw [hEval M ε v hM hε hv]
    change _ ↔ ∃ a ∈ M, a ∈ (if cycle then tripleCycle ((internalSetSubstitutionValues M ε v t) ‘ (0 : V))
      else tripleSwap ((internalSetSubstitutionValues M ε v t) ‘ (0 : V))) ∧ _
    rw [internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (1 : V))]
    constructor
    · rintro ⟨u,hu,z,hzM,huz,hps⟩
      obtain ⟨x,hx,y,hy,hU,hpa⟩ := (heComponents u z hu hzM).mp hps
      have hxyz : ⟨⟨x,y⟩ₖ,z⟩ₖ ∈ internalSetTermValue ε v (t ‘ (0 : V)) := hU ▸ huz
      have hOutM : tripleOutput cycle x y z ∈ M := by
        cases cycle
        · exact closed_pair hC (closed_pair hC hx hzM) hy
        · exact closed_pair hC (closed_pair hC hzM hx) hy
      refine ⟨tripleOutput cycle x y z,hOutM,?_,hpa⟩
      cases cycle
      · exact mem_tripleSwap_iff.mpr ⟨x,y,z,hxyz,rfl⟩
      · exact mem_tripleCycle_iff.mpr ⟨x,y,z,hxyz,rfl⟩
    · rintro ⟨a,_ha,ha,hpa⟩
      have hData : ∃ x y z, ⟨⟨x,y⟩ₖ,z⟩ₖ ∈ internalSetTermValue ε v (t ‘ (0 : V)) ∧
          a = tripleOutput cycle x y z := by
        cases cycle
        · exact mem_tripleSwap_iff.mp ha
        · exact mem_tripleCycle_iff.mp ha
      obtain ⟨x,y,z,hxyz,rfl⟩ := hData
      obtain ⟨hu,hzM⟩ := components_mem hM (hM.transitive _ (ht0.value_mem hε hv) _ hxyz)
      obtain ⟨hx,hy⟩ := components_mem hM hu
      exact ⟨⟨x,y⟩ₖ,hu,z,hzM,hxyz,
        (heComponents ⟨x,y⟩ₖ z hu hzM).mpr ⟨x,hx,y,hy,rfl,hpa⟩⟩

theorem internalGodelTripleCyclePresentation :
    InternalSetBoundedOperationPresentation (1 : V) (fun w ↦ tripleCycle (w ‘ (0 : V))) :=
  internalGodelTriplePermutationPresentation true

theorem internalGodelTripleSwapPresentation :
    InternalSetBoundedOperationPresentation (1 : V) (fun w ↦ tripleSwap (w ‘ (0 : V))) :=
  internalGodelTriplePermutationPresentation false

end LO.FirstOrder.SetTheory
