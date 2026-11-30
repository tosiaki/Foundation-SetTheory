module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedPrefixSubstitution
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedFormulaInstantiation
public import Foundation.FirstOrder.SetTheory.BoundedSetOperations

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private noncomputable def pair_test (X n z x y : V) : V :=
  internalSetBoundedInstantiateFormula X n
    (boundedKPairGraph (#0 : Semiterm ℒₛₑₜ Empty 3) #1 #2) ![z,x,y]

private theorem pair_test_bounded {X n z x y : V}
    (hz : IsInternalSetTerm X n z) (hx : IsInternalSetTerm X n x)
    (hy : IsInternalSetTerm X n y) :
    IsInternalBoundedFormula X n (pair_test X n z x y) :=
  internalSetBoundedInstantiateFormula_bounded (boundedKPairGraph_membershipBounded _ _ _) hz.1
    (Fin.cases hz (Fin.cases hx (Fin.cases hy (fun i ↦ Fin.elim0 i))))

private theorem pair_test_eval {M X n ε v z x y : V}
    (hM : IsTransitive M) (hz : IsInternalSetTerm X n z)
    (hx : IsInternalSetTerm X n x) (hy : IsInternalSetTerm X n y)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (pair_test X n z x y) ↔
      internalSetTermValue ε v z = ⟨internalSetTermValue ε v x,internalSetTermValue ε v y⟩ₖ := by
  rw [pair_test,internalSetEval_boundedInstantiateFormula hM
    (boundedKPairGraph_membershipBounded _ _ _)
    (Fin.cases hz (Fin.cases hx (Fin.cases hy (fun i ↦ Fin.elim0 i)))) hε hv,
    eval_boundedKPairGraph_iff]
  rfl

private def componentSelection : Fin 2 → Fin 4 := ![2,0]

/-- Bounded decomposition of an actual Kuratowski pair. Four witnesses
are chosen inside the supplied input and its members; the fixed bounded
pair test filters every malformed input. The body remains arbitrary native
syntax and receives exactly the two components and the old native tail. -/
theorem exists_internalSetBoundedPairComponents {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 2 n) p) :
    ∃ q, IsInternalBoundedFormula X n q ∧
      ∀ M ε v, IsTransitive M → ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v q ↔ ∃ x ∈ M, ∃ y ∈ M,
          internalSetTermValue ε v t = ⟨x,y⟩ₖ ∧
            InternalSetEval M X ε (internalAssignmentPrefix M n ![x,y] v) p) := by
  have hZ (k : ℕ) (i : Fin k) : IsInternalSetTerm X (internalSetNativeContext k n)
      (internalSetBvar ((i.val : ℕ) : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega ht.1 k,internalSetNativeContext_prefixIndex ht.1 i⟩
  have hz1 : IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
    simpa only [cast_zero_def] using hZ 1 0
  have hz3 : IsInternalSetTerm X (succ (succ (succ n))) (internalSetBvar (0 : V)) := by
    simpa only [cast_zero_def] using hZ 3 0
  have hz4 : IsInternalSetTerm X (internalSetNativeContext 4 n) (internalSetBvar (0 : V)) := by
    simpa only [cast_zero_def] using hZ 4 0
  have hx4 := hZ 4 2
  let g := pair_test X (internalSetNativeContext 4 n)
    (internalSetNativeTermLift 4 t) (internalSetBvar (((2 : Fin 4).val : ℕ) : V)) (internalSetBvar (0 : V))
  have hg : IsInternalBoundedFormula X (internalSetNativeContext 4 n) g :=
    pair_test_bounded (ht.nativeLift 4) hx4 hz4
  let body := internalSetBoundedPrefixSubst X n componentSelection p
  have hBody : IsInternalBoundedFormula X (internalSetNativeContext 4 n) body :=
    internalSetBoundedPrefixSubst_bounded componentSelection ht.1 hp
  have hQ3 := (hg.and hBody).bex hz3
  have hQ2 := hQ3.bex (ht.nativeLift 2)
  have hQ1 := hQ2.bex hz1
  let q := internalSetMembershipBex t
    (internalSetMembershipBex (internalSetBvar (0 : V))
      (internalSetMembershipBex (internalSetNativeTermLift 2 t)
        (internalSetMembershipBex (internalSetBvar (0 : V)) (internalSetAnd g body))))
  refine ⟨q,hQ1.bex ht,?_⟩
  intro M ε v hM hε hv
  have heGraph (u x w y : V) (hu : u ∈ M) (hx : x ∈ M) (hw : w ∈ M) (hy : y ∈ M) :
      InternalSetEval M X ε (internalAssignmentPrefix M n ![y,w,x,u] v) g ↔
        internalSetTermValue ε v t = ⟨x,y⟩ₖ := by
    have hW : ∀ i : Fin 4, (![y,w,x,u] : Fin 4 → V) i ∈ M :=
      Fin.cases hy (Fin.cases hw (Fin.cases hx (Fin.cases hu (fun i ↦ Fin.elim0 i))))
    dsimp only [g]
    rw [pair_test_eval hM (ht.nativeLift 4) hx4 hz4 hε (internalAssignmentPrefix_valid hv hW),
      internalSetTermValue_nativeLift ht hv hW,internalSetTermValue_bvar,
      internalAssignmentPrefix_value hv hW (2 : Fin 4)]
    have hZero := internalAssignmentPrefix_value hv hW (0 : Fin 4)
    simp only [show (0 : Fin 4).val = 0 from rfl,cast_zero_def,
      Matrix.cons_val_zero] at hZero
    rw [internalSetTermValue_bvar,hZero]
    rfl
  have heBody (u x w y : V) (hu : u ∈ M) (hx : x ∈ M) (hw : w ∈ M) (hy : y ∈ M) :
      InternalSetEval M X ε (internalAssignmentPrefix M n ![y,w,x,u] v) body ↔
        InternalSetEval M X ε (internalAssignmentPrefix M n ![x,y] v) p := by
    have hW : ∀ i : Fin 4, (![y,w,x,u] : Fin 4 → V) i ∈ M :=
      Fin.cases hy (Fin.cases hw (Fin.cases hx (Fin.cases hu (fun i ↦ Fin.elim0 i))))
    have h := internalSetEval_boundedPrefixSubst componentSelection hp.formula hε hv hW
    have he : (fun i : Fin 2 ↦ (![y,w,x,u] : Fin 4 → V) (componentSelection i)) =
        (![x,y] : Fin 2 → V) := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun l ↦ Fin.elim0 l) j) i
    rw [he] at h
    exact h
  have heLift2 (u x : V) (hu : u ∈ M) (hx : x ∈ M) :
      internalSetTermValue ε (assignmentPrepend M (succ n) x (assignmentPrepend M n u v))
        (internalSetNativeTermLift 2 t) = internalSetTermValue ε v t := by
    have h := internalSetTermValue_nativeLift (ε := ε) ht hv
      (Fin.cases hx (Fin.cases hu (fun i ↦ Fin.elim0 i)) : ∀ i : Fin 2, (![x,u] : Fin 2 → V) i ∈ M)
    simpa only [internalAssignmentPrefix,internalSetNativeContext,
      Matrix.cons_val_zero,Matrix.cons_val_succ] using h
  have hExpand : InternalSetEval M X ε v q ↔
      ∃ u ∈ M, u ∈ internalSetTermValue ε v t ∧ ∃ x ∈ M, x ∈ u ∧
        ∃ w ∈ M, w ∈ internalSetTermValue ε v t ∧ ∃ y ∈ M, y ∈ w ∧
          (internalSetTermValue ε v t = ⟨x,y⟩ₖ ∧
            InternalSetEval M X ε (internalAssignmentPrefix M n ![x,y] v) p) := by
    rw [internalSetEval_membershipBex hv ht hQ1.formula]
    apply exists_congr
    intro u
    apply and_congr_right
    intro hu
    apply and_congr_right
    intro _huT
    rw [internalSetEval_membershipBex (hv.prepend hu) hz1 hQ2.formula,
      internalSetTermValue_bvar,assignmentPrepend_zero hv hu]
    apply exists_congr
    intro x
    apply and_congr_right
    intro hx
    apply and_congr_right
    intro _hxu
    rw [internalSetEval_membershipBex ((hv.prepend hu).prepend hx)
      (ht.nativeLift 2) hQ3.formula,heLift2 u x hu hx]
    apply exists_congr
    intro w
    apply and_congr_right
    intro hw
    apply and_congr_right
    intro _hwT
    rw [internalSetEval_membershipBex (((hv.prepend hu).prepend hx).prepend hw)
      hz3 (hg.and hBody).formula,internalSetTermValue_bvar,
      assignmentPrepend_zero ((hv.prepend hu).prepend hx) hw]
    apply exists_congr
    intro y
    apply and_congr_right
    intro hy
    apply and_congr_right
    intro _hyw
    rw [internalSetEval_and ((((hv.prepend hu).prepend hx).prepend hw).prepend hy)
      hg.formula hBody.formula]
    have hg' := heGraph u x w y hu hx hw hy
    have hb' := heBody u x w y hu hx hw hy
    simp only [internalAssignmentPrefix,internalSetNativeContext,
      Matrix.cons_val_zero,Matrix.cons_val_succ] at hg' hb'
    exact and_congr hg' hb'
  rw [hExpand]
  constructor
  · rintro ⟨_u,_hu,_huT,x,hx,_hxu,_w,_hw,_hwT,y,hy,_hyw,hPair,hp⟩
    exact ⟨x,hx,y,hy,hPair,hp⟩
  · rintro ⟨x,hx,y,hy,hPair,hp⟩
    have hMember : doubleton x y ∈ internalSetTermValue ε v t := by
      rw [hPair]
      simp [kpair,← pair_eq_doubleton]
    have hMemberM := hM.transitive _ (ht.value_mem hε hv) _ hMember
    exact ⟨doubleton x y,hMemberM,hMember,x,hx,by simp,
      doubleton x y,hMemberM,hMember,y,hy,by simp,hPair,hp⟩

private def rowSelection : Fin 2 → Fin 3 := ![0,1]

/-- Enumerate actual pair rows of an arbitrary raw relation. Malformed
rows are ignored and the output body has precisely the original native tail. -/
theorem exists_internalSetBoundedPairRows {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 2 n) p) :
    ∃ q, IsInternalBoundedFormula X n q ∧
      ∀ M ε v, IsTransitive M → ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v q ↔ ∃ x ∈ M, ∃ y ∈ M,
          ⟨x,y⟩ₖ ∈ internalSetTermValue ε v t ∧
            InternalSetEval M X ε (internalAssignmentPrefix M n ![x,y] v) p) := by
  have hz : IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
    have h := internalSetNativeContext_prefixIndex ht.1 (0 : Fin 1)
    simpa only [cast_zero_def] using
      (isInternalSetTerm_bvar_iff.mpr ⟨ω_succ_closed ht.1,h⟩ :
        IsInternalSetTerm X (succ n) (internalSetBvar ((0 : ℕ) : V)))
  have hBody := internalSetBoundedPrefixSubst_bounded rowSelection ht.1 hp
  obtain ⟨q,hq,hEval⟩ := exists_internalSetBoundedPairComponents hz hBody
  refine ⟨internalSetMembershipBex t q,hq.bex ht,?_⟩
  intro M ε v hM hε hv
  rw [internalSetEval_membershipBex hv ht hq.formula]
  have heBody (r x y : V) (hr : r ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
      InternalSetEval M X ε
        (internalAssignmentPrefix M (succ n) ![x,y] (assignmentPrepend M n r v))
        (internalSetBoundedPrefixSubst X n rowSelection p) ↔
      InternalSetEval M X ε (internalAssignmentPrefix M n ![x,y] v) p := by
    have hW : ∀ i : Fin 3, (![x,y,r] : Fin 3 → V) i ∈ M :=
      Fin.cases hx (Fin.cases hy (Fin.cases hr (fun i ↦ Fin.elim0 i)))
    have h := internalSetEval_boundedPrefixSubst rowSelection hp.formula hε hv hW
    have he : (fun i : Fin 2 ↦ (![x,y,r] : Fin 3 → V) (rowSelection i)) =
        (![x,y] : Fin 2 → V) := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun l ↦ Fin.elim0 l) j) i
    rw [he] at h
    simpa only [internalAssignmentPrefix,internalSetNativeContext,
      Matrix.cons_val_zero,Matrix.cons_val_succ] using h
  constructor
  · rintro ⟨r,hr,hrt,hqr⟩
    obtain ⟨x,hx,y,hy,hPair,hp'⟩ := (hEval M ε _ hM hε (hv.prepend hr)).mp hqr
    rw [internalSetTermValue_bvar,assignmentPrepend_zero hv hr] at hPair
    exact ⟨x,hx,y,hy,hPair ▸ hrt,(heBody r x y hr hx hy).mp hp'⟩
  · rintro ⟨x,hx,y,hy,hxy,hp'⟩
    have hr := hM.transitive _ (ht.value_mem hε hv) _ hxy
    refine ⟨⟨x,y⟩ₖ,hr,hxy,(hEval M ε _ hM hε (hv.prepend hr)).mpr ?_⟩
    refine ⟨x,hx,y,hy,?_,(heBody ⟨x,y⟩ₖ x y hr hx hy).mpr hp'⟩
    rw [internalSetTermValue_bvar,assignmentPrepend_zero hv hr]

end LO.FirstOrder.SetTheory
