module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedPairEnumeration
public import Foundation.FirstOrder.SetTheory.InternalSetFixedSyntaxDefinability

/-! Deterministic component-enumeration ingredients for relational Gödel
operations. Bodies are supplied explicitly in component contexts. In
particular these builders do not silently choose or compile the body for
a newly constructed pair or triple permutation output. -/

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def internalSetRelationalPairTest (X n z x y : V) : V :=
  internalSetBoundedInstantiateFormula X n
    (boundedKPairGraph (#0 : Semiterm ℒₛₑₜ Empty 3) #1 #2) ![z,x,y]

instance internalSetRelationalPairTest.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalSetRelationalPairTest : V → V → V → V → V → V) := by
  unfold internalSetRelationalPairTest
  exact internalSetBoundedInstantiateFormula_function_definable _ _ _
    ![(fun w : Fin 5 → V ↦ w 2),(fun w ↦ w 3),(fun w ↦ w 4)]
    (.projection 0) (.projection 1)
    (Fin.cases (.projection 2) (Fin.cases (.projection 3)
      (Fin.cases (.projection 4) (fun i ↦ Fin.elim0 i))))

theorem internalSetRelationalPairTest_bounded {X n z x y : V}
    (hz : IsInternalSetTerm X n z) (hx : IsInternalSetTerm X n x)
    (hy : IsInternalSetTerm X n y) :
    IsInternalBoundedFormula X n (internalSetRelationalPairTest X n z x y) :=
  internalSetBoundedInstantiateFormula_bounded (boundedKPairGraph_membershipBounded _ _ _) hz.1
    (Fin.cases hz (Fin.cases hx (Fin.cases hy (fun i ↦ Fin.elim0 i))))

theorem eval_internalSetRelationalPairTest {M X n ε v z x y : V}
    (hM : IsTransitive M) (hz : IsInternalSetTerm X n z)
    (hx : IsInternalSetTerm X n x) (hy : IsInternalSetTerm X n y)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalSetRelationalPairTest X n z x y) ↔
      internalSetTermValue ε v z = ⟨internalSetTermValue ε v x,internalSetTermValue ε v y⟩ₖ := by
  rw [internalSetRelationalPairTest,internalSetEval_boundedInstantiateFormula hM
    (boundedKPairGraph_membershipBounded _ _ _)
    (Fin.cases hz (Fin.cases hx (Fin.cases hy (fun i ↦ Fin.elim0 i)))) hε hv,
    eval_boundedKPairGraph_iff]
  rfl

/-- Deterministic bounded decomposition of a Kuratowski pair. The supplied
body receives the two actual components [x,y], followed by the untouched
native tail; it is not a body for a newly constructed output value. -/
noncomputable def internalSetPairComponentsEnumeration (X n t p : V) : V :=
  internalSetMembershipBex t
    (internalSetMembershipBex (internalSetBvar (0 : V))
      (internalSetMembershipBex (internalSetNativeTermLift 2 t)
        (internalSetMembershipBex (internalSetBvar (0 : V))
          (internalSetAnd
            (internalSetRelationalPairTest X (internalSetNativeContext 4 n)
              (internalSetNativeTermLift 4 t) (internalSetBvar (2 : V)) (internalSetBvar (0 : V)))
            (internalSetBoundedPrefixSubst X n (![2,0] : Fin 2 → Fin 4) p)))))

instance internalSetPairComponentsEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalSetPairComponentsEnumeration := by
  letI : ℒₛₑₜ-function₁[V] (internalSetNativeTermLift 2) :=
    internalSetNativeTermLift_function_definable 2
  letI : ℒₛₑₜ-function₁[V] (internalSetNativeTermLift 4) :=
    internalSetNativeTermLift_function_definable 4
  letI : ℒₛₑₜ-function₁[V] (internalSetNativeContext 4) :=
    internalSetNativeContext_function_definable 4
  letI : ℒₛₑₜ-function₃[V]
      (fun X n p ↦ internalSetBoundedPrefixSubst X n (![2,0] : Fin 2 → Fin 4) p) :=
    internalSetBoundedPrefixSubst_function_definable (![2,0] : Fin 2 → Fin 4)
  have hPair : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 4 → V ↦
      internalSetRelationalPairTest (w 0) (internalSetNativeContext 4 (w 1))
        (internalSetNativeTermLift 4 (w 2)) (internalSetBvar (2 : V)) (internalSetBvar (0 : V))) :=
    Language.DefinableFunction₅.comp (F := internalSetRelationalPairTest)
      (.projection 0)
      (Language.DefinableFunction₁.comp (F := internalSetNativeContext 4) (.projection 1))
      (Language.DefinableFunction₁.comp (F := internalSetNativeTermLift 4) (.projection 2))
      (.const _) (.const _)
  have hBody : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 4 → V ↦
      internalSetBoundedPrefixSubst (w 0) (w 1) (![2,0] : Fin 2 → Fin 4) (w 3)) :=
    Language.DefinableFunction₃.comp
      (F := fun X n p ↦ internalSetBoundedPrefixSubst X n (![2,0] : Fin 2 → Fin 4) p)
      (.projection 0) (.projection 1) (.projection 3)
  unfold internalSetPairComponentsEnumeration
  exact Language.DefinableFunction₂.comp (F := internalSetMembershipBex) (.projection 2)
    (Language.DefinableFunction₂.comp (F := internalSetMembershipBex) (.const _)
      (Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
        (Language.DefinableFunction₁.comp (F := internalSetNativeTermLift 2) (.projection 2))
        (Language.DefinableFunction₂.comp (F := internalSetMembershipBex) (.const _)
          (Language.DefinableFunction₂.comp (F := internalSetAnd) hPair hBody))))

private theorem pairComponentsEnumeration_spec {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 2 n) p) :
    IsInternalBoundedFormula X n (internalSetPairComponentsEnumeration X n t p) ∧
      ∀ M ε v, IsTransitive M → ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v (internalSetPairComponentsEnumeration X n t p) ↔ ∃ x ∈ M, ∃ y ∈ M,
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
  let g := internalSetRelationalPairTest X (internalSetNativeContext 4 n)
    (internalSetNativeTermLift 4 t) (internalSetBvar (((2 : Fin 4).val : ℕ) : V)) (internalSetBvar (0 : V))
  have hg : IsInternalBoundedFormula X (internalSetNativeContext 4 n) g :=
    internalSetRelationalPairTest_bounded (ht.nativeLift 4) hx4 hz4
  let body := internalSetBoundedPrefixSubst X n (![2,0] : Fin 2 → Fin 4) p
  have hBody : IsInternalBoundedFormula X (internalSetNativeContext 4 n) body :=
    internalSetBoundedPrefixSubst_bounded (![2,0] : Fin 2 → Fin 4) ht.1 hp
  have hQ3 := (hg.and hBody).bex hz3
  have hQ2 := hQ3.bex (ht.nativeLift 2)
  have hQ1 := hQ2.bex hz1
  let q := internalSetMembershipBex t
    (internalSetMembershipBex (internalSetBvar (0 : V))
      (internalSetMembershipBex (internalSetNativeTermLift 2 t)
        (internalSetMembershipBex (internalSetBvar (0 : V)) (internalSetAnd g body))))
  refine ⟨hQ1.bex ht,?_⟩
  intro M ε v hM hε hv
  change InternalSetEval M X ε v q ↔ _
  have heGraph (u x w y : V) (hu : u ∈ M) (hx : x ∈ M) (hw : w ∈ M) (hy : y ∈ M) :
      InternalSetEval M X ε (internalAssignmentPrefix M n ![y,w,x,u] v) g ↔
        internalSetTermValue ε v t = ⟨x,y⟩ₖ := by
    have hW : ∀ i : Fin 4, (![y,w,x,u] : Fin 4 → V) i ∈ M :=
      Fin.cases hy (Fin.cases hw (Fin.cases hx (Fin.cases hu (fun i ↦ Fin.elim0 i))))
    dsimp only [g]
    rw [eval_internalSetRelationalPairTest hM (ht.nativeLift 4) hx4 hz4 hε (internalAssignmentPrefix_valid hv hW),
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
    have h := internalSetEval_boundedPrefixSubst (![2,0] : Fin 2 → Fin 4) hp.formula hε hv hW
    have he : (fun i : Fin 2 ↦ (![y,w,x,u] : Fin 4 → V) ((![2,0] : Fin 2 → Fin 4) i)) =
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

theorem internalSetPairComponentsEnumeration_bounded {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 2 n) p) :
    IsInternalBoundedFormula X n (internalSetPairComponentsEnumeration X n t p) :=
  (pairComponentsEnumeration_spec ht hp).1

theorem eval_internalSetPairComponentsEnumeration {M X n ε v t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 2 n) p)
    (hM : IsTransitive M) (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalSetPairComponentsEnumeration X n t p) ↔
      ∃ x ∈ M, ∃ y ∈ M, internalSetTermValue ε v t = ⟨x,y⟩ₖ ∧
        InternalSetEval M X ε (internalAssignmentPrefix M n ![x,y] v) p :=
  (pairComponentsEnumeration_spec ht hp).2 M ε v hM hε hv

/-- Enumerate genuine pair rows, ignoring malformed rows. The precompiled
body is supplied explicitly and receives exactly [x,y] plus the old tail. -/
noncomputable def internalSetPairRowsEnumeration (X n t p : V) : V :=
  internalSetMembershipBex t
    (internalSetPairComponentsEnumeration X (succ n) (internalSetBvar (0 : V))
      (internalSetBoundedPrefixSubst X n (![0,1] : Fin 2 → Fin 3) p))

instance internalSetPairRowsEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalSetPairRowsEnumeration := by
  letI : ℒₛₑₜ-function₃[V]
      (fun X n p ↦ internalSetBoundedPrefixSubst X n (![0,1] : Fin 2 → Fin 3) p) :=
    internalSetBoundedPrefixSubst_function_definable (![0,1] : Fin 2 → Fin 3)
  unfold internalSetPairRowsEnumeration
  exact Language.DefinableFunction₂.comp (F := internalSetMembershipBex) (.projection 2)
    (Language.DefinableFunction₄.comp (F := internalSetPairComponentsEnumeration)
      (.projection 0) (Language.DefinableFunction₁.comp (F := succ) (.projection 1))
      (.const _)
      (Language.DefinableFunction₃.comp
        (F := fun X n p ↦ internalSetBoundedPrefixSubst X n (![0,1] : Fin 2 → Fin 3) p)
        (.projection 0) (.projection 1) (.projection 3)))

private theorem pairRowsEnumeration_spec {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 2 n) p) :
    IsInternalBoundedFormula X n (internalSetPairRowsEnumeration X n t p) ∧
      ∀ M ε v, IsTransitive M → ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v (internalSetPairRowsEnumeration X n t p) ↔ ∃ x ∈ M, ∃ y ∈ M,
          ⟨x,y⟩ₖ ∈ internalSetTermValue ε v t ∧
            InternalSetEval M X ε (internalAssignmentPrefix M n ![x,y] v) p) := by
  have hz : IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
    have h := internalSetNativeContext_prefixIndex ht.1 (0 : Fin 1)
    simpa only [cast_zero_def] using
      (isInternalSetTerm_bvar_iff.mpr ⟨ω_succ_closed ht.1,h⟩ :
        IsInternalSetTerm X (succ n) (internalSetBvar ((0 : ℕ) : V)))
  have hBody := internalSetBoundedPrefixSubst_bounded (![0,1] : Fin 2 → Fin 3) ht.1 hp
  let q := internalSetPairComponentsEnumeration X (succ n) (internalSetBvar (0 : V))
    (internalSetBoundedPrefixSubst X n (![0,1] : Fin 2 → Fin 3) p)
  obtain ⟨hq,hEval⟩ := pairComponentsEnumeration_spec hz hBody
  refine ⟨hq.bex ht,?_⟩
  intro M ε v hM hε hv
  change InternalSetEval M X ε v (internalSetMembershipBex t q) ↔ _
  rw [internalSetEval_membershipBex hv ht hq.formula]
  have heBody (r x y : V) (hr : r ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
      InternalSetEval M X ε
        (internalAssignmentPrefix M (succ n) ![x,y] (assignmentPrepend M n r v))
        (internalSetBoundedPrefixSubst X n (![0,1] : Fin 2 → Fin 3) p) ↔
      InternalSetEval M X ε (internalAssignmentPrefix M n ![x,y] v) p := by
    have hW : ∀ i : Fin 3, (![x,y,r] : Fin 3 → V) i ∈ M :=
      Fin.cases hx (Fin.cases hy (Fin.cases hr (fun i ↦ Fin.elim0 i)))
    have h := internalSetEval_boundedPrefixSubst (![0,1] : Fin 2 → Fin 3) hp.formula hε hv hW
    have he : (fun i : Fin 2 ↦ (![x,y,r] : Fin 3 → V) ((![0,1] : Fin 2 → Fin 3) i)) =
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
theorem internalSetPairRowsEnumeration_bounded {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 2 n) p) :
    IsInternalBoundedFormula X n (internalSetPairRowsEnumeration X n t p) :=
  (pairRowsEnumeration_spec ht hp).1

theorem eval_internalSetPairRowsEnumeration {M X n ε v t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 2 n) p)
    (hM : IsTransitive M) (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalSetPairRowsEnumeration X n t p) ↔
      ∃ x ∈ M, ∃ y ∈ M, ⟨x,y⟩ₖ ∈ internalSetTermValue ε v t ∧
        InternalSetEval M X ε (internalAssignmentPrefix M n ![x,y] v) p :=
  (pairRowsEnumeration_spec ht hp).2 M ε v hM hε hv



/-- Deterministic decomposition of genuine left-nested triple rows.
The explicitly supplied body receives [x,y,z], not the intermediate pair
and not a constructed permutation output. -/
noncomputable def internalSetTripleRowsEnumeration (X n t p : V) : V :=
  internalSetPairRowsEnumeration X n t
    (internalSetPairComponentsEnumeration X (internalSetNativeContext 2 n)
      (internalSetBvar (0 : V))
      (internalSetBoundedPrefixSubst X n (![0,1,3] : Fin 3 → Fin 4) p))

instance internalSetTripleRowsEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalSetTripleRowsEnumeration := by
  letI : ℒₛₑₜ-function₁[V] (internalSetNativeContext 2) :=
    internalSetNativeContext_function_definable 2
  letI : ℒₛₑₜ-function₃[V]
      (fun X n p ↦ internalSetBoundedPrefixSubst X n (![0,1,3] : Fin 3 → Fin 4) p) :=
    internalSetBoundedPrefixSubst_function_definable (![0,1,3] : Fin 3 → Fin 4)
  unfold internalSetTripleRowsEnumeration
  exact Language.DefinableFunction₄.comp (F := internalSetPairRowsEnumeration)
    (.projection 0) (.projection 1) (.projection 2)
    (Language.DefinableFunction₄.comp (F := internalSetPairComponentsEnumeration)
      (.projection 0)
      (Language.DefinableFunction₁.comp (F := internalSetNativeContext 2) (.projection 1))
      (.const _)
      (Language.DefinableFunction₃.comp
        (F := fun X n p ↦ internalSetBoundedPrefixSubst X n (![0,1,3] : Fin 3 → Fin 4) p)
        (.projection 0) (.projection 1) (.projection 3)))

theorem internalSetTripleRowsEnumeration_bounded {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 3 n) p) :
    IsInternalBoundedFormula X n (internalSetTripleRowsEnumeration X n t p) := by
  have hz : IsInternalSetTerm X (internalSetNativeContext 2 n) (internalSetBvar (0 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega ht.1 2,internalSetNativeContext_prefixIndex ht.1 (0 : Fin 2)⟩
  have hBody := internalSetBoundedPrefixSubst_bounded (![0,1,3] : Fin 3 → Fin 4) ht.1 hp
  exact internalSetPairRowsEnumeration_bounded ht
    (internalSetPairComponentsEnumeration_bounded hz hBody)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem relational_pair_components_mem {M x y : V}
    (hM : IsTransitive M) (hxy : (⟨x,y⟩ₖ : V) ∈ M) : x ∈ M ∧ y ∈ M := by
  have hd : doubleton x y ∈ (⟨x,y⟩ₖ : V) := by simp [kpair,← pair_eq_doubleton]
  have hD := hM.transitive _ hxy _ hd
  exact ⟨hM.transitive _ hD _ (by simp),hM.transitive _ hD _ (by simp)⟩

theorem eval_internalSetTripleRowsEnumeration {M X n ε v t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 3 n) p)
    (hM : IsTransitive M) (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalSetTripleRowsEnumeration X n t p) ↔
      ∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M,
        (⟨⟨x,y⟩ₖ,z⟩ₖ : V) ∈ internalSetTermValue ε v t ∧
          InternalSetEval M X ε (internalAssignmentPrefix M n ![x,y,z] v) p := by
  have hz : IsInternalSetTerm X (internalSetNativeContext 2 n) (internalSetBvar (0 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega ht.1 2,internalSetNativeContext_prefixIndex ht.1 (0 : Fin 2)⟩
  let r := internalSetBoundedPrefixSubst X n (![0,1,3] : Fin 3 → Fin 4) p
  have hr := internalSetBoundedPrefixSubst_bounded (![0,1,3] : Fin 3 → Fin 4) ht.1 hp
  have hs := internalSetPairComponentsEnumeration_bounded hz hr
  have heBody (x y u z : V) (hx : x ∈ M) (hy : y ∈ M) (hu : u ∈ M) (hzM : z ∈ M) :
      InternalSetEval M X ε
        (internalAssignmentPrefix M (internalSetNativeContext 2 n) ![x,y]
          (internalAssignmentPrefix M n ![u,z] v)) r ↔
      InternalSetEval M X ε (internalAssignmentPrefix M n ![x,y,z] v) p := by
    have hW : ∀ i : Fin 4, (![x,y,u,z] : Fin 4 → V) i ∈ M :=
      Fin.cases hx (Fin.cases hy (Fin.cases hu (Fin.cases hzM (fun i ↦ Fin.elim0 i))))
    have h := internalSetEval_boundedPrefixSubst (![0,1,3] : Fin 3 → Fin 4)
      hp.formula hε hv hW
    have he : (fun i : Fin 3 ↦ (![x,y,u,z] : Fin 4 → V) ((![0,1,3] : Fin 3 → Fin 4) i)) =
        (![x,y,z] : Fin 3 → V) := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl
        (fun l ↦ Fin.cases rfl (fun a ↦ Fin.elim0 a) l) j) i
    rw [he] at h
    simpa only [internalAssignmentPrefix,internalSetNativeContext,
      Matrix.cons_val_zero,Matrix.cons_val_succ] using h
  have heComponents (u z : V) (hu : u ∈ M) (hzM : z ∈ M) :
      InternalSetEval M X ε (internalAssignmentPrefix M n ![u,z] v)
        (internalSetPairComponentsEnumeration X (internalSetNativeContext 2 n)
          (internalSetBvar (0 : V)) r) ↔
      ∃ x ∈ M, ∃ y ∈ M, u = ⟨x,y⟩ₖ ∧
        InternalSetEval M X ε (internalAssignmentPrefix M n ![x,y,z] v) p := by
    have hW : ∀ i : Fin 2, (![u,z] : Fin 2 → V) i ∈ M :=
      Fin.cases hu (Fin.cases hzM (fun i ↦ Fin.elim0 i))
    rw [eval_internalSetPairComponentsEnumeration hz hr hM hε
      (internalAssignmentPrefix_valid hv hW),internalSetTermValue_bvar]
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
  unfold internalSetTripleRowsEnumeration
  rw [eval_internalSetPairRowsEnumeration ht hs hM hε hv]
  constructor
  · rintro ⟨u,hu,z,hzM,huz,hBody⟩
    obtain ⟨x,hx,y,hy,hU,hpa⟩ := (heComponents u z hu hzM).mp hBody
    exact ⟨x,hx,y,hy,z,hzM,hU ▸ huz,hpa⟩
  · rintro ⟨x,hx,y,hy,z,hzM,hxyz,hpa⟩
    have hu := (relational_pair_components_mem hM
      (hM.transitive _ (ht.value_mem hε hv) _ hxyz)).1
    exact ⟨⟨x,y⟩ₖ,hu,z,hzM,hxyz,
      (heComponents ⟨x,y⟩ₖ z hu hzM).mpr ⟨x,hx,y,hy,rfl,hpa⟩⟩

/-- Deterministic enumeration of two input coordinates. The binder order
is reindexed so the precompiled body uniformly sees [x,y], like pair rows.
No pair-output body is implicitly compiled or selected. -/
noncomputable def internalGodelProductRowsEnumeration (X n t p : V) : V :=
  internalSetMembershipBex (t ‘ (0 : V))
    (internalSetMembershipBex (internalSetTermShift (t ‘ (1 : V)))
      (internalSetBoundedPrefixSubst X n (![1,0] : Fin 2 → Fin 2) p))

instance internalGodelProductRowsEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalGodelProductRowsEnumeration := by
  letI : ℒₛₑₜ-function₃[V]
      (fun X n p ↦ internalSetBoundedPrefixSubst X n (![1,0] : Fin 2 → Fin 2) p) :=
    internalSetBoundedPrefixSubst_function_definable (![1,0] : Fin 2 → Fin 2)
  unfold internalGodelProductRowsEnumeration
  exact Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
    (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (0 : V)))
    (Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
      (Language.DefinableFunction₁.comp (F := internalSetTermShift)
        (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (1 : V))))
      (Language.DefinableFunction₃.comp
        (F := fun X n p ↦ internalSetBoundedPrefixSubst X n (![1,0] : Fin 2 → Fin 2) p)
        (.projection 0) (.projection 1) (.projection 3)))

theorem internalGodelProductRowsEnumeration_bounded {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 2 n) p) :
    IsInternalBoundedFormula X n (internalGodelProductRowsEnumeration X n t p) := by
  have ht0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
    (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (2 : V))))
  have ht1 : IsInternalSetTerm X n (t ‘ (1 : V)) := mem_internalSetTerms.mp
    (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (1 : V) ∈ (2 : V))))
  have hBody := internalSetBoundedPrefixSubst_bounded (![1,0] : Fin 2 → Fin 2) ht0.1 hp
  exact (hBody.bex ht1.shift).bex ht0

theorem eval_internalGodelProductRowsEnumeration {M X n ε v t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 2 n) p)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalGodelProductRowsEnumeration X n t p) ↔
      ∃ x ∈ M, x ∈ (internalSetSubstitutionValues M ε v t) ‘ (0 : V) ∧
        ∃ y ∈ M, y ∈ (internalSetSubstitutionValues M ε v t) ‘ (1 : V) ∧
          InternalSetEval M X ε (internalAssignmentPrefix M n ![x,y] v) p := by
  have ht0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
    (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (2 : V))))
  have ht1 : IsInternalSetTerm X n (t ‘ (1 : V)) := mem_internalSetTerms.mp
    (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (1 : V) ∈ (2 : V))))
  have hBody := internalSetBoundedPrefixSubst_bounded (![1,0] : Fin 2 → Fin 2) ht0.1 hp
  have hInner := hBody.bex ht1.shift
  unfold internalGodelProductRowsEnumeration
  rw [internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (2 : V)),
    internalSetSubstitutionValues_value ht hε hv (by simp : (1 : V) ∈ (2 : V)),
    internalSetEval_membershipBex hv ht0 hInner.formula]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  apply and_congr_right
  intro _hxt
  rw [internalSetEval_membershipBex (hv.prepend hx) ht1.shift hBody.formula,
    internalSetTermValue_shift ht1 hv hx]
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  apply and_congr_right
  intro _hyt
  have hW : ∀ i : Fin 2, (![y,x] : Fin 2 → V) i ∈ M :=
    Fin.cases hy (Fin.cases hx (fun i ↦ Fin.elim0 i))
  have h := internalSetEval_boundedPrefixSubst (![1,0] : Fin 2 → Fin 2) hp.formula hε hv hW
  have he : (fun i : Fin 2 ↦ (![y,x] : Fin 2 → V) ((![1,0] : Fin 2 → Fin 2) i)) =
      (![x,y] : Fin 2 → V) := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun l ↦ Fin.elim0 l) j) i
  rw [he] at h
  simpa only [internalAssignmentPrefix,internalSetNativeContext,
    Matrix.cons_val_zero,Matrix.cons_val_succ] using h

end LO.FirstOrder.SetTheory
