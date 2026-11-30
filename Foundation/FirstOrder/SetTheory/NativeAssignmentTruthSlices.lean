module

public import Foundation.FirstOrder.SetTheory.NativeAssignmentTruthLifts
public import Foundation.FirstOrder.SetTheory.NativeFiniteDefinability
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Truth at one native context, represented on actual finite assignment
graphs rather than arity-dependent nested tuple codes. The native formula
and its context need not be externally standard. -/
noncomputable def nativeAssignmentTruthSlice (A n p : V) : V :=
  sep (internalFiniteAssignments A)
    (fun v ↦ domain v = n ∧ InternalSetEval A ∅ ∅ v p) (by
      apply Language.Definable.and
      · definability
      · exact Language.DefinableRel₅.comp (P := InternalSetEval)
          (Language.DefinableFunction.const A)
          (Language.DefinableFunction.const (∅ : V))
          (Language.DefinableFunction.const (∅ : V))
          (Language.DefinableFunction.projection 0)
          (Language.DefinableFunction.const p))

instance nativeAssignmentTruthSlice.definable :
    ℒₛₑₜ-function₃[V] (nativeAssignmentTruthSlice (V := V)) := by
  have hd : ℒₛₑₜ-relation₄[V] (fun S A n p ↦ ∀ v,
      v ∈ S ↔ v ∈ internalFiniteAssignments A ∧
        domain v = n ∧ InternalSetEval A ∅ ∅ v p) := by
    apply Language.Definable.all
    apply Language.Definable.biconditional
    · definability
    · apply Language.Definable.and
      · definability
      · apply Language.Definable.and
        · definability
        · exact Language.DefinableRel₅.comp (P := InternalSetEval)
            (Language.DefinableFunction.projection 2)
            (Language.DefinableFunction.const (∅ : V))
            (Language.DefinableFunction.const (∅ : V))
            (Language.DefinableFunction.projection 0)
            (Language.DefinableFunction.projection 4)
  apply hd.of_iff
  intro e
  change e 0 = nativeAssignmentTruthSlice (e 1) (e 2) (e 3) ↔ _
  rw [mem_ext_iff]
  simp only [nativeAssignmentTruthSlice,mem_sep_iff]

theorem mem_nativeAssignmentTruthSlice {A n p v : V} :
    v ∈ nativeAssignmentTruthSlice A n p ↔
      IsInternalAssignment A n v ∧ InternalSetEval A ∅ ∅ v p := by
  rw [nativeAssignmentTruthSlice,mem_sep_iff]
  constructor
  · rintro ⟨hv,hn,hTruth⟩
    have hAssignment := mem_internalFiniteAssignments_iff.mp hv
    exact ⟨by simpa only [hn] using hAssignment,hTruth⟩
  · rintro ⟨hv,hTruth⟩
    exact ⟨hv.mem_internalFiniteAssignments,hv.domain_eq,hTruth⟩

theorem nativeAssignmentTruthSlice_subset (A n p : V) :
    nativeAssignmentTruthSlice A n p ⊆ internalFiniteAssignments A :=
  fun _ h ↦ (mem_nativeAssignmentTruthSlice.mp h).1.mem_internalFiniteAssignments

private def assignmentAtomSliceMatrix (r : Language.Set.Rel 2) :
    Semisentence ℒₛₑₜ 5 :=
  boundedFunctionGraph #0 #2 #1 ⋏
    membershipBex #1 (membershipBex #2
      (boundedPairMemGraph #2 #5 #1 ⋏
        boundedPairMemGraph #2 #6 #0 ⋏ .rel r ![#1,#0]))

private theorem assignmentAtomSliceMatrix_bounded (r : Language.Set.Rel 2) :
    IsMembershipBounded (assignmentAtomSliceMatrix r) :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.bex #1 (.bex #2
      (.and (boundedPairMemGraph_membershipBounded _ _ _)
        (.and (boundedPairMemGraph_membershipBounded _ _ _) (.rel _ _)))))

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem assignmentAtomSliceMatrix_eval (r : Language.Set.Rel 2)
    {A n i j : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) (hj : j ∈ n) (v : V) :
    V ⊧/![v,A,n,i,j] (assignmentAtomSliceMatrix r) ↔
      IsInternalAssignment A n v ∧
        InternalSetAtomicTruth ∅ v (SetSyntaxQuotation.setRelCode 2 r)
          (internalSetBvar i) (internalSetBvar j) := by
  have hRaw : V ⊧/![v,A,n,i,j] (assignmentAtomSliceMatrix r) ↔
      v ∈ A ^ n ∧ ∃ x ∈ A, ∃ y ∈ A,
        ⟨i,x⟩ₖ ∈ v ∧ ⟨j,y⟩ₖ ∈ v ∧
          V ⊧/![x,y] (Semiformula.rel r ![#0,#1] : Semisentence ℒₛₑₜ 2) := by
    simp only [assignmentAtomSliceMatrix,LogicalConnective.HomClass.map_and,
      LogicalConnective.Prop.and_eq,eval_boundedFunctionGraph_iff,Semiterm.val_bvar,
      eval_membershipBex,eval_boundedPairMemGraph_iff,Semiformula.eval_rel₂]
    rfl
  rw [hRaw]
  have hAtomic (x y : V) :
      V ⊧/![x,y] (Semiformula.rel r ![#0,#1] : Semisentence ℒₛₑₜ 2) ↔
        (SetSyntaxQuotation.setRelCode 2 r = (0 : V) ∧ x = y) ∨
          (SetSyntaxQuotation.setRelCode 2 r = (1 : V) ∧ x ∈ y) := by
    cases r <;> simp [SetSyntaxQuotation.setRelCode,Semiformula.eval_rel₂] <;> rfl
  simp only [InternalSetAtomicTruth,internalSetTermValue_bvar]
  constructor
  · rintro ⟨hv,x,_hx,y,_hy,hix,hjy,hRel⟩
    exact ⟨⟨hn,hv⟩,by
      rw [value_eq_of_kpair_mem hv hix,value_eq_of_kpair_mem hv hjy]
      exact (hAtomic x y).mp hRel⟩
  · rintro ⟨hv,hRel⟩
    obtain ⟨x,hx,hix⟩ := exists_of_mem_function hv.2 i hi
    obtain ⟨y,hy,hjy⟩ := exists_of_mem_function hv.2 j hj
    refine ⟨hv.2,x,hx,y,hy,hix,hjy,(hAtomic x y).mpr ?_⟩
    simpa only [value_eq_of_kpair_mem hv.2 hix,value_eq_of_kpair_mem hv.2 hjy] using hRel

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem exists_assignment_context {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) {A n : V}
    (hn : n ∈ (ω : V)) (hA : U A) (hT : U (internalFiniteAssignments A)) (hN : U n) :
    ∃ Y : V, U Y ∧ ∀ v : V, v ∈ Y ↔ IsInternalAssignment A n v := by
  obtain ⟨Y,hY,hMem⟩ := hU.exists_bounded_separation
    (boundedFunctionGraph #0 #2 #1 : Semisentence ℒₛₑₜ 3)
    (boundedFunctionGraph_membershipBounded _ _ _) hT ![A,n]
    (by intro i; fin_cases i; exact hA; exact hN)
  refine ⟨Y,hY,?_⟩
  intro v
  rw [hMem]
  have hEval : V ⊧/(v :> ![A,n])
      (boundedFunctionGraph #0 #2 #1 : Semisentence ℒₛₑₜ 3) ↔ v ∈ A ^ n := by simp
  rw [hEval]
  exact ⟨fun h ↦ ⟨hn,h.2⟩,fun h ↦ ⟨h.mem_internalFiniteAssignments,h.2⟩⟩

private theorem generated_assignment_atom {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) {A n i j : V}
    (r : Language.Set.Rel 2) (hn : n ∈ (ω : V)) (hi : i ∈ n) (hj : j ∈ n)
    (hA : U A) (hT : U (internalFiniteAssignments A))
    (hN : U n) (hI : U i) (hJ : U j) :
    U (nativeAssignmentTruthSlice A n
      (internalSetRel (SetSyntaxQuotation.setRelCode 2 r)
        (internalSetBvar i) (internalSetBvar j))) := by
  obtain ⟨Y,hY,hMem⟩ := hU.exists_bounded_separation
    (assignmentAtomSliceMatrix r) (assignmentAtomSliceMatrix_bounded r)
    hT ![A,n,i,j] (by intro k; fin_cases k; exact hA; exact hN; exact hI; exact hJ)
  have hr : SetSyntaxQuotation.setRelCode 2 r ∈ (2 : V) := by
    cases r <;> simp [SetSyntaxQuotation.setRelCode]
  have ht : IsInternalSetTerm (∅ : V) n (internalSetBvar i) :=
    isInternalSetTerm_bvar_iff.mpr ⟨hn,hi⟩
  have hu : IsInternalSetTerm (∅ : V) n (internalSetBvar j) :=
    isInternalSetTerm_bvar_iff.mpr ⟨hn,hj⟩
  have hEq : Y = nativeAssignmentTruthSlice A n
      (internalSetRel (SetSyntaxQuotation.setRelCode 2 r)
        (internalSetBvar i) (internalSetBvar j)) := by
    apply mem_ext
    intro v
    rw [hMem,mem_nativeAssignmentTruthSlice]
    have hEval := assignmentAtomSliceMatrix_eval (A := A) r hn hi hj v
    change V ⊧/(v :> ![A,n,i,j]) (assignmentAtomSliceMatrix r) ↔ _ at hEval
    rw [hEval]
    constructor
    · rintro ⟨_hv,hv,hTruth⟩
      exact ⟨hv,(internalSetEval_rel hv hr ht hu).mpr hTruth⟩
    · rintro ⟨hv,hTruth⟩
      exact ⟨hv.mem_internalFiniteAssignments,hv,(internalSetEval_rel hv hr ht hu).mp hTruth⟩
  exact hEq ▸ hY

private theorem generated_native_rel {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U)
    (hNat : ∀ k ∈ (ω : V), U k) {A n r t u : V}
    (hA : U A) (hT : U (internalFiniteAssignments A)) (hn : n ∈ (ω : V))
    (hr : r ∈ (2 : V))
    (ht : IsInternalSetTerm (∅ : V) n t) (hu : IsInternalSetTerm (∅ : V) n u) :
    U (nativeAssignmentTruthSlice A n (internalSetRel r t u)) := by
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨i,hi,_ht⟩
  · rcases hu.2 with ⟨j,hj,rfl⟩ | ⟨j,hj,_hu⟩
    · have hI := hNat i (IsOrdinal.ω.transitive n hn i hi)
      have hJ := hNat j (IsOrdinal.ω.transitive n hn j hj)
      obtain ⟨o,rfl⟩ := (mem_natCast_iff_exists_fin 2 r).mp hr
      fin_cases o
      · simpa only [SetSyntaxQuotation.setRelCode] using
          generated_assignment_atom hU Language.Set.Rel.eq hn hi hj hA hT (hNat n hn) hI hJ
      · simpa only [SetSyntaxQuotation.setRelCode] using
          generated_assignment_atom hU Language.Set.Rel.mem hn hi hj hA hT (hNat n hn) hI hJ
    · exact (not_mem_empty hj).elim
  · exact (not_mem_empty hi).elim

/-- One operation-closed class contains every fixed-context native truth
slice as soon as it contains the value carrier and the common finite
assignment carrier. Child slices are parameters in this generated class;
they are not assumed to be members of the original structure. Definable
native formula induction, rather than external syntax recursion, keeps
the working carrier unchanged through every native binder depth. -/
theorem IsClosedUnderGodelOperations.assignmentTruthSlice {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) (hDef : ℒₛₑₜ-predicate[V] U)
    {A n p : V} (hA : U A) (hT : U (internalFiniteAssignments A))
    (hp : IsInternalSetFormula (∅ : V) n p) :
    U (nativeAssignmentTruthSlice A n p) := by
  letI := hDef
  have hNat : ∀ k ∈ (ω : V), U k :=
    hU.naturals hDef (hU.empty_of_nonempty ⟨A,hA⟩)
  have hP : ℒₛₑₜ-relation[V]
      (fun n p ↦ U (nativeAssignmentTruthSlice A n p)) :=
    Language.DefinablePred.comp
      (Language.DefinableFunction₃.comp (F := nativeAssignmentTruthSlice)
        (Language.DefinableFunction.const A)
        (Language.DefinableFunction.projection 0)
        (Language.DefinableFunction.projection 1))
  refine IsInternalSetFormula.induction
    (fun n p ↦ U (nativeAssignmentTruthSlice A n p)) hP
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u hn hr ht hu
    exact generated_native_rel hU hNat hA hT hn hr ht hu
  · intro n r t u hn hr ht hu
    obtain ⟨Y,hY,hMem⟩ := exists_assignment_context hU hn hA hT (hNat n hn)
    have hRel := generated_native_rel hU hNat hA hT hn hr ht hu
    have hEq : nativeAssignmentTruthSlice A n (internalSetNRel r t u) =
        Y \ nativeAssignmentTruthSlice A n (internalSetRel r t u) := by
      apply mem_ext
      intro v
      rw [mem_nativeAssignmentTruthSlice,mem_sdiff_iff,hMem,mem_nativeAssignmentTruthSlice]
      by_cases hv : IsInternalAssignment A n v
      · simp only [hv,true_and,internalSetEval_nrel hv hr ht hu,
          internalSetEval_rel hv hr ht hu]
      · simp only [hv,false_and]
    rw [hEq]
    exact hU.diff hY hRel
  · intro n hn
    obtain ⟨Y,hY,hMem⟩ := exists_assignment_context hU hn hA hT (hNat n hn)
    have hEq : Y = nativeAssignmentTruthSlice A n internalSetVerum := by
      apply mem_ext
      intro v
      rw [hMem,mem_nativeAssignmentTruthSlice]
      exact ⟨fun hv ↦ ⟨hv,internalSetEval_verum hv⟩,And.left⟩
    exact hEq ▸ hY
  · intro n _hn
    have hEq : nativeAssignmentTruthSlice A n internalSetFalsum = (∅ : V) := by
      apply mem_ext
      intro v
      simp only [mem_nativeAssignmentTruthSlice,internalSetEval_falsum,and_false,not_mem_empty]
    rw [hEq]
    exact hU.empty_of_nonempty ⟨A,hA⟩
  · intro n p q hp hq ihp ihq
    have hEq : nativeAssignmentTruthSlice A n (internalSetAnd p q) =
        nativeAssignmentTruthSlice A n p ∩ nativeAssignmentTruthSlice A n q := by
      apply mem_ext
      intro v
      rw [mem_nativeAssignmentTruthSlice,mem_inter_iff,
        mem_nativeAssignmentTruthSlice,mem_nativeAssignmentTruthSlice]
      constructor
      · rintro ⟨hv,hTruth⟩
        obtain ⟨hLeft,hRight⟩ := (internalSetEval_and hv hp hq).mp hTruth
        exact ⟨⟨hv,hLeft⟩,hv,hRight⟩
      · rintro ⟨⟨hv,hLeft⟩,_hv,hRight⟩
        exact ⟨hv,(internalSetEval_and hv hp hq).mpr ⟨hLeft,hRight⟩⟩
    rw [hEq]
    exact hU.inter ihp ihq
  · intro n p q hp hq ihp ihq
    have hEq : nativeAssignmentTruthSlice A n (internalSetOr p q) =
        nativeAssignmentTruthSlice A n p ∪ nativeAssignmentTruthSlice A n q := by
      apply mem_ext
      intro v
      rw [mem_nativeAssignmentTruthSlice,mem_union_iff,
        mem_nativeAssignmentTruthSlice,mem_nativeAssignmentTruthSlice]
      constructor
      · rintro ⟨hv,hTruth⟩
        rcases (internalSetEval_or hv hp hq).mp hTruth with hLeft | hRight
        · exact Or.inl ⟨hv,hLeft⟩
        · exact Or.inr ⟨hv,hRight⟩
      · rintro (⟨hv,hLeft⟩ | ⟨hv,hRight⟩)
        · exact ⟨hv,(internalSetEval_or hv hp hq).mpr (Or.inl hLeft)⟩
        · exact ⟨hv,(internalSetEval_or hv hp hq).mpr (Or.inr hRight)⟩
    rw [hEq]
    exact hU.binaryUnion ihp ihq
  · intro n p hn hp ih
    obtain ⟨Y,hY,hMem⟩ := hU.exists_assignment_all_lift hn hA hT (hNat n hn) ih
    have hEq : Y = nativeAssignmentTruthSlice A n (internalSetAll p) := by
      apply mem_ext
      intro v
      rw [hMem,mem_nativeAssignmentTruthSlice]
      constructor
      · rintro ⟨hv,hAll⟩
        refine ⟨hv,(internalSetEval_all hv hp).mpr ?_⟩
        intro a ha
        exact (mem_nativeAssignmentTruthSlice.mp (hAll a ha)).2
      · rintro ⟨hv,hTruth⟩
        refine ⟨hv,?_⟩
        intro a ha
        exact mem_nativeAssignmentTruthSlice.mpr
          ⟨hv.prepend ha,(internalSetEval_all hv hp).mp hTruth a ha⟩
    exact hEq ▸ hY
  · intro n p hn hp ih
    obtain ⟨Y,hY,hMem⟩ := hU.exists_assignment_exs_lift hn hA hT (hNat n hn) ih
    have hEq : Y = nativeAssignmentTruthSlice A n (internalSetExs p) := by
      apply mem_ext
      intro v
      rw [hMem,mem_nativeAssignmentTruthSlice]
      constructor
      · rintro ⟨hv,a,ha,hChild⟩
        exact ⟨hv,(internalSetEval_exs hv hp).mpr
          ⟨a,ha,(mem_nativeAssignmentTruthSlice.mp hChild).2⟩⟩
      · rintro ⟨hv,hTruth⟩
        obtain ⟨a,ha,hChild⟩ := (internalSetEval_exs hv hp).mp hTruth
        exact ⟨hv,a,ha,mem_nativeAssignmentTruthSlice.mpr ⟨hv.prepend ha,hChild⟩⟩
    exact hEq ▸ hY

/-- Def admission follows only after the entire graph carrier is an
actual member of the transitive working set. Natural indices themselves
need not be members: they are generated in its ten-operation class. -/
theorem nativeAssignmentTruthSlice_mem_definablePowerSet {M A n p : V}
    (hTrans : IsTransitive M) (hA : A ∈ M) (hT : internalFiniteAssignments A ∈ M)
    (hp : IsInternalSetFormula (∅ : V) n p) :
    nativeAssignmentTruthSlice A n p ∈ definablePowerSet M := by
  have hClosed := internallyGodelGenerated_closed M
  have hDef : ℒₛₑₜ-predicate[V] (IsInternalGodelGenerated M) :=
    Language.DefinableRel.comp (P := IsInternalGodelGenerated)
      (Language.DefinableFunction.const M) (Language.DefinableFunction.projection 0)
  have hGen := hClosed.assignmentTruthSlice hDef
    (internallyGodelGenerated_of_mem hA) (internallyGodelGenerated_of_mem hT) hp
  apply hGen.mem_definablePowerSet hTrans
  intro v hv
  exact hTrans.transitive _ hT v (nativeAssignmentTruthSlice_subset A n p v hv)

/-- All native fixed-context truth slices over L_alpha fit at one
uniform five-successor bound. This is independent of native formula
depth and assignment arity, and uses no nested tuple coding. It does
not claim a whole all-context satisfaction table is in that stage. -/
theorem nativeAssignmentTruthSlice_mem_constructibleHierarchy_advance_five {α n p : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hp : IsInternalSetFormula (∅ : V) n p) :
    nativeAssignmentTruthSlice (constructibleHierarchy α) n p ∈
      constructibleHierarchy (constructibleStageAdvance α 5) := by
  change nativeAssignmentTruthSlice (constructibleHierarchy α) n p ∈
    constructibleHierarchy (succ (constructibleStageAdvance α 4))
  rw [constructibleHierarchy_succ (constructibleStageAdvance_isOrdinal hα 4)]
  exact nativeAssignmentTruthSlice_mem_definablePowerSet
    (constructibleHierarchy_isTransitive (constructibleStageAdvance_isOrdinal hα 4))
    (constructibleHierarchy_advance_mono hα (show 1 ≤ 4 by decide) _
      (constructibleHierarchy_mem_succ hα))
    (internalFiniteAssignments_constructibleHierarchy_mem_advance_four hα hω) hp

end LO.FirstOrder.SetTheory
