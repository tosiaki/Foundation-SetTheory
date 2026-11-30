module

public import Foundation.FirstOrder.SetTheory.InternalSetFiniteTermMapCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetFixedSyntaxDefinability
public import Foundation.FirstOrder.SetTheory.InternalSetEnumeratorGraphCertificates
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The unfiltered literal two-entry graph. No term carrier or semantic
choice is involved, even on malformed arguments. -/
noncomputable def internalSetBinaryArgumentMap (u v : V) : V :=
  internalSetFiniteTupleMap ![u,v]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetBinaryArgumentMap_eq_doubleton (u v : V) :
    internalSetBinaryArgumentMap u v = doubleton ⟨(0 : V),u⟩ₖ ⟨(1 : V),v⟩ₖ := by
  apply mem_ext_iff.mpr
  intro z
  simp [internalSetBinaryArgumentMap,mem_internalSetFiniteTupleMap,Fin.exists_fin_succ]

instance internalSetBinaryArgumentMap.definable :
    ℒₛₑₜ-function₂[V] internalSetBinaryArgumentMap := by
  have h : internalSetBinaryArgumentMap (V := V) =
      (fun u v ↦ doubleton ⟨(0 : V),u⟩ₖ ⟨(1 : V),v⟩ₖ) := by
    funext u v
    exact internalSetBinaryArgumentMap_eq_doubleton u v
  rw [h]
  exact Language.DefinableFunction₂.comp (F := doubleton)
    (Language.DefinableFunction₂.comp (F := kpair) (.const (0 : V)) (.projection 0))
    (Language.DefinableFunction₂.comp (F := kpair) (.const (1 : V)) (.projection 1))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetBinaryArgumentMap_mem_function_iff (A u v : V) :
    internalSetBinaryArgumentMap u v ∈ A ^ (2 : V) ↔ u ∈ A ∧ v ∈ A := by
  simpa only [internalSetBinaryArgumentMap,Fin.forall_fin_succ,Matrix.cons_val,
    Fin.forall_fin_zero,and_true] using
    (internalSetFiniteTupleMap_mem_function_iff (k := 2) A ![u,v])

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetBinaryArgumentMap_zero (u v : V) :
    (internalSetBinaryArgumentMap u v) ‘ (0 : V) = u := by
  have hA : ∀ i : Fin 2, (![u,v] i) ∈ doubleton u v := by
    simp only [Fin.forall_fin_succ,Matrix.cons_val]
    simp
  rw [internalSetBinaryArgumentMap,
    internalSetFiniteTupleMap_eq_quoteInternalAssignment (doubleton u v) _ hA]
  exact quoteInternalAssignment_value ![u,v] hA (0 : Fin 2)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetBinaryArgumentMap_one (u v : V) :
    (internalSetBinaryArgumentMap u v) ‘ (1 : V) = v := by
  have hA : ∀ i : Fin 2, (![u,v] i) ∈ doubleton u v := by
    simp only [Fin.forall_fin_succ,Matrix.cons_val]
    simp
  rw [internalSetBinaryArgumentMap,
    internalSetFiniteTupleMap_eq_quoteInternalAssignment (doubleton u v) _ hA]
  exact quoteInternalAssignment_value ![u,v] hA (1 : Fin 2)

theorem internalSetBinaryArgumentMap_mem_cumulativeHierarchy_omega {u v : V}
    (hu : u ∈ cumulativeHierarchy (ω : V)) (hv : v ∈ cumulativeHierarchy (ω : V)) :
    internalSetBinaryArgumentMap u v ∈ cumulativeHierarchy (ω : V) :=
  internalSetFiniteTupleMap_mem_cumulativeHierarchy_omega (by
    simp only [Fin.forall_fin_succ,Matrix.cons_val]
    exact ⟨hu,hv,fun i ↦ Fin.elim0 i⟩)

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Substitution acts entrywise on this exact literal graph. -/
theorem internalSetSubstitutionValues_binaryArgumentMap {M X n ε v u w : V}
    (hu : IsInternalSetTerm X n u) (hw : IsInternalSetTerm X n w)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    internalSetSubstitutionValues M ε v (internalSetBinaryArgumentMap u w) =
      internalSetBinaryArgumentMap (internalSetTermValue ε v u) (internalSetTermValue ε v w) := by
  have ht : internalSetBinaryArgumentMap u w ∈ internalSetTerms X n ^ (2 : V) :=
    (internalSetBinaryArgumentMap_mem_function_iff _ _ _).mpr
      ⟨mem_internalSetTerms.mpr hu,mem_internalSetTerms.mpr hw⟩
  have hOut : internalSetBinaryArgumentMap (internalSetTermValue ε v u)
      (internalSetTermValue ε v w) ∈ M ^ (2 : V) :=
    (internalSetBinaryArgumentMap_mem_function_iff _ _ _).mpr
      ⟨hu.value_mem hε hv,hw.value_mem hε hv⟩
  apply nativeFunction_eq_of_values (internalSetSubstitutionValues_mem_function ht hε hv) hOut
  intro i hi
  obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin 2 i).mp hi
  fin_cases j
  · rw [internalSetSubstitutionValues_value ht hε hv hi]
    change internalSetTermValue ε v ((internalSetBinaryArgumentMap u w) ‘ (0 : V)) = _
    rw [internalSetBinaryArgumentMap_zero]
    exact (internalSetBinaryArgumentMap_zero _ _).symm
  · rw [internalSetSubstitutionValues_value ht hε hv hi]
    change internalSetTermValue ε v ((internalSetBinaryArgumentMap u w) ‘ (1 : V)) = _
    rw [internalSetBinaryArgumentMap_one]
    exact (internalSetBinaryArgumentMap_one _ _).symm

/-- The input order for a body under prefix [b,a] is [a,b]. -/
noncomputable def internalSetBinaryBoundArgumentMap : V :=
  internalSetBinaryArgumentMap (internalSetBvar (1 : V)) (internalSetBvar (0 : V))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetBinaryBoundArgumentMap_mem_function {X n : V} (hn : n ∈ (ω : V)) :
    (internalSetBinaryBoundArgumentMap : V) ∈
      internalSetTerms X (internalSetNativeContext 2 n) ^ (2 : V) := by
  apply (internalSetBinaryArgumentMap_mem_function_iff _ _ _).mpr
  constructor
  · exact mem_internalSetTerms.mpr (isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn 2,internalSetNativeContext_prefixIndex hn (1 : Fin 2)⟩)
  · exact mem_internalSetTerms.mpr (isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn 2,internalSetNativeContext_prefixIndex hn (0 : Fin 2)⟩)

theorem internalSetBinaryBoundArgumentMap_mem_cumulativeHierarchy_omega :
    (internalSetBinaryBoundArgumentMap : V) ∈ cumulativeHierarchy (ω : V) :=
  internalSetBinaryArgumentMap_mem_cumulativeHierarchy_omega
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0))
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 1)))
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0))
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0)))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetSubstitutionValues_binaryBoundArgumentMap {M X n ε v a b : V}
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) (ha : a ∈ M) (hb : b ∈ M) :
    internalSetSubstitutionValues M ε (internalAssignmentPrefix M n ![b,a] v)
      internalSetBinaryBoundArgumentMap = internalSetBinaryArgumentMap a b := by
  have hPrefix : ∀ i : Fin 2, (![b,a] i) ∈ M := by
    simp only [Fin.forall_fin_succ,Matrix.cons_val]
    exact ⟨hb,ha,fun i ↦ Fin.elim0 i⟩
  have h1 : IsInternalSetTerm X (internalSetNativeContext 2 n) (internalSetBvar (1 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hv.1 2,internalSetNativeContext_prefixIndex hv.1 (1 : Fin 2)⟩
  have h0 : IsInternalSetTerm X (internalSetNativeContext 2 n) (internalSetBvar (0 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hv.1 2,internalSetNativeContext_prefixIndex hv.1 (0 : Fin 2)⟩
  rw [internalSetBinaryBoundArgumentMap,
    internalSetSubstitutionValues_binaryArgumentMap h1 h0 hε (internalAssignmentPrefix_valid hv hPrefix),
    internalSetTermValue_bvar,internalSetTermValue_bvar]
  have hVal1 : (internalAssignmentPrefix M n ![b,a] v) ‘ (1 : V) = a :=
    internalAssignmentPrefix_value hv hPrefix (1 : Fin 2)
  have hVal0 : (internalAssignmentPrefix M n ![b,a] v) ‘ (0 : V) = b :=
    internalAssignmentPrefix_value hv hPrefix (0 : Fin 2)
  rw [hVal1,hVal0]

/-- Repeat the raw first argument. Total native lookup is retained on
malformed input maps too. -/
noncomputable def internalSetBinaryRepeatArgumentMap (t : V) : V :=
  internalSetBinaryArgumentMap (t ‘ (0 : V)) (t ‘ (0 : V))

instance internalSetBinaryRepeatArgumentMap.definable :
    ℒₛₑₜ-function₁[V] internalSetBinaryRepeatArgumentMap := by
  unfold internalSetBinaryRepeatArgumentMap
  exact Language.DefinableFunction₂.comp (F := internalSetBinaryArgumentMap)
    (Language.DefinableFunction₂.comp (F := value) (.projection 0) (.const (0 : V)))
    (Language.DefinableFunction₂.comp (F := value) (.projection 0) (.const (0 : V)))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetBinaryRepeatArgumentMap_mem_function {A t : V} (ht : t ∈ A ^ (2 : V)) :
    internalSetBinaryRepeatArgumentMap t ∈ A ^ (2 : V) := by
  have h0 : (0 : V) ∈ (2 : V) := by simp
  have hx := range_subset_of_mem_function ht _ (value_mem_range ht h0)
  exact (internalSetBinaryArgumentMap_mem_function_iff _ _ _).mpr ⟨hx,hx⟩

theorem internalSetBinaryRepeatArgumentMap_mem_cumulativeHierarchy_omega {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetBinaryRepeatArgumentMap t ∈ cumulativeHierarchy (ω : V) :=
  internalSetBinaryArgumentMap_mem_cumulativeHierarchy_omega
    (IsOrdinal.ω.value_mem_cumulativeHierarchy ht _) (IsOrdinal.ω.value_mem_cumulativeHierarchy ht _)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetSubstitutionValues_binaryRepeatArgumentMap {M X n ε v t : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V)) (hε : ε ∈ M ^ X)
    (hv : IsInternalAssignment M n v) :
    internalSetSubstitutionValues M ε v (internalSetBinaryRepeatArgumentMap t) =
      internalSetBinaryRepeatArgumentMap (internalSetSubstitutionValues M ε v t) := by
  have hi : (0 : V) ∈ (2 : V) := by simp
  have h0 : IsInternalSetTerm X n (t ‘ (0 : V)) :=
    mem_internalSetTerms.mp (range_subset_of_mem_function ht _ (value_mem_range ht hi))
  rw [internalSetBinaryRepeatArgumentMap,internalSetSubstitutionValues_binaryArgumentMap h0 h0 hε hv,
    internalSetBinaryRepeatArgumentMap,internalSetSubstitutionValues_value ht hε hv hi]

/-- The existing intrinsic finite-tuple checker, specialized to two entries. -/
def boundedInternalSetBinaryArgumentMapWitness : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetFiniteTermMapWitness 2

theorem boundedInternalSetBinaryArgumentMapWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetBinaryArgumentMapWitness :=
  boundedInternalSetFiniteTermMapWitness_membershipBounded 2

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalSetBinaryArgumentMapWitness_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetBinaryArgumentMapWitness ↔
      e 0 = internalSetBinaryArgumentMap (e 1) (e 2) := by
  have hTuple : (fun i : Fin 2 ↦ e i.castSucc.succ) = ![e 1,e 2] := by
    funext i
    fin_cases i <;> rfl
  simp only [boundedInternalSetBinaryArgumentMapWitness,
    eval_boundedInternalSetFiniteTermMapWitness_iff,hTuple,internalSetBinaryArgumentMap]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalSetBinaryArgumentMapWitness_sound {b u v C : V}
    (h : V ⊧/![b,u,v,C] boundedInternalSetBinaryArgumentMapWitness) :
    b = internalSetBinaryArgumentMap u v :=
  (eval_boundedInternalSetBinaryArgumentMapWitness_iff _).mp h

/-- Literal constant input map for prefix [b,a]. The four auxiliaries
are 0,1,Bvar1,Bvar0; no whole set of terms is named. -/
def boundedInternalSetBinaryBoundArgumentMapWitness : Semisentence ℒₛₑₜ 2 :=
  membershipBex #1 (membershipBex #2 (membershipBex #3 (membershipBex #4
    (boundedNumeralGraph 0 #3 ⋏ boundedNumeralGraph 1 #2 ⋏
      boundedTaggedKPairGraph 0 #1 #2 ⋏ boundedTaggedKPairGraph 0 #0 #3 ⋏
      boundedInternalSetFiniteTermMapGraph #4 ![#1,#0]))))

theorem boundedInternalSetBinaryBoundArgumentMapWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetBinaryBoundArgumentMapWitness :=
  .bex #1 (.bex #2 (.bex #3 (.bex #4
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
          (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
            (boundedInternalSetFiniteTermMapGraph_membershipBounded _ _))))))))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalSetBinaryBoundArgumentMapWitness_iff (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetBinaryBoundArgumentMapWitness ↔
      ∃ i0 ∈ e 1, ∃ i1 ∈ e 1, ∃ u ∈ e 1, ∃ v ∈ e 1,
        i0 = (0 : V) ∧ i1 = (1 : V) ∧
          u = internalSetBvar i1 ∧ v = internalSetBvar i0 ∧
            e 0 = internalSetBinaryArgumentMap u v := by
  have hTuple (ρ : Fin 6 → V) :
      (fun i : Fin 2 ↦ ((![#1,#0] i : Semiterm ℒₛₑₜ Empty 6).valm V ρ Empty.elim)) =
        ![ρ 1,ρ 0] := by
    funext i
    fin_cases i <;> rfl
  simp only [boundedInternalSetBinaryBoundArgumentMapWitness,eval_membershipBex,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    eval_boundedNumeralGraph_iff,eval_boundedTaggedKPairGraph_iff,
    eval_boundedInternalSetFiniteTermMapGraph_iff,hTuple,Semiterm.val_bvar,Matrix.cons_val,
    internalSetBinaryArgumentMap,internalSetBvar]
  rfl

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalSetBinaryBoundArgumentMapWitness_sound {b C : V}
    (h : V ⊧/![b,C] boundedInternalSetBinaryBoundArgumentMapWitness) :
    b = internalSetBinaryBoundArgumentMap := by
  obtain ⟨i0,_,i1,_,u,_,v,_,rfl,rfl,rfl,rfl,h⟩ :=
    (eval_boundedInternalSetBinaryBoundArgumentMapWitness_iff _).mp h
  exact h

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalSetBinaryBoundArgumentMapWitness_mono_support {b C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![b,C] boundedInternalSetBinaryBoundArgumentMapWitness) :
    V ⊧/![b,D] boundedInternalSetBinaryBoundArgumentMapWitness := by
  obtain ⟨i0,hi0,i1,hi1,u,hu,v,hv,hData⟩ :=
    (eval_boundedInternalSetBinaryBoundArgumentMapWitness_iff _).mp h
  exact (eval_boundedInternalSetBinaryBoundArgumentMapWitness_iff _).mpr
    ⟨i0,hCD _ hi0,i1,hCD _ hi1,u,hCD _ hu,v,hCD _ hv,hData⟩

theorem exists_hf_boundedInternalSetBinaryBoundArgumentMapWitness :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetBinaryBoundArgumentMap,C]
        boundedInternalSetBinaryBoundArgumentMapWitness := by
  let entries : Fin 4 → V := ![0,1,internalSetBvar 1,internalSetBvar 0]
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0)
  have h1 : (1 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 1)
  have hEntries : ∀ i, entries i ∈ cumulativeHierarchy (ω : V) := by
    simp only [entries,Fin.forall_fin_succ,Matrix.cons_val]
    exact ⟨h0,h1,isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy h0 h1,
      isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy h0 h0,fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet entries Finset.univ
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite entries Finset.univ).mem_cumulativeHierarchy_omega (by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_quoteInternalFiniteSet.mp hz
      exact hEntries i)
  have hMem (i : Fin 4) : entries i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ⟨C,hC,(eval_boundedInternalSetBinaryBoundArgumentMapWitness_iff _).mpr
    ⟨0,hMem 0,1,hMem 1,internalSetBvar 1,hMem 2,internalSetBvar 0,hMem 3,
      rfl,rfl,rfl,rfl,rfl⟩⟩

/-- Total first lookup followed by the intrinsic repeated-entry graph.
Only the index 0 and its actual lookup result use the outer support. -/
def boundedInternalSetBinaryRepeatArgumentMapWitness : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3
    (boundedNumeralGraph 0 #1 ⋏ boundedValueGraph #0 #3 #1 ⋏
      boundedInternalSetFiniteTermMapGraph #2 ![#0,#0]))

theorem boundedInternalSetBinaryRepeatArgumentMapWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetBinaryRepeatArgumentMapWitness :=
  .bex #2 (.bex #3 (.and (boundedNumeralGraph_membershipBounded _ _)
    (.and (boundedValueGraph_membershipBounded _ _ _)
      (boundedInternalSetFiniteTermMapGraph_membershipBounded _ _))))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalSetBinaryRepeatArgumentMapWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetBinaryRepeatArgumentMapWitness ↔
      ∃ i0 ∈ e 2, ∃ u ∈ e 2,
        i0 = (0 : V) ∧ u = (e 1) ‘ i0 ∧ e 0 = internalSetBinaryArgumentMap u u := by
  have hTuple (ρ : Fin 5 → V) :
      (fun i : Fin 2 ↦ ((![#0,#0] i : Semiterm ℒₛₑₜ Empty 5).valm V ρ Empty.elim)) =
        ![ρ 0,ρ 0] := by
    funext i
    fin_cases i <;> rfl
  simp only [boundedInternalSetBinaryRepeatArgumentMapWitness,eval_membershipBex,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    eval_boundedNumeralGraph_iff,eval_boundedValueGraph_iff,
    eval_boundedInternalSetFiniteTermMapGraph_iff,hTuple,Semiterm.val_bvar,Matrix.cons_val,
    internalSetBinaryArgumentMap]
  rfl

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalSetBinaryRepeatArgumentMapWitness_sound {b t C : V}
    (h : V ⊧/![b,t,C] boundedInternalSetBinaryRepeatArgumentMapWitness) :
    b = internalSetBinaryRepeatArgumentMap t := by
  obtain ⟨i0,_,u,_,rfl,rfl,h⟩ :=
    (eval_boundedInternalSetBinaryRepeatArgumentMapWitness_iff _).mp h
  exact h

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalSetBinaryRepeatArgumentMapWitness_mono_support {b t C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![b,t,C] boundedInternalSetBinaryRepeatArgumentMapWitness) :
    V ⊧/![b,t,D] boundedInternalSetBinaryRepeatArgumentMapWitness := by
  obtain ⟨i0,hi0,u,hu,hData⟩ :=
    (eval_boundedInternalSetBinaryRepeatArgumentMapWitness_iff _).mp h
  exact (eval_boundedInternalSetBinaryRepeatArgumentMapWitness_iff _).mpr
    ⟨i0,hCD _ hi0,u,hCD _ hu,hData⟩

theorem exists_hf_boundedInternalSetBinaryRepeatArgumentMapWitness {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetBinaryRepeatArgumentMap t,t,C]
        boundedInternalSetBinaryRepeatArgumentMapWitness := by
  let u := t ‘ (0 : V)
  let C := doubleton (0 : V) u
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0)
  have hu : u ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.value_mem_cumulativeHierarchy ht _
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy h0 hu
  exact ⟨C,hC,(eval_boundedInternalSetBinaryRepeatArgumentMapWitness_iff _).mpr
    ⟨0,by simp [C],u,by simp [C],rfl,rfl,rfl⟩⟩

end LO.FirstOrder.SetTheory
