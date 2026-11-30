module

public import Foundation.FirstOrder.SetTheory.InternalGodelBasicEnumerationTemplates
public import Foundation.FirstOrder.SetTheory.InternalSetBodyInstantiationCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaConstructorsBounded
public import Foundation.FirstOrder.SetTheory.InternalSetGuardedConstructorCertificates
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Literal production certificate for the unchanged doubleton enumerator.
Arguments y,X,n,t,p,C. The two numeral indices, actual raw lookup values,
and two actual body instances are bounded by the common container. -/
def boundedInternalGodelDoubletonEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7
    (membershipBex #8 (membershipBex #9 (membershipBex #10
      (boundedNumeralGraph 0 #5 ⋏
        (boundedNumeralGraph 1 #4 ⋏
          (boundedValueGraph #3 #9 #5 ⋏
            (boundedValueGraph #2 #9 #4 ⋏
              (boundedInternalSetBodyInstantiationWitness.subst ![#1,#7,#8,#3,#10,#11] ⋏
                (boundedInternalSetBodyInstantiationWitness.subst ![#0,#7,#8,#2,#10,#11] ⋏
                  boundedInternalSetOrGraph #6 #1 #0)))))))))))

theorem boundedInternalGodelDoubletonEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelDoubletonEnumerationWitness :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedValueGraph_membershipBounded _ _ _)
          (.and (boundedValueGraph_membershipBounded _ _ _)
            (.and (boundedInternalSetBodyInstantiationWitness_membershipBounded.subst _)
              (.and (boundedInternalSetBodyInstantiationWitness_membershipBounded.subst _)
                (boundedInternalSetOrGraph_membershipBounded _ _ _))))))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

@[simp] theorem eval_boundedInternalGodelDoubletonEnumerationWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalGodelDoubletonEnumerationWitness ↔
      ∃ i0 ∈ e 5, ∃ i1 ∈ e 5, ∃ a0 ∈ e 5, ∃ a1 ∈ e 5, ∃ q0 ∈ e 5, ∃ q1 ∈ e 5,
        i0 = (0 : V) ∧ i1 = (1 : V) ∧ a0 = (e 3) ‘ i0 ∧ a1 = (e 3) ‘ i1 ∧
        (V ⊧/![q0,e 1,e 2,a0,e 4,e 5] boundedInternalSetBodyInstantiationWitness) ∧
        (V ⊧/![q1,e 1,e 2,a1,e 4,e 5] boundedInternalSetBodyInstantiationWitness) ∧
        e 0 = internalSetOr q0 q1 := by
  have h0 (ρ : Fin 12 → V) :
      V ⊧/ρ (boundedInternalSetBodyInstantiationWitness.subst ![#1,#7,#8,#3,#10,#11]) ↔
        V ⊧/![ρ 1,ρ 7,ρ 8,ρ 3,ρ 10,ρ 11] boundedInternalSetBodyInstantiationWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#1,#7,#8,#3,#10,#11] i :
        Semiterm ℒₛₑₜ Empty 12).valm V ρ Empty.elim) = ![ρ 1,ρ 7,ρ 8,ρ 3,ρ 10,ρ 11] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have h1 (ρ : Fin 12 → V) :
      V ⊧/ρ (boundedInternalSetBodyInstantiationWitness.subst ![#0,#7,#8,#2,#10,#11]) ↔
        V ⊧/![ρ 0,ρ 7,ρ 8,ρ 2,ρ 10,ρ 11] boundedInternalSetBodyInstantiationWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#0,#7,#8,#2,#10,#11] i :
        Semiterm ℒₛₑₜ Empty 12).valm V ρ Empty.elim) = ![ρ 0,ρ 7,ρ 8,ρ 2,ρ 10,ρ 11] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp [-Defined.eval_iff,boundedInternalGodelDoubletonEnumerationWitness,
    eval_boundedNumeralGraph_iff,eval_boundedValueGraph_iff,
    eval_boundedInternalSetOrGraph_iff,h0,h1,
    -eval_boundedInternalSetBodyInstantiationWitness_iff]

/-- Arbitrary enlargement of the common outer container preserves the
literal constructor and both old body-instantiation certificates. -/
theorem boundedInternalGodelDoubletonEnumerationWitness_mono_support
    {y X n t p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y,X,n,t,p,C] boundedInternalGodelDoubletonEnumerationWitness) :
    V ⊧/![y,X,n,t,p,D] boundedInternalGodelDoubletonEnumerationWitness := by
  obtain ⟨i0,hi0,i1,hi1,a0,ha0,a1,ha1,q0,hq0,q1,hq1,hz,ho,hv0,hv1,h0,h1,hy⟩ :=
    (eval_boundedInternalGodelDoubletonEnumerationWitness_iff _).mp h
  exact (eval_boundedInternalGodelDoubletonEnumerationWitness_iff _).mpr
    ⟨i0,hCD _ hi0,i1,hCD _ hi1,a0,hCD _ ha0,a1,hCD _ ha1,q0,hCD _ hq0,q1,hCD _ hq1,
      hz,ho,hv0,hv1,boundedInternalSetBodyInstantiationWitness_mono_support hCD h0,
      boundedInternalSetBodyInstantiationWitness_mono_support hCD h1,hy⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- Acceptance computes the full actual syntax output, without choosing
a semantically equivalent formula or assuming functionhood of raw t. -/
theorem boundedInternalGodelDoubletonEnumerationWitness_sound
    {y X n t p C : V}
    (h : V ⊧/![y,X,n,t,p,C] boundedInternalGodelDoubletonEnumerationWitness) :
    y = internalGodelDoubletonEnumeration X n t p := by
  obtain ⟨i0,_hi0,i1,_hi1,a0,_ha0,a1,_ha1,q0,_hq0,q1,_hq1,
      rfl,rfl,rfl,rfl,h0,h1,hy⟩ :=
    (eval_boundedInternalGodelDoubletonEnumerationWitness_iff _).mp h
  obtain ⟨_hX,_ht0,_hp,hq0⟩ := boundedInternalSetBodyInstantiationWitness_sound h0
  obtain ⟨_hX,_ht1,_hp,hq1⟩ := boundedInternalSetBodyInstantiationWitness_sound h1
  simpa only [internalGodelDoubletonEnumeration,hq0,hq1] using hy

theorem boundedInternalGodelDoubletonEnumerationWitness_output_bounded
    {y X n t p C : V}
    (h : V ⊧/![y,X,n,t,p,C] boundedInternalGodelDoubletonEnumerationWitness)
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) : IsInternalBoundedFormula X n y := by
  rw [boundedInternalGodelDoubletonEnumerationWitness_sound h]
  exact internalGodelDoubletonEnumeration_bounded ht hp

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem doubleton_certificate_map_term {X n t i : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V)) (hi : i ∈ (2 : V)) :
    IsInternalSetTerm X n (t ‘ i) :=
  mem_internalSetTerms.mp (range_subset_of_mem_function ht _ (value_mem_range ht hi))

/-- The actual doubleton syntax is HF for arbitrary native source
formulas, under the whole-name-set premise of body substitution. -/
theorem internalGodelDoubletonEnumeration_mem_cumulativeHierarchy_omega
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalSetFormula X (succ n) p) :
    internalGodelDoubletonEnumeration X n t p ∈ cumulativeHierarchy (ω : V) := by
  exact internalSetOr_mem_cumulativeHierarchy_omega
    (internalSetBoundedInstantiateBody_mem_cumulativeHierarchy_omega hX
      (doubleton_certificate_map_term ht (by simp)) hp)
    (internalSetBoundedInstantiateBody_mem_cumulativeHierarchy_omega hX
      (doubleton_certificate_map_term ht (by simp)) hp)

/-- Actual HF common support for both deterministic body instances.
The source formula may have any native depth; boundedness is not needed.
The whole name set must be HF, as in the unchanged substitution checker. -/
theorem exists_hf_boundedInternalGodelDoubletonEnumerationWitness
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalSetFormula X (succ n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalGodelDoubletonEnumeration X n t p,X,n,t,p,C]
        boundedInternalGodelDoubletonEnumerationWitness := by
  let a0 := t ‘ (0 : V)
  let a1 := t ‘ (1 : V)
  let q0 := internalSetBoundedInstantiateBody X n a0 p
  let q1 := internalSetBoundedInstantiateBody X n a1 p
  have ht0 : IsInternalSetTerm X n a0 := doubleton_certificate_map_term ht (by simp)
  have ht1 : IsInternalSetTerm X n a1 := doubleton_certificate_map_term ht (by simp)
  obtain ⟨W0,hW0,h0⟩ := exists_hf_boundedInternalSetBodyInstantiationWitness hX ht0 hp
  obtain ⟨W1,hW1,h1⟩ := exists_hf_boundedInternalSetBodyInstantiationWitness hX ht1 hp
  have hNames : X ⊆ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx
  have ha0 := ht0.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have ha1 := ht1.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hq0 : q0 ∈ cumulativeHierarchy (ω : V) :=
    internalSetBoundedInstantiateBody_mem_cumulativeHierarchy_omega hX ht0 hp
  have hq1 : q1 ∈ cumulativeHierarchy (ω : V) :=
    internalSetBoundedInstantiateBody_mem_cumulativeHierarchy_omega hX ht1 hp
  let values : Fin 6 → V := ![0,1,a0,a1,q0,q1]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω,
      mem_cumulativeHierarchy_omega_of_mem_omega one_mem_ω,ha0,ha1,hq0,hq1,
      fun i ↦ Fin.elim0 i⟩
  let S := quoteInternalFiniteSet values Finset.univ
  have hS : S ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  let C := (W0 ∪ W1) ∪ S
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hW0 hW1) hS
  have hW0C : W0 ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl hx)))
  have hW1C : W1 ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr hx)))
  have hMem (i : Fin 6) : values i ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  exact ⟨C,hC,(eval_boundedInternalGodelDoubletonEnumerationWitness_iff _).mpr
    ⟨0,hMem 0,1,hMem 1,a0,hMem 2,a1,hMem 3,q0,hMem 4,q1,hMem 5,rfl,rfl,rfl,rfl,
      boundedInternalSetBodyInstantiationWitness_mono_support hW0C h0,
      boundedInternalSetBodyInstantiationWitness_mono_support hW1C h1,rfl⟩⟩

theorem internalGodelDoubletonEnumeration_eq_iff_hf_bounded_certificate
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalSetFormula X (succ n) p) (y : V) :
    y = internalGodelDoubletonEnumeration X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,X,n,t,p,C] boundedInternalGodelDoubletonEnumerationWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalGodelDoubletonEnumerationWitness hX ht hp
  · rintro ⟨C,_hC,h⟩
    exact boundedInternalGodelDoubletonEnumerationWitness_sound h


/-- One literal production certificate covers the actual clipping
templates for intersection and difference. X and n are unused raw
parameters of those native syntax functions, exactly as in their definitions. -/
def boundedInternalGodelSubsetEnumerationWitness (positive : Bool) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8
    (membershipBex #9 (membershipBex #10 (membershipBex #11 (membershipBex #12
      (boundedNumeralGraph 0 #7 ⋏ boundedNumeralGraph 1 #6 ⋏
        boundedValueGraph #5 #11 #7 ⋏ boundedValueGraph #4 #11 #6 ⋏
        boundedInternalSetTermShiftContainerWitness.subst ![#3,#4,#13] ⋏
        boundedTaggedKPairGraph 0 #2 #7 ⋏
        (if positive then boundedInternalSetRelGraph #1 #6 #2 #3
          else boundedInternalSetNRelGraph #1 #6 #2 #3) ⋏
        boundedInternalSetAndGraph #0 #12 #1 ⋏
        boundedInternalSetMembershipBexWitness.subst ![#8,#5,#0,#13]))))))))

theorem boundedInternalGodelSubsetEnumerationWitness_membershipBounded (positive : Bool) :
    IsMembershipBounded (boundedInternalGodelSubsetEnumerationWitness positive) := by
  unfold boundedInternalGodelSubsetEnumerationWitness
  refine .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedValueGraph_membershipBounded _ _ _)
          (.and (boundedValueGraph_membershipBounded _ _ _)
            (.and (boundedInternalSetTermShiftContainerWitness_membershipBounded.subst _)
              (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
                (.and ?_ (.and (boundedInternalSetAndGraph_membershipBounded _ _ _)
                  (boundedInternalSetMembershipBexWitness_membershipBounded.subst _))))))))))))))))
  cases positive
  · exact boundedInternalSetNRelGraph_membershipBounded _ _ _ _
  · exact boundedInternalSetRelGraph_membershipBounded _ _ _ _

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem eval_boundedInternalGodelSubsetEnumerationWitness_iff
    (positive : Bool) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalGodelSubsetEnumerationWitness positive) ↔
      ∃ i0 ∈ e 5, ∃ i1 ∈ e 5, ∃ a0 ∈ e 5, ∃ a1 ∈ e 5,
        ∃ v ∈ e 5, ∃ b ∈ e 5, ∃ a ∈ e 5, ∃ c ∈ e 5,
          i0 = (0 : V) ∧ i1 = (1 : V) ∧ a0 = (e 3) ‘ i0 ∧ a1 = (e 3) ‘ i1 ∧
          (V ⊧/![v,a1,e 5] boundedInternalSetTermShiftContainerWitness) ∧
          b = internalSetBvar i0 ∧
          a = (if positive then internalSetRel i1 b v else internalSetNRel i1 b v) ∧
          c = internalSetAnd (e 4) a ∧
          (V ⊧/![e 0,a0,c,e 5] boundedInternalSetMembershipBexWitness) := by
  have hShift (ρ : Fin 14 → V) :
      V ⊧/ρ (boundedInternalSetTermShiftContainerWitness.subst ![#3,#4,#13]) ↔
        V ⊧/![ρ 3,ρ 4,ρ 13] boundedInternalSetTermShiftContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#3,#4,#13] i : Semiterm ℒₛₑₜ Empty 14).valm V ρ Empty.elim) =
        ![ρ 3,ρ 4,ρ 13] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  have hBex (ρ : Fin 14 → V) :
      V ⊧/ρ (boundedInternalSetMembershipBexWitness.subst ![#8,#5,#0,#13]) ↔
        V ⊧/![ρ 8,ρ 5,ρ 0,ρ 13] boundedInternalSetMembershipBexWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#8,#5,#0,#13] i : Semiterm ℒₛₑₜ Empty 14).valm V ρ Empty.elim) =
        ![ρ 8,ρ 5,ρ 0,ρ 13] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  cases positive <;> simp [-Defined.eval_iff,boundedInternalGodelSubsetEnumerationWitness,
    eval_boundedNumeralGraph_iff,eval_boundedValueGraph_iff,eval_boundedTaggedKPairGraph_iff,
    eval_boundedInternalSetRelGraph_iff,eval_boundedInternalSetNRelGraph_iff,
    eval_boundedInternalSetAndGraph_iff,internalSetBvar,hShift,hBex]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalGodelSubsetEnumerationWitness_mono_support
    (positive : Bool) {y X n t p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y,X,n,t,p,C] (boundedInternalGodelSubsetEnumerationWitness positive)) :
    V ⊧/![y,X,n,t,p,D] (boundedInternalGodelSubsetEnumerationWitness positive) := by
  obtain ⟨i0,hi0,i1,hi1,a0,ha0,a1,ha1,v,hv,b,hb,a,ha,c,hc,hz,ho,hv0,hv1,hS,hbEq,haEq,hcEq,hB⟩ :=
    (eval_boundedInternalGodelSubsetEnumerationWitness_iff positive _).mp h
  exact (eval_boundedInternalGodelSubsetEnumerationWitness_iff positive _).mpr
    ⟨i0,hCD _ hi0,i1,hCD _ hi1,a0,hCD _ ha0,a1,hCD _ ha1,v,hCD _ hv,b,hCD _ hb,
      a,hCD _ ha,c,hCD _ hc,hz,ho,hv0,hv1,
      boundedInternalSetTermShiftContainerWitness_mono_support hCD hS,hbEq,haEq,hcEq,
      boundedInternalSetMembershipBexWitness_mono_support hCD hB⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalGodelSubsetEnumerationWitness_sound
    (positive : Bool) {y X n t p C : V}
    (h : V ⊧/![y,X,n,t,p,C] (boundedInternalGodelSubsetEnumerationWitness positive)) :
    y = internalGodelSubsetEnumeration positive X n t p := by
  obtain ⟨i0,_hi0,i1,_hi1,a0,_ha0,a1,_ha1,v,_hv,b,_hb,a,_ha,c,_hc,
      rfl,rfl,rfl,rfl,hS,rfl,rfl,rfl,hB⟩ :=
    (eval_boundedInternalGodelSubsetEnumerationWitness_iff positive _).mp h
  have hv := boundedInternalSetTermShiftContainerWitness_sound hS
  have hy := boundedInternalSetMembershipBexWitness_sound hB
  simpa only [internalGodelSubsetEnumeration,hv] using hy

theorem boundedInternalGodelSubsetEnumerationWitness_output_bounded
    (positive : Bool) {y X n t p C : V}
    (h : V ⊧/![y,X,n,t,p,C] (boundedInternalGodelSubsetEnumerationWitness positive))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) : IsInternalBoundedFormula X n y := by
  rw [boundedInternalGodelSubsetEnumerationWitness_sound positive h]
  exact internalGodelSubsetEnumeration_bounded positive ht hp

/-- Clipping is a raw finite syntax constructor. Unlike body
instantiation it needs HF of only the raw term map and body code. -/
theorem internalGodelSubsetEnumeration_mem_cumulativeHierarchy_omega
    (positive : Bool) {X n t p : V} (ht : t ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalGodelSubsetEnumeration positive X n t p ∈ cumulativeHierarchy (ω : V) := by
  apply internalSetMembershipBex_mem_cumulativeHierarchy_omega
    (IsOrdinal.ω.value_mem_cumulativeHierarchy ht (0 : V))
  apply internalSetAnd_mem_cumulativeHierarchy_omega hp
  have h1 : (1 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega one_mem_ω
  have hb : internalSetBvar (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    internalSetBvar_mem_cumulativeHierarchy_omega
      (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
  have hv := internalSetTermShift_mem_cumulativeHierarchy_omega
    (IsOrdinal.ω.value_mem_cumulativeHierarchy ht (1 : V))
  cases positive
  · exact internalSetNRel_mem_cumulativeHierarchy_omega h1 hb hv
  · exact internalSetRel_mem_cumulativeHierarchy_omega h1 hb hv

theorem exists_hf_boundedInternalGodelSubsetEnumerationWitness
    (positive : Bool) {X n t p : V} (ht : t ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalGodelSubsetEnumeration positive X n t p,X,n,t,p,C]
        (boundedInternalGodelSubsetEnumerationWitness positive) := by
  let a0 := t ‘ (0 : V)
  let a1 := t ‘ (1 : V)
  let v := internalSetTermShift a1
  let b := internalSetBvar (0 : V)
  let a := if positive then internalSetRel (1 : V) b v else internalSetNRel (1 : V) b v
  let c := internalSetAnd p a
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have h1 : (1 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega one_mem_ω
  have ha0 : a0 ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.value_mem_cumulativeHierarchy ht _
  have ha1 : a1 ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.value_mem_cumulativeHierarchy ht _
  have hv : v ∈ cumulativeHierarchy (ω : V) := internalSetTermShift_mem_cumulativeHierarchy_omega ha1
  have hb : b ∈ cumulativeHierarchy (ω : V) := internalSetBvar_mem_cumulativeHierarchy_omega h0
  have ha : a ∈ cumulativeHierarchy (ω : V) := by
    cases positive
    · exact internalSetNRel_mem_cumulativeHierarchy_omega h1 hb hv
    · exact internalSetRel_mem_cumulativeHierarchy_omega h1 hb hv
  have hc : c ∈ cumulativeHierarchy (ω : V) := internalSetAnd_mem_cumulativeHierarchy_omega hp ha
  obtain ⟨CS,hCS,hShiftCert⟩ := exists_hf_boundedInternalSetTermShiftContainerWitness ha1
  obtain ⟨CB,hCB,hB⟩ := exists_hf_boundedInternalSetMembershipBexWitness ha0 hc
  let values : Fin 8 → V := ![0,1,a0,a1,v,b,a,c]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨h0,h1,ha0,ha1,hv,hb,ha,hc,fun i ↦ Fin.elim0 i⟩
  let S := quoteInternalFiniteSet values Finset.univ
  have hS : S ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  let C := (CS ∪ CB) ∪ S
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCS hCB) hS
  have hCSC : CS ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl hx)))
  have hCBC : CB ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr hx)))
  have hMem (i : Fin 8) : values i ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  exact ⟨C,hC,(eval_boundedInternalGodelSubsetEnumerationWitness_iff positive _).mpr
    ⟨0,hMem 0,1,hMem 1,a0,hMem 2,a1,hMem 3,v,hMem 4,b,hMem 5,a,hMem 6,c,hMem 7,
      rfl,rfl,rfl,rfl,boundedInternalSetTermShiftContainerWitness_mono_support hCSC hShiftCert,
      rfl,rfl,rfl,boundedInternalSetMembershipBexWitness_mono_support hCBC hB⟩⟩

theorem internalGodelSubsetEnumeration_eq_iff_hf_bounded_certificate
    (positive : Bool) {X n t p : V} (ht : t ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalGodelSubsetEnumeration positive X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,X,n,t,p,C] (boundedInternalGodelSubsetEnumerationWitness positive) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalGodelSubsetEnumerationWitness positive ht hp
  · rintro ⟨C,_hC,h⟩
    exact boundedInternalGodelSubsetEnumerationWitness_sound positive h

end LO.FirstOrder.SetTheory

