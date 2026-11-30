module

public import Foundation.FirstOrder.SetTheory.InternalGodelBasicEnumerationTemplates
public import Foundation.FirstOrder.SetTheory.InternalSetBodyLiftCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetGuardedConstructorCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedTemplateCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetFiniteTermMapCertificates
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Exact production of the existing union enumerator. Arguments are
output, free names, native context, native input map, source body, support.
The support need not be transitive. -/
def boundedInternalGodelSUnionEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7
    (membershipBex #8 (membershipBex #9
      (boundedNumeralGraph 0 #4 ⋏
        boundedValueGraph #3 #8 #4 ⋏
        boundedTaggedKPairGraph 0 #2 #4 ⋏
        (boundedInternalSetBodyLiftWitness 1).subst ![#1,#6,#7,#9,#10] ⋏
        boundedInternalSetMembershipBexWitness.subst ![#0,#2,#1,#10] ⋏
        boundedInternalSetMembershipBexWitness.subst ![#5,#3,#0,#10])))))

theorem boundedInternalGodelSUnionEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelSUnionEnumerationWitness :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedValueGraph_membershipBounded _ _ _)
        (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
          (.and ((boundedInternalSetBodyLiftWitness_membershipBounded 1).subst _)
            (.and (boundedInternalSetMembershipBexWitness_membershipBounded.subst _)
              (boundedInternalSetMembershipBexWitness_membershipBounded.subst _))))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

@[simp] theorem eval_boundedInternalGodelSUnionEnumerationWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalGodelSUnionEnumerationWitness ↔
      ∃ i ∈ e 5, ∃ a ∈ e 5, ∃ z ∈ e 5, ∃ L ∈ e 5, ∃ Q ∈ e 5,
        i = (0 : V) ∧ a = (e 3) ‘ i ∧ z = internalSetBvar i ∧
        (V ⊧/![L,e 1,e 2,e 4,e 5] (boundedInternalSetBodyLiftWitness 1)) ∧
        (V ⊧/![Q,z,L,e 5] boundedInternalSetMembershipBexWitness) ∧
        (V ⊧/![e 0,a,Q,e 5] boundedInternalSetMembershipBexWitness) := by
  have hLift (ρ : Fin 11 → V) :
      V ⊧/ρ ((boundedInternalSetBodyLiftWitness 1).subst ![#1,#6,#7,#9,#10]) ↔
        V ⊧/![ρ 1,ρ 6,ρ 7,ρ 9,ρ 10] (boundedInternalSetBodyLiftWitness 1) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#1,#6,#7,#9,#10] i :
        Semiterm ℒₛₑₜ Empty 11).valm V ρ Empty.elim) = ![ρ 1,ρ 6,ρ 7,ρ 9,ρ 10] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hInner (ρ : Fin 11 → V) :
      V ⊧/ρ (boundedInternalSetMembershipBexWitness.subst ![#0,#2,#1,#10]) ↔
        V ⊧/![ρ 0,ρ 2,ρ 1,ρ 10] boundedInternalSetMembershipBexWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#0,#2,#1,#10] i :
        Semiterm ℒₛₑₜ Empty 11).valm V ρ Empty.elim) = ![ρ 0,ρ 2,ρ 1,ρ 10] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hOuter (ρ : Fin 11 → V) :
      V ⊧/ρ (boundedInternalSetMembershipBexWitness.subst ![#5,#3,#0,#10]) ↔
        V ⊧/![ρ 5,ρ 3,ρ 0,ρ 10] boundedInternalSetMembershipBexWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#5,#3,#0,#10] i :
        Semiterm ℒₛₑₜ Empty 11).valm V ρ Empty.elim) = ![ρ 5,ρ 3,ρ 0,ρ 10] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp [-Defined.eval_iff,boundedInternalGodelSUnionEnumerationWitness,
    eval_boundedNumeralGraph_iff,eval_boundedValueGraph_iff,
    eval_boundedTaggedKPairGraph_iff,internalSetBvar,hLift,hInner,hOuter]

theorem boundedInternalGodelSUnionEnumerationWitness_mono_support
    {y X n t p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y,X,n,t,p,C] boundedInternalGodelSUnionEnumerationWitness) :
    V ⊧/![y,X,n,t,p,D] boundedInternalGodelSUnionEnumerationWitness := by
  obtain ⟨i,hi,a,ha,z,hz,L,hL,Q,hQ,h0,hv,hzEq,hLift,hInner,hOuter⟩ :=
    (eval_boundedInternalGodelSUnionEnumerationWitness_iff _).mp h
  exact (eval_boundedInternalGodelSUnionEnumerationWitness_iff _).mpr
    ⟨i,hCD _ hi,a,hCD _ ha,z,hCD _ hz,L,hCD _ hL,Q,hCD _ hQ,h0,hv,hzEq,
      boundedInternalSetBodyLiftWitness_mono_support 1 hCD hLift,
      boundedInternalSetMembershipBexWitness_mono_support hCD hInner,
      boundedInternalSetMembershipBexWitness_mono_support hCD hOuter⟩

variable [V ⊧ₘ* 𝗭𝗙]

theorem boundedInternalGodelSUnionEnumerationWitness_sound {y X n t p C : V}
    (h : V ⊧/![y,X,n,t,p,C] boundedInternalGodelSUnionEnumerationWitness) :
    y = internalGodelSUnionEnumeration X n t p := by
  obtain ⟨i,_hi,a,_ha,z,_hz,L,_hL,Q,_hQ,rfl,rfl,rfl,hLift,hInner,hOuter⟩ :=
    (eval_boundedInternalGodelSUnionEnumerationWitness_iff _).mp h
  have hL := (boundedInternalSetBodyLiftWitness_sound 1 hLift).2.2.2
  have hI := boundedInternalSetMembershipBexWitness_sound hInner
  have hO := boundedInternalSetMembershipBexWitness_sound hOuter
  simpa only [internalGodelSUnionEnumeration,hL,hI] using hO

theorem boundedInternalGodelSUnionEnumerationWitness_output_bounded {y X n t p C : V}
    (h : V ⊧/![y,X,n,t,p,C] boundedInternalGodelSUnionEnumerationWitness)
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) : IsInternalBoundedFormula X n y := by
  rw [boundedInternalGodelSUnionEnumerationWitness_sound h]
  exact internalGodelSUnionEnumeration_bounded ht hp

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem lifted_unary_term {X n t : V}
    (ht : t ∈ internalSetTerms X n ^ (1 : V)) : IsInternalSetTerm X n (t ‘ (0 : V)) :=
  mem_internalSetTerms.mp
    (range_subset_of_mem_function ht _ (value_mem_range ht (by simp)))

private theorem lifted_names_hf {X : V} (hX : X ∈ cumulativeHierarchy (ω : V)) :
    X ⊆ cumulativeHierarchy (ω : V) :=
  fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx

/-- Full native source grammar suffices; only the exact body lift, not
boundedness of the source body, is needed for the HF output claim. -/
theorem internalGodelSUnionEnumeration_mem_cumulativeHierarchy_omega
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalSetFormula X (succ n) p) :
    internalGodelSUnionEnumeration X n t p ∈ cumulativeHierarchy (ω : V) := by
  have ha := lifted_unary_term ht
  have hz : internalSetBvar (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    internalSetBvar_mem_cumulativeHierarchy_omega
      (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
  exact internalSetMembershipBex_mem_cumulativeHierarchy_omega
    (ha.mem_cumulativeHierarchy_omega_of_free_codes (lifted_names_hf hX))
    (internalSetMembershipBex_mem_cumulativeHierarchy_omega hz
      (internalSetBoundedBodyLift_mem_cumulativeHierarchy_omega 1 hX ha.1 hp))

theorem exists_hf_boundedInternalGodelSUnionEnumerationWitness
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalSetFormula X (succ n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalGodelSUnionEnumeration X n t p,X,n,t,p,C]
        boundedInternalGodelSUnionEnumerationWitness := by
  let a := t ‘ (0 : V)
  let z := internalSetBvar (0 : V)
  let L := internalSetBoundedBodyLift 1 X n p
  let Q := internalSetMembershipBex z L
  have hTerm := lifted_unary_term ht
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have ha : a ∈ cumulativeHierarchy (ω : V) :=
    hTerm.mem_cumulativeHierarchy_omega_of_free_codes (lifted_names_hf hX)
  have hz : z ∈ cumulativeHierarchy (ω : V) :=
    internalSetBvar_mem_cumulativeHierarchy_omega h0
  have hL : L ∈ cumulativeHierarchy (ω : V) :=
    internalSetBoundedBodyLift_mem_cumulativeHierarchy_omega 1 hX hTerm.1 hp
  have hQ : Q ∈ cumulativeHierarchy (ω : V) :=
    internalSetMembershipBex_mem_cumulativeHierarchy_omega hz hL
  obtain ⟨CL,hCL,hLift⟩ := exists_hf_boundedInternalSetBodyLiftWitness 1 hX hTerm.1 hp
  obtain ⟨CI,hCI,hInner⟩ := exists_hf_boundedInternalSetMembershipBexWitness hz hL
  obtain ⟨CO,hCO,hOuter⟩ := exists_hf_boundedInternalSetMembershipBexWitness ha hQ
  let values : Fin 5 → V := ![0,a,z,L,Q]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨h0,ha,hz,hL,hQ,fun i ↦ Fin.elim0 i⟩
  let S := quoteInternalFiniteSet values Finset.univ
  have hS : S ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  let C := ((CL ∪ CI) ∪ CO) ∪ S
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy
        (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCL hCI) hCO) hS
  have hCLC : CL ⊆ C := fun x hx ↦
    mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl hx)))))
  have hCIC : CI ⊆ C := fun x hx ↦
    mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr hx)))))
  have hCOC : CO ⊆ C := fun x hx ↦
    mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr hx)))
  have hMem (i : Fin 5) : values i ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  exact ⟨C,hC,(eval_boundedInternalGodelSUnionEnumerationWitness_iff _).mpr
    ⟨0,hMem 0,a,hMem 1,z,hMem 2,L,hMem 3,Q,hMem 4,rfl,rfl,rfl,
      boundedInternalSetBodyLiftWitness_mono_support 1 hCLC hLift,
      boundedInternalSetMembershipBexWitness_mono_support hCIC hInner,
      boundedInternalSetMembershipBexWitness_mono_support hCOC hOuter⟩⟩

theorem internalGodelSUnionEnumeration_eq_iff_hf_bounded_certificate
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalSetFormula X (succ n) p) (y : V) :
    y = internalGodelSUnionEnumeration X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,X,n,t,p,C] boundedInternalGodelSUnionEnumerationWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalGodelSUnionEnumerationWitness hX ht hp
  · rintro ⟨C,_hC,h⟩
    exact boundedInternalGodelSUnionEnumerationWitness_sound h


/-- Exact production of the unchanged domain enumerator. The thirteen
auxiliaries are zero, the input lookup, bound zero, the lifted context,
three term shifts, the finite tuple map, test, body lift, conjunction,
and two inner quantifiers. Every auxiliary is in the common support. -/
def boundedInternalGodelDomainEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9 (membershipBex #10 (membershipBex #11 (membershipBex #12 (membershipBex #13 (membershipBex #14 (membershipBex #15 (membershipBex #16 (membershipBex #17 (boundedNumeralGraph 0 #12 ⋏
        boundedValueGraph #11 #16 #12 ⋏
        boundedTaggedKPairGraph 0 #10 #12 ⋏
        boundedInternalSetFixedContextGraph 3 #9 #15 ⋏
        boundedInternalSetTermShiftContainerWitness.subst ![#8,#11,#18] ⋏
        boundedInternalSetTermShiftContainerWitness.subst ![#7,#8,#18] ⋏
        boundedInternalSetTermShiftContainerWitness.subst ![#6,#7,#18] ⋏
        (boundedInternalSetFiniteTermMapWitness 2).subst ![#5,#10,#6,#18] ⋏
        (boundedInternalSetTemplateInstantiationWitness
          (boundedDomainMemGraph (#0 : Semiterm ℒₛₑₜ Empty 2) #1)).subst ![#4,#14,#9,#5,#18] ⋏
        (boundedInternalSetBodyLiftWitness 2).subst ![#3,#14,#15,#17,#18] ⋏
        boundedInternalSetAndGraph #2 #4 #3 ⋏
        boundedInternalSetMembershipBexWitness.subst ![#1,#10,#2,#18] ⋏
        boundedInternalSetMembershipBexWitness.subst ![#0,#10,#1,#18] ⋏
        boundedInternalSetMembershipBexWitness.subst ![#13,#11,#0,#18])))))))))))))

theorem boundedInternalGodelDomainEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelDomainEnumerationWitness :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12 (.bex #13 (.bex #14 (.bex #15 (.bex #16 (.bex #17 ((.and (boundedNumeralGraph_membershipBounded _ _) (.and (boundedValueGraph_membershipBounded _ _ _) (.and (boundedTaggedKPairGraph_membershipBounded _ _ _) (.and (boundedInternalSetFixedContextGraph_membershipBounded _ _ _) (.and (boundedInternalSetTermShiftContainerWitness_membershipBounded.subst _) (.and (boundedInternalSetTermShiftContainerWitness_membershipBounded.subst _) (.and (boundedInternalSetTermShiftContainerWitness_membershipBounded.subst _) (.and ((boundedInternalSetFiniteTermMapWitness_membershipBounded 2).subst _) (.and ((boundedInternalSetTemplateInstantiationWitness_membershipBounded _).subst _) (.and ((boundedInternalSetBodyLiftWitness_membershipBounded 2).subst _) (.and (boundedInternalSetAndGraph_membershipBounded _ _ _) (.and (boundedInternalSetMembershipBexWitness_membershipBounded.subst _) (.and (boundedInternalSetMembershipBexWitness_membershipBounded.subst _) (boundedInternalSetMembershipBexWitness_membershipBounded.subst _)))))))))))))))))))))))))))

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem eval_boundedInternalGodelDomainEnumerationWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalGodelDomainEnumerationWitness ↔
      ∃ i ∈ e 5, ∃ a ∈ e 5, ∃ z ∈ e 5, ∃ N ∈ e 5,
        ∃ v1 ∈ e 5, ∃ v2 ∈ e 5, ∃ R ∈ e 5, ∃ b ∈ e 5,
          ∃ g ∈ e 5, ∃ L ∈ e 5, ∃ A ∈ e 5, ∃ Q2 ∈ e 5, ∃ Q1 ∈ e 5,
            i = (0 : V) ∧ a = (e 3) ‘ i ∧ z = internalSetBvar i ∧
            N = internalSetNativeContext 3 (e 2) ∧
            (V ⊧/![v1,a,e 5] boundedInternalSetTermShiftContainerWitness) ∧
            (V ⊧/![v2,v1,e 5] boundedInternalSetTermShiftContainerWitness) ∧
            (V ⊧/![R,v2,e 5] boundedInternalSetTermShiftContainerWitness) ∧
            (V ⊧/![b,z,R,e 5] (boundedInternalSetFiniteTermMapWitness 2)) ∧
            (V ⊧/![g,e 1,N,b,e 5] (boundedInternalSetTemplateInstantiationWitness
              (boundedDomainMemGraph (#0 : Semiterm ℒₛₑₜ Empty 2) #1))) ∧
            (V ⊧/![L,e 1,e 2,e 4,e 5] (boundedInternalSetBodyLiftWitness 2)) ∧
            A = internalSetAnd g L ∧
            (V ⊧/![Q2,z,A,e 5] boundedInternalSetMembershipBexWitness) ∧
            (V ⊧/![Q1,z,Q2,e 5] boundedInternalSetMembershipBexWitness) ∧
            (V ⊧/![e 0,a,Q1,e 5] boundedInternalSetMembershipBexWitness) := by
  have hS1 (ρ : Fin 19 → V) :
      V ⊧/ρ (boundedInternalSetTermShiftContainerWitness.subst ![#8,#11,#18]) ↔
        V ⊧/![ρ 8,ρ 11,ρ 18] boundedInternalSetTermShiftContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#8,#11,#18] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 8,ρ 11,ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hS2 (ρ : Fin 19 → V) :
      V ⊧/ρ (boundedInternalSetTermShiftContainerWitness.subst ![#7,#8,#18]) ↔
        V ⊧/![ρ 7,ρ 8,ρ 18] boundedInternalSetTermShiftContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#7,#8,#18] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 7,ρ 8,ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hS3 (ρ : Fin 19 → V) :
      V ⊧/ρ (boundedInternalSetTermShiftContainerWitness.subst ![#6,#7,#18]) ↔
        V ⊧/![ρ 6,ρ 7,ρ 18] boundedInternalSetTermShiftContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#6,#7,#18] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 6,ρ 7,ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hB (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetFiniteTermMapWitness 2).subst ![#5,#10,#6,#18]) ↔
        V ⊧/![ρ 5,ρ 10,ρ 6,ρ 18] (boundedInternalSetFiniteTermMapWitness 2) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#5,#10,#6,#18] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 5,ρ 10,ρ 6,ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hT (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetTemplateInstantiationWitness
        (boundedDomainMemGraph (#0 : Semiterm ℒₛₑₜ Empty 2) #1)).subst ![#4,#14,#9,#5,#18]) ↔
        V ⊧/![ρ 4,ρ 14,ρ 9,ρ 5,ρ 18] (boundedInternalSetTemplateInstantiationWitness
        (boundedDomainMemGraph (#0 : Semiterm ℒₛₑₜ Empty 2) #1)) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#4,#14,#9,#5,#18] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 4,ρ 14,ρ 9,ρ 5,ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hLift (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetBodyLiftWitness 2).subst ![#3,#14,#15,#17,#18]) ↔
        V ⊧/![ρ 3,ρ 14,ρ 15,ρ 17,ρ 18] (boundedInternalSetBodyLiftWitness 2) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#3,#14,#15,#17,#18] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 3,ρ 14,ρ 15,ρ 17,ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hQ2 (ρ : Fin 19 → V) :
      V ⊧/ρ (boundedInternalSetMembershipBexWitness.subst ![#1,#10,#2,#18]) ↔
        V ⊧/![ρ 1,ρ 10,ρ 2,ρ 18] boundedInternalSetMembershipBexWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#1,#10,#2,#18] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 1,ρ 10,ρ 2,ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hQ1 (ρ : Fin 19 → V) :
      V ⊧/ρ (boundedInternalSetMembershipBexWitness.subst ![#0,#10,#1,#18]) ↔
        V ⊧/![ρ 0,ρ 10,ρ 1,ρ 18] boundedInternalSetMembershipBexWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#0,#10,#1,#18] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 0,ρ 10,ρ 1,ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hO (ρ : Fin 19 → V) :
      V ⊧/ρ (boundedInternalSetMembershipBexWitness.subst ![#13,#11,#0,#18]) ↔
        V ⊧/![ρ 13,ρ 11,ρ 0,ρ 18] boundedInternalSetMembershipBexWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#13,#11,#0,#18] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 13,ρ 11,ρ 0,ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalGodelDomainEnumerationWitness,eval_membershipBex,
    Semiterm.val_bvar,Matrix.cons_val,cast_zero_def,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    eval_boundedNumeralGraph_iff,eval_boundedValueGraph_iff,
    eval_boundedTaggedKPairGraph_iff,internalSetBvar,
    eval_boundedInternalSetFixedContextGraph_iff,eval_boundedInternalSetAndGraph_iff,
    hS1,hS2,hS3,hB,hT,hLift,hQ2,hQ1,hO]

attribute [local irreducible] boundedInternalGodelDomainEnumerationWitness

omit [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem lifted_tuple2_environment (b z R C : V) :
    internalSetFiniteTermMapEnvironment b ![z,R] C = ![b,z,R,C] := by
  funext i
  fin_cases i <;> rfl

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalGodelDomainEnumerationWitness_mono_support
    {y X n t p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y,X,n,t,p,C] boundedInternalGodelDomainEnumerationWitness) :
    V ⊧/![y,X,n,t,p,D] boundedInternalGodelDomainEnumerationWitness := by
  have hData := (eval_boundedInternalGodelDomainEnumerationWitness_iff _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨i,hi,a,ha,z,hz,N,hN,v1,hv1,v2,hv2,R,hR,b,hb,g,hg,L,hL,A,hA,Q2,hQ2,Q1,hQ1,
      h0,hv,hzEq,hNEq,hS1,hS2,hS3,hB,hT,hLift,hAEq,h2,h1,hO⟩ :=
    hData
  have hB' : V ⊧/![b,z,R,D] (boundedInternalSetFiniteTermMapWitness 2) := by
    have hBC : V ⊧/(internalSetFiniteTermMapEnvironment b ![z,R] C)
        (boundedInternalSetFiniteTermMapWitness 2) := by
      rw [lifted_tuple2_environment]
      exact hB
    have hBD := boundedInternalSetFiniteTermMapWitness_mono_support hCD hBC
    simpa only [lifted_tuple2_environment] using hBD
  apply (eval_boundedInternalGodelDomainEnumerationWitness_iff ![y,X,n,t,p,D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨i,hCD _ hi,a,hCD _ ha,z,hCD _ hz,N,hCD _ hN,v1,hCD _ hv1,v2,hCD _ hv2,
      R,hCD _ hR,b,hCD _ hb,g,hCD _ hg,L,hCD _ hL,A,hCD _ hA,Q2,hCD _ hQ2,
      Q1,hCD _ hQ1,h0,hv,hzEq,hNEq,
      boundedInternalSetTermShiftContainerWitness_mono_support hCD hS1,
      boundedInternalSetTermShiftContainerWitness_mono_support hCD hS2,
      boundedInternalSetTermShiftContainerWitness_mono_support hCD hS3,hB',
      boundedInternalSetTemplateInstantiationWitness_mono_support _ hCD hT,
      boundedInternalSetBodyLiftWitness_mono_support 2 hCD hLift,hAEq,
      boundedInternalSetMembershipBexWitness_mono_support hCD h2,
      boundedInternalSetMembershipBexWitness_mono_support hCD h1,
      boundedInternalSetMembershipBexWitness_mono_support hCD hO⟩

theorem boundedInternalGodelDomainEnumerationWitness_sound {y X n t p C : V}
    (h : V ⊧/![y,X,n,t,p,C] boundedInternalGodelDomainEnumerationWitness) :
    y = internalGodelDomainEnumeration X n t p := by
  have hData := (eval_boundedInternalGodelDomainEnumerationWitness_iff _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨i,_hi,a,_ha,z,_hz,N,_hN,v1,_hv1,v2,_hv2,R,_hR,b,_hb,g,_hg,L,_hL,A,_hA,
      Q2,_hQ2,Q1,_hQ1,rfl,rfl,rfl,rfl,hS1,hS2,hS3,hB,hT,hLift,rfl,h2,h1,hO⟩ :=
    hData
  have hv1 := boundedInternalSetTermShiftContainerWitness_sound hS1
  have hv2 := boundedInternalSetTermShiftContainerWitness_sound hS2
  have hR := boundedInternalSetTermShiftContainerWitness_sound hS3
  have hData := boundedInternalSetTemplateInstantiationWitness_sound hT
  have hbQuote : b = quoteInternalAssignment
      (internalSetTerms X (internalSetNativeContext 3 n))
      ![internalSetBvar (0 : V),R] := by
    have hEq := boundedInternalSetFiniteTermMapWitness_eq_quoteInternalAssignment_of_mem_function
      (internalSetTerms X (internalSetNativeContext 3 n)) hData.2.2.1 hB
    convert hEq using 2
    funext j
    fin_cases j <;> rfl
  have hg : g = internalGodelDomainEnumerationTest X (internalSetNativeContext 3 n)
      (internalSetBvar (0 : V)) R := by
    rw [hbQuote] at hT
    exact boundedInternalSetTemplateInstantiationWitness_sound_of_quote hT
  have hL := (boundedInternalSetBodyLiftWitness_sound 2 hLift).2.2.2
  have hQ2 := boundedInternalSetMembershipBexWitness_sound h2
  have hQ1 := boundedInternalSetMembershipBexWitness_sound h1
  have hy := boundedInternalSetMembershipBexWitness_sound hO
  simpa only [internalGodelDomainEnumeration,internalSetNativeTermLift,hg,hL,hQ2,hQ1,
    hv1,hv2,hR] using hy

theorem boundedInternalGodelDomainEnumerationWitness_output_bounded {y X n t p C : V}
    (h : V ⊧/![y,X,n,t,p,C] boundedInternalGodelDomainEnumerationWitness)
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) : IsInternalBoundedFormula X n y := by
  rw [boundedInternalGodelDomainEnumerationWitness_sound h]
  exact internalGodelDomainEnumeration_bounded ht hp


private theorem lifted_finite_hf {k : ℕ} (v : Fin k → V)
    (hv : ∀ i, v i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet v Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite v Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact hv i)

/-- Fixed-template packaging is independent of the particular enumerator.
The finite tuple is the actual unchanged quotation, not a chosen code. -/
private theorem lifted_template_hf_certificate {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) {X n : V} {w : Fin k → V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hw : ∀ i, IsInternalSetTerm X n (w i)) :
    quoteInternalAssignment (internalSetTerms X n) w ∈ cumulativeHierarchy (ω : V) ∧
      internalSetBoundedInstantiateFormula X n φ w ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetBoundedInstantiateFormula X n φ w,X,n,
          quoteInternalAssignment (internalSetTerms X n) w,C]
          (boundedInternalSetTemplateInstantiationWitness φ) := by
  have hEntries : ∀ i, w i ∈ internalSetTerms X n := fun i ↦ mem_internalSetTerms.mpr (hw i)
  have hbTyped := (quoteInternalAssignment_valid w hEntries).2
  have hbHF := quoteInternalAssignment_mem_cumulativeHierarchy_omega_of_entries
    (internalSetTerms X n) hEntries
    (fun i ↦ (hw i).mem_cumulativeHierarchy_omega_of_free_codes (lifted_names_hf hX))
  obtain ⟨C,hC,h⟩ := exists_hf_boundedInternalSetTemplateInstantiationWitness φ hX hn hbTyped
  exact ⟨hbHF,internalSetBoundedTemplateInstance_mem_cumulativeHierarchy_omega φ hX hn hbTyped,
    C,hC,h⟩

/-- HF completeness uses the exact fixed domain predicate, actual
native shifts and actual prefix substitution. The native source body
can contain unrestricted quantifiers. -/
theorem exists_hf_boundedInternalGodelDomainEnumerationWitness
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalSetFormula X (succ n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalGodelDomainEnumeration X n t p,X,n,t,p,C]
        boundedInternalGodelDomainEnumerationWitness := by
  let a := t ‘ (0 : V)
  let z := internalSetBvar (0 : V)
  let N := internalSetNativeContext 3 n
  let v1 := internalSetTermShift a
  let v2 := internalSetTermShift v1
  let R := internalSetNativeTermLift 3 a
  let b := quoteInternalAssignment (internalSetTerms X N) ![z,R]
  let g := internalGodelDomainEnumerationTest X N z R
  let L := internalSetBoundedBodyLift 2 X n p
  let A := internalSetAnd g L
  let Q2 := internalSetMembershipBex z A
  let Q1 := internalSetMembershipBex z Q2
  have hTerm := lifted_unary_term ht
  have hNω : N ∈ (ω : V) := internalSetNativeContext_mem_omega hTerm.1 3
  have hzTerm : IsInternalSetTerm X N z :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨hNω,internalSetNativeContext_prefixIndex hTerm.1 (0 : Fin 3)⟩
  have hRTerm : IsInternalSetTerm X N R := hTerm.nativeLift 3
  have hEntries : ∀ i : Fin 2, (![z,R] : Fin 2 → V) i ∈ internalSetTerms X N := by
    simp only [Fin.forall_fin_succ]
    exact ⟨mem_internalSetTerms.mpr hzTerm,mem_internalSetTerms.mpr hRTerm,
      fun i ↦ Fin.elim0 i⟩
  obtain ⟨hb,hg,CT,hCT,hT⟩ := lifted_template_hf_certificate
    (boundedDomainMemGraph (#0 : Semiterm ℒₛₑₜ Empty 2) #1) hX hNω
    (w := ![z,R]) (Fin.cases hzTerm (Fin.cases hRTerm (fun i ↦ Fin.elim0 i)))
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have ha : a ∈ cumulativeHierarchy (ω : V) :=
    hTerm.mem_cumulativeHierarchy_omega_of_free_codes (lifted_names_hf hX)
  have hz : z ∈ cumulativeHierarchy (ω : V) :=
    internalSetBvar_mem_cumulativeHierarchy_omega h0
  have hN : N ∈ cumulativeHierarchy (ω : V) := mem_cumulativeHierarchy_omega_of_mem_omega hNω
  have hv1 : v1 ∈ cumulativeHierarchy (ω : V) := internalSetTermShift_mem_cumulativeHierarchy_omega ha
  have hv2 : v2 ∈ cumulativeHierarchy (ω : V) := internalSetTermShift_mem_cumulativeHierarchy_omega hv1
  have hR : R ∈ cumulativeHierarchy (ω : V) := internalSetTermShift_mem_cumulativeHierarchy_omega hv2
  have hL : L ∈ cumulativeHierarchy (ω : V) :=
    internalSetBoundedBodyLift_mem_cumulativeHierarchy_omega 2 hX hTerm.1 hp
  have hA : A ∈ cumulativeHierarchy (ω : V) := internalSetAnd_mem_cumulativeHierarchy_omega hg hL
  have hQ2 : Q2 ∈ cumulativeHierarchy (ω : V) :=
    internalSetMembershipBex_mem_cumulativeHierarchy_omega hz hA
  have hQ1 : Q1 ∈ cumulativeHierarchy (ω : V) :=
    internalSetMembershipBex_mem_cumulativeHierarchy_omega hz hQ2
  obtain ⟨CS1,hCS1,hS1⟩ := exists_hf_boundedInternalSetTermShiftContainerWitness ha
  obtain ⟨CS2,hCS2,hS2⟩ := exists_hf_boundedInternalSetTermShiftContainerWitness hv1
  obtain ⟨CS3,hCS3,hS3⟩ := exists_hf_boundedInternalSetTermShiftContainerWitness hv2
  obtain ⟨CL,hCL,hLift⟩ := exists_hf_boundedInternalSetBodyLiftWitness 2 hX hTerm.1 hp
  obtain ⟨C2,hC2,h2⟩ := exists_hf_boundedInternalSetMembershipBexWitness hz hA
  obtain ⟨C1,hC1,h1⟩ := exists_hf_boundedInternalSetMembershipBexWitness hz hQ2
  obtain ⟨CO,hCO,hO⟩ := exists_hf_boundedInternalSetMembershipBexWitness ha hQ1
  let supports : Fin 8 → V := ![CS1,CS2,CS3,CT,CL,C2,C1,CO]
  have hSupports : ∀ i, supports i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hCS1,hCS2,hCS3,hCT,hCL,hC2,hC1,hCO,fun i ↦ Fin.elim0 i⟩
  let values : Fin 13 → V := ![0,a,z,N,v1,v2,R,b,g,L,A,Q2,Q1]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨h0,ha,hz,hN,hv1,hv2,hR,hb,hg,hL,hA,hQ2,hQ1,fun i ↦ Fin.elim0 i⟩
  let S := quoteInternalFiniteSet values Finset.univ
  let U := quoteInternalFiniteSet supports Finset.univ
  let C := (⋃ˢ U) ∪ S
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.sUnion_mem_cumulativeHierarchy (lifted_finite_hf supports hSupports))
      (lifted_finite_hf values hValues)
  have hSub (i : Fin 8) : supports i ⊆ C := fun x hx ↦
    mem_union_iff.mpr (.inl (mem_sUnion_iff.mpr
      ⟨supports i,mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩,hx⟩))
  have hMem (i : Fin 13) : values i ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  have hB : V ⊧/![b,z,R,C] (boundedInternalSetFiniteTermMapWitness 2) := by
    have hbEq : b = internalSetFiniteTupleMap ![z,R] :=
      (internalSetFiniteTupleMap_eq_quoteInternalAssignment _ _ hEntries).symm
    rw [hbEq]
    rw [← lifted_tuple2_environment (internalSetFiniteTupleMap ![z,R]) z R C]
    exact boundedInternalSetFiniteTermMapWitness_complete ![z,R] C
  refine ⟨C,hC,?_⟩
  apply (eval_boundedInternalGodelDomainEnumerationWitness_iff
    ![internalGodelDomainEnumeration X n t p,X,n,t,p,C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨0,hMem 0,a,hMem 1,z,hMem 2,N,hMem 3,v1,hMem 4,v2,hMem 5,R,hMem 6,b,hMem 7,
      g,hMem 8,L,hMem 9,A,hMem 10,Q2,hMem 11,Q1,hMem 12,rfl,rfl,rfl,rfl,
      boundedInternalSetTermShiftContainerWitness_mono_support (hSub 0) hS1,
      boundedInternalSetTermShiftContainerWitness_mono_support (hSub 1) hS2,
      boundedInternalSetTermShiftContainerWitness_mono_support (hSub 2) hS3,hB,
      boundedInternalSetTemplateInstantiationWitness_mono_support _ (hSub 3) hT,
      boundedInternalSetBodyLiftWitness_mono_support 2 (hSub 4) hLift,rfl,
      boundedInternalSetMembershipBexWitness_mono_support (hSub 5) h2,
      boundedInternalSetMembershipBexWitness_mono_support (hSub 6) h1,
      boundedInternalSetMembershipBexWitness_mono_support (hSub 7) hO⟩

/-- The finite production support bounds the two immediate inputs to
the final constructor, so completeness also gives actual HF output. -/
theorem internalGodelDomainEnumeration_mem_cumulativeHierarchy_omega
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalSetFormula X (succ n) p) :
    internalGodelDomainEnumeration X n t p ∈ cumulativeHierarchy (ω : V) := by
  obtain ⟨C,hC,h⟩ := exists_hf_boundedInternalGodelDomainEnumerationWitness hX ht hp
  have hData := (eval_boundedInternalGodelDomainEnumerationWitness_iff _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨i,_hi,a,ha,z,_hz,N,_hN,v1,_hv1,v2,_hv2,R,_hR,b,_hb,g,_hg,L,_hL,A,_hA,
      Q2,_hQ2,Q1,hQ1,_h0,_hv,_hzEq,_hNEq,_hS1,_hS2,_hS3,_hB,_hT,_hLift,_hAeq,
      _h2,_h1,hO⟩ := hData
  have hy : internalGodelDomainEnumeration X n t p = internalSetMembershipBex a Q1 :=
    boundedInternalSetMembershipBexWitness_sound hO
  rw [hy]
  have hTrans := cumulativeHierarchy_isTransitive (V := V) IsOrdinal.ω
  exact internalSetMembershipBex_mem_cumulativeHierarchy_omega
    (hTrans.transitive C hC a ha) (hTrans.transitive C hC Q1 hQ1)

theorem internalGodelDomainEnumeration_eq_iff_hf_bounded_certificate
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalSetFormula X (succ n) p) (y : V) :
    y = internalGodelDomainEnumeration X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,X,n,t,p,C] boundedInternalGodelDomainEnumerationWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalGodelDomainEnumerationWitness hX ht hp
  · rintro ⟨C,_hC,h⟩
    exact boundedInternalGodelDomainEnumerationWitness_sound h

end LO.FirstOrder.SetTheory
