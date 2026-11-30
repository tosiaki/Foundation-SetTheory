module

public import Foundation.FirstOrder.SetTheory.InternalSetPairEnumerationCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetGuardedConstructorCertificates
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Literal syntax production for actual TripleRows. The nine auxiliaries
are the first two successor contexts, zero, Bvar0, prefix-substituted body,
component body, and the three unchanged inner certificate supports.
Arguments are output,free names,native tail,input term,source body,support. -/
def boundedInternalSetTripleRowsEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9 (membershipBex #10 (membershipBex #11 (membershipBex #12 (membershipBex #13 ((boundedInsertGraph #8 #11 #11 ⋏
      boundedInsertGraph #7 #8 #8 ⋏ boundedNumeralGraph 0 #6 ⋏
      boundedTaggedKPairGraph 0 #5 #6 ⋏
      (boundedInternalSetPrefixSubstitutionWitness (![0,1,3] : Fin 3 → Fin 4)).subst
        ![#4,#10,#11,#13,#2] ⋏
      boundedInternalSetPairComponentsEnumerationWitness.subst ![#3,#10,#7,#5,#4,#1] ⋏
      boundedInternalSetPairRowsEnumerationWitness.subst ![#9,#10,#11,#12,#3,#0]))))))))))

theorem boundedInternalSetTripleRowsEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetTripleRowsEnumerationWitness :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12 (.bex #13 ((.and (boundedInsertGraph_membershipBounded _ _ _)
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and (boundedNumeralGraph_membershipBounded _ _)
          (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
            (.and ((boundedInternalSetPrefixSubstitutionWitness_membershipBounded _).subst _)
              (.and (boundedInternalSetPairComponentsEnumerationWitness_membershipBounded.subst _)
                (boundedInternalSetPairRowsEnumerationWitness_membershipBounded.subst _))))))))))))))))

/-- Literal production of the actual two input lookups, term shift,
prefix swap and two membership-existential constructors. The original
input map itself is not required to be a member of the outer support. -/
def boundedInternalGodelProductRowsEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9 (membershipBex #10 (membershipBex #11 (membershipBex #12 (membershipBex #13 (membershipBex #14 (membershipBex #15 ((boundedNumeralGraph 0 #10 ⋏ boundedNumeralGraph 1 #9 ⋏
      boundedValueGraph #8 #14 #10 ⋏ boundedValueGraph #7 #14 #9 ⋏
      boundedInternalSetTermShiftContainerWitness.subst ![#6,#7,#3] ⋏
      (boundedInternalSetPrefixSubstitutionWitness (![1,0] : Fin 2 → Fin 2)).subst ![#5,#12,#13,#15,#2] ⋏
      boundedInternalSetMembershipBexWitness.subst ![#4,#6,#5,#1] ⋏
      boundedInternalSetMembershipBexWitness.subst ![#11,#8,#4,#0]))))))))))))

theorem boundedInternalGodelProductRowsEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelProductRowsEnumerationWitness :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12 (.bex #13 (.bex #14 (.bex #15 ((.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedValueGraph_membershipBounded _ _ _)
          (.and (boundedValueGraph_membershipBounded _ _ _)
            (.and (boundedInternalSetTermShiftContainerWitness_membershipBounded.subst _)
              (.and ((boundedInternalSetPrefixSubstitutionWitness_membershipBounded _).subst _)
                (.and (boundedInternalSetMembershipBexWitness_membershipBounded.subst _)
                  (boundedInternalSetMembershipBexWitness_membershipBounded.subst _)))))))))))))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem higher_rows_val_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin j → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem higher_rows_val_empty (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

theorem eval_boundedInternalSetTripleRowsEnumerationWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalSetTripleRowsEnumerationWitness ↔
      ∃ K1 ∈ e 5, ∃ K2 ∈ e 5, ∃ z ∈ e 5, ∃ b ∈ e 5,
        ∃ R ∈ e 5, ∃ Q ∈ e 5, ∃ WP ∈ e 5, ∃ WC ∈ e 5, ∃ WR ∈ e 5,
          K1 = succ (e 2) ∧ K2 = succ K1 ∧ z = (0 : V) ∧ b = internalSetBvar z ∧
            (V ⊧/![R,e 1,e 2,e 4,WP]
              (boundedInternalSetPrefixSubstitutionWitness (![0,1,3] : Fin 3 → Fin 4))) ∧
            (V ⊧/![Q,e 1,K2,b,R,WC] boundedInternalSetPairComponentsEnumerationWitness) ∧
            V ⊧/![e 0,e 1,e 2,e 3,Q,WR] boundedInternalSetPairRowsEnumerationWitness := by
  have hPrefix (ρ : Fin 15 → V) :
      V ⊧/ρ ((boundedInternalSetPrefixSubstitutionWitness (![0,1,3] : Fin 3 → Fin 4)).subst
        ![#4,#10,#11,#13,#2]) ↔
      V ⊧/![ρ 4,ρ 10,ρ 11,ρ 13,ρ 2]
        (boundedInternalSetPrefixSubstitutionWitness (![0,1,3] : Fin 3 → Fin 4)) := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#4,#10,#11,#13,#2] i : Semiterm ℒₛₑₜ Empty 15).valm V ρ Empty.elim) =
        ![ρ 4,ρ 10,ρ 11,ρ 13,ρ 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hComp (ρ : Fin 15 → V) :
      V ⊧/ρ (boundedInternalSetPairComponentsEnumerationWitness.subst ![#3,#10,#7,#5,#4,#1]) ↔
      V ⊧/![ρ 3,ρ 10,ρ 7,ρ 5,ρ 4,ρ 1] boundedInternalSetPairComponentsEnumerationWitness := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#3,#10,#7,#5,#4,#1] i : Semiterm ℒₛₑₜ Empty 15).valm V ρ Empty.elim) =
        ![ρ 3,ρ 10,ρ 7,ρ 5,ρ 4,ρ 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hRows (ρ : Fin 15 → V) :
      V ⊧/ρ (boundedInternalSetPairRowsEnumerationWitness.subst ![#9,#10,#11,#12,#3,#0]) ↔
      V ⊧/![ρ 9,ρ 10,ρ 11,ρ 12,ρ 3,ρ 0] boundedInternalSetPairRowsEnumerationWitness := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#9,#10,#11,#12,#3,#0] i : Semiterm ℒₛₑₜ Empty 15).valm V ρ Empty.elim) =
        ![ρ 9,ρ 10,ρ 11,ρ 12,ρ 3,ρ 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  simp only [boundedInternalSetTripleRowsEnumerationWitness,eval_membershipBex,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    eval_boundedInsertGraph_iff,eval_boundedNumeralGraph_iff,eval_boundedTaggedKPairGraph_iff,
    Semiterm.val_bvar,Matrix.cons_val,hPrefix,hComp,hRows,internalSetBvar,cast_zero_def]
  all_goals rfl

theorem eval_boundedInternalGodelProductRowsEnumerationWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalGodelProductRowsEnumerationWitness ↔
      ∃ z ∈ e 5, ∃ o ∈ e 5, ∃ u0 ∈ e 5, ∃ u1 ∈ e 5,
        ∃ v1 ∈ e 5, ∃ R ∈ e 5, ∃ Q ∈ e 5, ∃ WS ∈ e 5,
          ∃ WP ∈ e 5, ∃ WI ∈ e 5, ∃ WO ∈ e 5,
            z = (0 : V) ∧ o = (1 : V) ∧ u0 = (e 3) ‘ z ∧ u1 = (e 3) ‘ o ∧
              (V ⊧/![v1,u1,WS] boundedInternalSetTermShiftContainerWitness) ∧
              (V ⊧/![R,e 1,e 2,e 4,WP]
                (boundedInternalSetPrefixSubstitutionWitness (![1,0] : Fin 2 → Fin 2))) ∧
              (V ⊧/![Q,v1,R,WI] boundedInternalSetMembershipBexWitness) ∧
              V ⊧/![e 0,u0,Q,WO] boundedInternalSetMembershipBexWitness := by
  have hShift (ρ : Fin 17 → V) :
      V ⊧/ρ (boundedInternalSetTermShiftContainerWitness.subst ![#6,#7,#3]) ↔
      V ⊧/![ρ 6,ρ 7,ρ 3] boundedInternalSetTermShiftContainerWitness := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#6,#7,#3] i : Semiterm ℒₛₑₜ Empty 17).valm V ρ Empty.elim) =
        ![ρ 6,ρ 7,ρ 3] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hPrefix (ρ : Fin 17 → V) :
      V ⊧/ρ ((boundedInternalSetPrefixSubstitutionWitness (![1,0] : Fin 2 → Fin 2)).subst
        ![#5,#12,#13,#15,#2]) ↔
      V ⊧/![ρ 5,ρ 12,ρ 13,ρ 15,ρ 2]
        (boundedInternalSetPrefixSubstitutionWitness (![1,0] : Fin 2 → Fin 2)) := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#5,#12,#13,#15,#2] i : Semiterm ℒₛₑₜ Empty 17).valm V ρ Empty.elim) =
        ![ρ 5,ρ 12,ρ 13,ρ 15,ρ 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hInner (ρ : Fin 17 → V) :
      V ⊧/ρ (boundedInternalSetMembershipBexWitness.subst ![#4,#6,#5,#1]) ↔
      V ⊧/![ρ 4,ρ 6,ρ 5,ρ 1] boundedInternalSetMembershipBexWitness := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#4,#6,#5,#1] i : Semiterm ℒₛₑₜ Empty 17).valm V ρ Empty.elim) =
        ![ρ 4,ρ 6,ρ 5,ρ 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hOuter (ρ : Fin 17 → V) :
      V ⊧/ρ (boundedInternalSetMembershipBexWitness.subst ![#11,#8,#4,#0]) ↔
      V ⊧/![ρ 11,ρ 8,ρ 4,ρ 0] boundedInternalSetMembershipBexWitness := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#11,#8,#4,#0] i : Semiterm ℒₛₑₜ Empty 17).valm V ρ Empty.elim) =
        ![ρ 11,ρ 8,ρ 4,ρ 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  simp only [boundedInternalGodelProductRowsEnumerationWitness,eval_membershipBex,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    eval_boundedNumeralGraph_iff,eval_boundedValueGraph_iff,
    Semiterm.val_bvar,Matrix.cons_val,hShift,hPrefix,hInner,hOuter,cast_zero_def,cast_one_def]

attribute [local irreducible] boundedInternalSetTripleRowsEnumerationWitness
  boundedInternalGodelProductRowsEnumerationWitness

variable [V ⊧ₘ* 𝗭𝗙]

theorem internalSetTripleRowsEnumeration_formula {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 3 n) p) :
    IsInternalSetFormula X n (internalSetTripleRowsEnumeration X n t p) := by
  have hz : IsInternalSetTerm X (internalSetNativeContext 2 n) (internalSetBvar (0 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega ht.1 2,internalSetNativeContext_prefixIndex ht.1 (0 : Fin 2)⟩
  exact internalSetPairRowsEnumeration_formula ht (internalSetPairComponentsEnumeration_formula hz
    (internalSetBoundedPrefixSubst_formula (![0,1,3] : Fin 3 → Fin 4) ht.1 hp))

theorem internalGodelProductRowsEnumeration_formula {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    IsInternalSetFormula X n (internalGodelProductRowsEnumeration X n t p) := by
  have h0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
    (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (2 : V))))
  have h1 : IsInternalSetTerm X n (t ‘ (1 : V)) := mem_internalSetTerms.mp
    (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (1 : V) ∈ (2 : V))))
  exact internalSetRowMembershipBex_formula h0 (internalSetRowMembershipBex_formula h1.shift
    (internalSetBoundedPrefixSubst_formula (![1,0] : Fin 2 → Fin 2) h0.1 hp))

theorem boundedInternalSetTripleRowsEnumerationWitness_sound {y X n t p C : V}
    (h : V ⊧/![y,X,n,t,p,C] boundedInternalSetTripleRowsEnumerationWitness) :
    y = internalSetTripleRowsEnumeration X n t p := by
  obtain ⟨K1,_hK1,K2,_hK2,z,_hz,b,_hb,R,_hR,Q,_hQ,WP,_hWP,WC,_hWC,WR,_hWR,
    rfl,rfl,rfl,rfl,hP,hC,hR⟩ := (eval_boundedInternalSetTripleRowsEnumerationWitness_iff _).mp h
  have heP := (boundedInternalSetPrefixSubstitutionWitness_sound (![0,1,3] : Fin 3 → Fin 4) hP).2.2.2
  have heC := boundedInternalSetPairComponentsEnumerationWitness_sound hC
  have heR := boundedInternalSetPairRowsEnumerationWitness_sound hR
  rw [heP] at heC
  rw [heC] at heR
  exact heR

theorem boundedInternalGodelProductRowsEnumerationWitness_sound {y X n t p C : V}
    (h : V ⊧/![y,X,n,t,p,C] boundedInternalGodelProductRowsEnumerationWitness) :
    y = internalGodelProductRowsEnumeration X n t p := by
  obtain ⟨z,_hz,o,_ho,u0,_hu0,u1,_hu1,v1,_hv1,R,_hR,Q,_hQ,WS,_hWS,WP,_hWP,WI,_hWI,WO,_hWO,
    rfl,rfl,rfl,rfl,hS,hP,hI,hO⟩ := (eval_boundedInternalGodelProductRowsEnumerationWitness_iff _).mp h
  have heS := boundedInternalSetTermShiftContainerWitness_sound hS
  have heP := (boundedInternalSetPrefixSubstitutionWitness_sound (![1,0] : Fin 2 → Fin 2) hP).2.2.2
  have heI := boundedInternalSetMembershipBexWitness_sound hI
  have heO := boundedInternalSetMembershipBexWitness_sound hO
  rw [heS,heP] at heI
  rw [heI] at heO
  exact heO

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalSetTripleRowsEnumerationWitness_mono_support {y X n t p C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y,X,n,t,p,C] boundedInternalSetTripleRowsEnumerationWitness) :
    V ⊧/![y,X,n,t,p,D] boundedInternalSetTripleRowsEnumerationWitness := by
  obtain ⟨K1,hK1,K2,hK2,z,hz,b,hb,R,hR,Q,hQ,WP,hWP,WC,hWC,WR,hWR,hRest⟩ :=
    (eval_boundedInternalSetTripleRowsEnumerationWitness_iff ![y,X,n,t,p,C]).mp h
  exact (eval_boundedInternalSetTripleRowsEnumerationWitness_iff ![y,X,n,t,p,D]).mpr
    ⟨K1,hCD _ hK1,K2,hCD _ hK2,z,hCD _ hz,b,hCD _ hb,R,hCD _ hR,Q,hCD _ hQ,
      WP,hCD _ hWP,WC,hCD _ hWC,WR,hCD _ hWR,hRest⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalGodelProductRowsEnumerationWitness_mono_support {y X n t p C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y,X,n,t,p,C] boundedInternalGodelProductRowsEnumerationWitness) :
    V ⊧/![y,X,n,t,p,D] boundedInternalGodelProductRowsEnumerationWitness := by
  obtain ⟨z,hz,o,ho,u0,hu0,u1,hu1,v1,hv1,R,hR,Q,hQ,WS,hWS,WP,hWP,WI,hWI,WO,hWO,hRest⟩ :=
    (eval_boundedInternalGodelProductRowsEnumerationWitness_iff ![y,X,n,t,p,C]).mp h
  exact (eval_boundedInternalGodelProductRowsEnumerationWitness_iff ![y,X,n,t,p,D]).mpr
    ⟨z,hCD _ hz,o,hCD _ ho,u0,hCD _ hu0,u1,hCD _ hu1,v1,hCD _ hv1,R,hCD _ hR,Q,hCD _ hQ,
      WS,hCD _ hWS,WP,hCD _ hWP,WI,hCD _ hWI,WO,hCD _ hWO,hRest⟩

private theorem higher_rows_finite_hf {j : ℕ} (a : Fin j → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

theorem internalSetTripleRowsEnumeration_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 3 n) p) :
    internalSetTripleRowsEnumeration X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetTripleRowsEnumeration X n t p,X,n,t,p,C]
          boundedInternalSetTripleRowsEnumerationWitness := by
  let K1 := succ n
  let K2 := internalSetNativeContext 2 n
  let z : V := 0
  let b := internalSetBvar z
  let R := internalSetBoundedPrefixSubst X n (![0,1,3] : Fin 3 → Fin 4) p
  let Q := internalSetPairComponentsEnumeration X K2 b R
  have hK1 := mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed ht.1)
  have hK2 := mem_cumulativeHierarchy_omega_of_mem_omega (internalSetNativeContext_mem_omega ht.1 2)
  have hz := mem_cumulativeHierarchy_omega_of_mem_omega (zero_mem_ω (V := V))
  have hb := internalSetBvar_mem_cumulativeHierarchy_omega hz
  have hTerm : IsInternalSetTerm X K2 b := isInternalSetTerm_bvar_iff.mpr
    ⟨internalSetNativeContext_mem_omega ht.1 2,internalSetNativeContext_prefixIndex ht.1 (0 : Fin 2)⟩
  have hR := internalSetBoundedPrefixSubst_formula (![0,1,3] : Fin 3 → Fin 4) ht.1 hp
  have hRHF := internalSetBoundedPrefixSubst_mem_cumulativeHierarchy_omega
    (![0,1,3] : Fin 3 → Fin 4) hX ht.1 hp
  obtain ⟨WP,hWP,hAcceptP⟩ := exists_hf_boundedInternalSetPrefixSubstitutionWitness
    (![0,1,3] : Fin 3 → Fin 4) hX ht.1 hp
  obtain ⟨hQHF,WC,hWC,hAcceptC⟩ := internalSetPairComponentsEnumeration_complete hX hTerm hR
  have hQ := internalSetPairComponentsEnumeration_formula hTerm hR
  obtain ⟨hyHF,WR,hWR,hAcceptR⟩ := internalSetPairRowsEnumeration_complete hX ht hQ
  let values : Fin 9 → V := ![K1,K2,z,b,R,Q,WP,WC,WR]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hK1,hK2,hz,hb,hRHF,hQHF,hWP,hWC,hWR,fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet values Finset.univ
  have hMem (i : Fin 9) : values i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ⟨hyHF,C,higher_rows_finite_hf values hValues,
    (eval_boundedInternalSetTripleRowsEnumerationWitness_iff _).mpr
      ⟨K1,hMem 0,K2,hMem 1,z,hMem 2,b,hMem 3,R,hMem 4,Q,hMem 5,WP,hMem 6,WC,hMem 7,WR,hMem 8,
        rfl,rfl,rfl,rfl,hAcceptP,hAcceptC,hAcceptR⟩⟩

theorem internalGodelProductRowsEnumeration_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    internalGodelProductRowsEnumeration X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelProductRowsEnumeration X n t p,X,n,t,p,C]
          boundedInternalGodelProductRowsEnumerationWitness := by
  let u0 := t ‘ (0 : V)
  let u1 := t ‘ (1 : V)
  let v1 := internalSetTermShift u1
  let R := internalSetBoundedPrefixSubst X n (![1,0] : Fin 2 → Fin 2) p
  let Q := internalSetMembershipBex v1 R
  have h0 : IsInternalSetTerm X n u0 := mem_internalSetTerms.mp
    (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (2 : V))))
  have h1 : IsInternalSetTerm X n u1 := mem_internalSetTerms.mp
    (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (1 : V) ∈ (2 : V))))
  have hNames : X ⊆ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx
  have hu0 := h0.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hu1 := h1.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hv1 := internalSetTermShift_mem_cumulativeHierarchy_omega hu1
  have hR := internalSetBoundedPrefixSubst_mem_cumulativeHierarchy_omega
    (![1,0] : Fin 2 → Fin 2) hX h0.1 hp
  have hQ := internalSetMembershipBex_mem_cumulativeHierarchy_omega hv1 hR
  have hy := internalSetMembershipBex_mem_cumulativeHierarchy_omega hu0 hQ
  have hz := mem_cumulativeHierarchy_omega_of_mem_omega (zero_mem_ω (V := V))
  have ho := mem_cumulativeHierarchy_omega_of_mem_omega (one_mem_ω (V := V))
  obtain ⟨WS,hWS,hAcceptS⟩ := exists_hf_boundedInternalSetTermShiftContainerWitness hu1
  obtain ⟨WP,hWP,hAcceptP⟩ := exists_hf_boundedInternalSetPrefixSubstitutionWitness
    (![1,0] : Fin 2 → Fin 2) hX h0.1 hp
  obtain ⟨WI,hWI,hAcceptI⟩ := exists_hf_boundedInternalSetMembershipBexWitness hv1 hR
  obtain ⟨WO,hWO,hAcceptO⟩ := exists_hf_boundedInternalSetMembershipBexWitness hu0 hQ
  let values : Fin 11 → V := ![0,1,u0,u1,v1,R,Q,WS,WP,WI,WO]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hz,ho,hu0,hu1,hv1,hR,hQ,hWS,hWP,hWI,hWO,fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet values Finset.univ
  have hMem (i : Fin 11) : values i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ⟨hy,C,higher_rows_finite_hf values hValues,
    (eval_boundedInternalGodelProductRowsEnumerationWitness_iff _).mpr
      ⟨0,hMem 0,1,hMem 1,u0,hMem 2,u1,hMem 3,v1,hMem 4,R,hMem 5,Q,hMem 6,
        WS,hMem 7,WP,hMem 8,WI,hMem 9,WO,hMem 10,rfl,rfl,rfl,rfl,hAcceptS,hAcceptP,hAcceptI,hAcceptO⟩⟩

theorem exists_hf_boundedInternalSetTripleRowsEnumerationWitness {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 3 n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetTripleRowsEnumeration X n t p,X,n,t,p,C]
        boundedInternalSetTripleRowsEnumerationWitness := (internalSetTripleRowsEnumeration_complete hX ht hp).2

theorem exists_hf_boundedInternalGodelProductRowsEnumerationWitness {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalGodelProductRowsEnumeration X n t p,X,n,t,p,C]
        boundedInternalGodelProductRowsEnumerationWitness := (internalGodelProductRowsEnumeration_complete hX ht hp).2

theorem internalSetTripleRowsEnumeration_eq_iff_hf_bounded_certificate {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 3 n) p) (y : V) :
    y = internalSetTripleRowsEnumeration X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,X,n,t,p,C] boundedInternalSetTripleRowsEnumerationWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetTripleRowsEnumerationWitness hX ht hp
  · rintro ⟨C,_hC,h⟩
    exact boundedInternalSetTripleRowsEnumerationWitness_sound h

theorem internalGodelProductRowsEnumeration_eq_iff_hf_bounded_certificate {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) (y : V) :
    y = internalGodelProductRowsEnumeration X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,X,n,t,p,C] boundedInternalGodelProductRowsEnumerationWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalGodelProductRowsEnumerationWitness hX ht hp
  · rintro ⟨C,_hC,h⟩
    exact boundedInternalGodelProductRowsEnumerationWitness_sound h

end LO.FirstOrder.SetTheory

