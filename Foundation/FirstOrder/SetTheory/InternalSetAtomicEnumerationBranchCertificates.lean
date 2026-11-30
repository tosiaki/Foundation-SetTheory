module

public import Foundation.FirstOrder.SetTheory.InternalSetEnumeratorGraphCertificates
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Literal production of the left-hole, nonzero-relation atomic leaf.
Arguments are output,X,n,u,t,C. Five actual intermediates are named:
succ n, zero, bound zero, the shifted input map, and its equality graph. -/
def boundedInternalSetEnumeratorLeftMembershipBranchWitness
    (φ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9
    (boundedInsertGraph #4 #7 #7 ⋏ boundedNumeralGraph 0 #3 ⋏
      boundedTaggedKPairGraph 0 #2 #3 ⋏
      boundedInternalSetShiftMapContainerWitness.subst ![#1,#6,#7,#9,#10] ⋏
      (boundedInternalSetEnumeratorGraphWitness φ).subst ![#0,#6,#4,#2,#1,#10] ⋏
      boundedInternalSetMembershipBexWitness.subst ![#5,#8,#0,#10])))))

theorem boundedInternalSetEnumeratorLeftMembershipBranchWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ) :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (.and (boundedInsertGraph_membershipBounded _ _ _)
      (.and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
          (.and (boundedInternalSetShiftMapContainerWitness_membershipBounded.subst _)
            (.and ((boundedInternalSetEnumeratorGraphWitness_membershipBounded hφ).subst _)
              (boundedInternalSetMembershipBexWitness_membershipBounded.subst _))))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

@[simp] theorem eval_boundedInternalSetEnumeratorLeftMembershipBranchWitness_iff
    (φ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ) ↔
      ∃ N ∈ e 5, ∃ i ∈ e 5, ∃ b ∈ e 5, ∃ S ∈ e 5, ∃ G ∈ e 5,
        N = succ (e 2) ∧ i = (0 : V) ∧ b = internalSetBvar i ∧
        (V ⊧/![S,e 1,e 2,e 4,e 5] boundedInternalSetShiftMapContainerWitness) ∧
        (V ⊧/![G,e 1,N,b,S,e 5] (boundedInternalSetEnumeratorGraphWitness φ)) ∧
        (V ⊧/![e 0,e 3,G,e 5] boundedInternalSetMembershipBexWitness) := by
  have hMap (ρ : Fin 11 → V) :
      V ⊧/ρ (boundedInternalSetShiftMapContainerWitness.subst ![#1,#6,#7,#9,#10]) ↔
        V ⊧/![ρ 1,ρ 6,ρ 7,ρ 9,ρ 10] boundedInternalSetShiftMapContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun j ↦ (![#1,#6,#7,#9,#10] j :
        Semiterm ℒₛₑₜ Empty 11).valm V ρ Empty.elim) = ![ρ 1,ρ 6,ρ 7,ρ 9,ρ 10] := by
      funext j
      fin_cases j <;> rfl
    rw [hEnv]
  have hGraph (ρ : Fin 11 → V) :
      V ⊧/ρ ((boundedInternalSetEnumeratorGraphWitness φ).subst ![#0,#6,#4,#2,#1,#10]) ↔
        V ⊧/![ρ 0,ρ 6,ρ 4,ρ 2,ρ 1,ρ 10] (boundedInternalSetEnumeratorGraphWitness φ) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun j ↦ (![#0,#6,#4,#2,#1,#10] j :
        Semiterm ℒₛₑₜ Empty 11).valm V ρ Empty.elim) = ![ρ 0,ρ 6,ρ 4,ρ 2,ρ 1,ρ 10] := by
      funext j
      fin_cases j <;> rfl
    rw [hEnv]
  have hBex (ρ : Fin 11 → V) :
      V ⊧/ρ (boundedInternalSetMembershipBexWitness.subst ![#5,#8,#0,#10]) ↔
        V ⊧/![ρ 5,ρ 8,ρ 0,ρ 10] boundedInternalSetMembershipBexWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun j ↦ (![#5,#8,#0,#10] j :
        Semiterm ℒₛₑₜ Empty 11).valm V ρ Empty.elim) = ![ρ 5,ρ 8,ρ 0,ρ 10] := by
      funext j
      fin_cases j <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetEnumeratorLeftMembershipBranchWitness,eval_membershipBex,
    Semiterm.val_bvar,Matrix.cons_val,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,eval_boundedInsertGraph_iff,
    eval_boundedNumeralGraph_iff,eval_boundedTaggedKPairGraph_iff,
    SetTheory.succ,internalSetBvar,cast_zero_def,hMap,hGraph,hBex]

attribute [local irreducible] boundedInternalSetEnumeratorLeftMembershipBranchWitness

variable [V ⊧ₘ* 𝗭𝗙]

/-- The unchanged raw leaf of internalSetEnumeratorAtom when only the
left term is the hole and the relation tag is nonzero. No hole name or
relation tag is stored or reconstructed by this fixed syntax program. -/
noncomputable def internalSetEnumeratorLeftMembershipBranch
    (E : V → V → V → V → V) (X n u t : V) : V :=
  internalSetMembershipBex u
    (internalSetEnumeratorGraph E X (succ n) (internalSetBvar (0 : V))
      (internalSetShiftMap X n t))

variable {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

theorem boundedInternalSetEnumeratorLeftMembershipBranchWitness_sound
    (hP : IsInternalSetEnumeratorProduction k E φ) {y X n u t C : V}
    (h : V ⊧/![y,X,n,u,t,C] (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ)) :
    y = internalSetEnumeratorLeftMembershipBranch E X n u t := by
  have hData := (eval_boundedInternalSetEnumeratorLeftMembershipBranchWitness_iff _ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨N,_hN,i,_hi,b,_hb,S,_hS,G,_hG,rfl,rfl,rfl,hMap,hGraph,hBex⟩ := hData
  have hS := boundedInternalSetShiftMapContainerWitness_sound hMap
  have hG := boundedInternalSetEnumeratorGraphWitness_sound hP hGraph
  have hy := boundedInternalSetMembershipBexWitness_sound hBex
  simpa only [internalSetEnumeratorLeftMembershipBranch,hS,hG] using hy

theorem boundedInternalSetEnumeratorLeftMembershipBranchWitness_mono_support
    (hP : IsInternalSetEnumeratorProduction k E φ) {y X n u t C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y,X,n,u,t,C] (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ)) :
    V ⊧/![y,X,n,u,t,D] (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ) := by
  have hData := (eval_boundedInternalSetEnumeratorLeftMembershipBranchWitness_iff _ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨N,hN,i,hi,b,hb,S,hS,G,hG,hNEq,h0,hbEq,hMap,hGraph,hBex⟩ := hData
  apply (eval_boundedInternalSetEnumeratorLeftMembershipBranchWitness_iff _ ![y,X,n,u,t,D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨N,hCD _ hN,i,hCD _ hi,b,hCD _ hb,S,hCD _ hS,G,hCD _ hG,hNEq,h0,hbEq,
    boundedInternalSetShiftMapContainerWitness_mono_support hCD hMap,
    boundedInternalSetEnumeratorGraphWitness_mono_support hP hCD hGraph,
    boundedInternalSetMembershipBexWitness_mono_support hCD hBex⟩

private theorem left_branch_names_hf {X : V} (hX : X ∈ cumulativeHierarchy (ω : V)) :
    X ⊆ cumulativeHierarchy (ω : V) :=
  fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem left_branch_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn,?_⟩
  letI := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  simpa only [zero_def] using h

private theorem left_branch_finite_hf {m : ℕ} (v : Fin m → V)
    (hv : ∀ j, v j ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet v Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite v Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨j,_hj,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact hv j)

/-- Actual input-mapHF suffices for the entire shifted graph leaf.
Whole ordinary-name-setHF is retained, but no hole marker or its HF
membership is a parameter of this certificate. -/
theorem internalSetEnumeratorLeftMembershipBranch_complete_of_mapHF
    (hP : IsInternalSetEnumeratorProduction k E φ) {X n u t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hu : IsInternalSetTerm X n u)
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetEnumeratorLeftMembershipBranch E X n u t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorLeftMembershipBranch E X n u t,X,n,u,t,C]
          (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ) := by
  let N := succ n
  let b := internalSetBvar (0 : V)
  let S := internalSetShiftMap X n t
  let G := internalSetEnumeratorGraph E X N b S
  have hnHF := mem_cumulativeHierarchy_omega_of_mem_omega hu.1
  have hN : N ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hu.1)
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have hbTerm : IsInternalSetTerm X N b := left_branch_zero hu.1
  have hb : b ∈ cumulativeHierarchy (ω : V) := internalSetBvar_mem_cumulativeHierarchy_omega h0
  have hS : S ∈ cumulativeHierarchy (ω : V) :=
    internalSetShiftMap_mem_cumulativeHierarchy_omega hX hnHF htHF
  have hSTyped : S ∈ internalSetTerms X N ^ k := internalSetShiftMap_mem_function ht
  obtain ⟨hG,CG,hCG,hGraph⟩ := internalSetEnumeratorGraph_complete_of_mapHF hP hX hbTerm hSTyped hS
  have huHF := hu.mem_cumulativeHierarchy_omega_of_free_codes (left_branch_names_hf hX)
  have hOutput : internalSetEnumeratorLeftMembershipBranch E X n u t ∈ cumulativeHierarchy (ω : V) :=
    internalSetMembershipBex_mem_cumulativeHierarchy_omega huHF hG
  obtain ⟨CS,hCS,hMap⟩ := exists_hf_boundedInternalSetShiftMapContainerWitness hX hnHF htHF
  obtain ⟨CB,hCB,hBex⟩ := exists_hf_boundedInternalSetMembershipBexWitness huHF hG
  let supports : Fin 3 → V := ![CS,CG,CB]
  have hSupports : ∀ j, supports j ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hCS,hCG,hCB,fun j ↦ Fin.elim0 j⟩
  let values : Fin 5 → V := ![N,0,b,S,G]
  have hValues : ∀ j, values j ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hN,h0,hb,hS,hG,fun j ↦ Fin.elim0 j⟩
  let U := quoteInternalFiniteSet supports Finset.univ
  let F := quoteInternalFiniteSet values Finset.univ
  let C := (⋃ˢ U) ∪ F
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.sUnion_mem_cumulativeHierarchy (left_branch_finite_hf supports hSupports))
      (left_branch_finite_hf values hValues)
  have hSub (j : Fin 3) : supports j ⊆ C := fun x hx ↦
    mem_union_iff.mpr (.inl (mem_sUnion_iff.mpr
      ⟨supports j,mem_quoteInternalFiniteSet.mpr ⟨j,Finset.mem_univ j,rfl⟩,hx⟩))
  have hMem (j : Fin 5) : values j ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨j,Finset.mem_univ j,rfl⟩))
  refine ⟨hOutput,C,hC,?_⟩
  apply (eval_boundedInternalSetEnumeratorLeftMembershipBranchWitness_iff _
    ![internalSetEnumeratorLeftMembershipBranch E X n u t,X,n,u,t,C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨N,hMem 0,0,hMem 1,b,hMem 2,S,hMem 3,G,hMem 4,rfl,rfl,rfl,
    boundedInternalSetShiftMapContainerWitness_mono_support (hSub 0) hMap,
    boundedInternalSetEnumeratorGraphWitness_mono_support hP (hSub 1) hGraph,
    boundedInternalSetMembershipBexWitness_mono_support (hSub 2) hBex⟩

theorem internalSetEnumeratorLeftMembershipBranch_complete
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V)) {X n u t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hu : IsInternalSetTerm X n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorLeftMembershipBranch E X n u t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorLeftMembershipBranch E X n u t,X,n,u,t,C]
          (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ) :=
  internalSetEnumeratorLeftMembershipBranch_complete_of_mapHF hP hX hu ht
    (internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX hk ht)

theorem internalSetEnumeratorLeftMembershipBranch_mem_cumulativeHierarchy_omega
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V)) {X n u t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hu : IsInternalSetTerm X n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorLeftMembershipBranch E X n u t ∈ cumulativeHierarchy (ω : V) :=
  (internalSetEnumeratorLeftMembershipBranch_complete hP hk hX hu ht).1

theorem exists_hf_boundedInternalSetEnumeratorLeftMembershipBranchWitness
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V)) {X n u t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hu : IsInternalSetTerm X n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetEnumeratorLeftMembershipBranch E X n u t,X,n,u,t,C]
        (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ) :=
  (internalSetEnumeratorLeftMembershipBranch_complete hP hk hX hu ht).2

theorem internalSetEnumeratorLeftMembershipBranch_eq_iff_hf_bounded_certificate
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V)) {X n u t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hu : IsInternalSetTerm X n u)
    (ht : t ∈ internalSetTerms X n ^ k) (y : V) :
    y = internalSetEnumeratorLeftMembershipBranch E X n u t ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,X,n,u,t,C] (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetEnumeratorLeftMembershipBranchWitness hP hk hX hu ht
  · rintro ⟨_C,_hC,h⟩
    exact boundedInternalSetEnumeratorLeftMembershipBranchWitness_sound hP h

end LO.FirstOrder.SetTheory
