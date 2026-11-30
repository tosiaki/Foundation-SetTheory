module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedEnumeratorConsumers
public import Foundation.FirstOrder.SetTheory.InternalSetAtomicEnumerationCertificates

@[expose] public section
namespace LO.FirstOrder.SetTheory
open scoped Classical

/- These adapters keep the existing literal Branch/Atom/NAtom matrices.
   The actual producer calls are bounded Eq/NRel bodies supplied by the
   bounded-source consumers. No full-source contract is inferred. -/
attribute [local irreducible] boundedInternalSetEnumeratorLeftMembershipBranchWitness
  boundedInternalSetEnumeratorAtomWitness boundedInternalSetEnumeratorNAtomWitness

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
variable {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

private theorem bounded_atomic_names_hf {X : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) : X ⊆ cumulativeHierarchy (ω : V) :=
  fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem bounded_atomic_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn,?_⟩
  letI := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  simpa only [zero_def] using h

theorem boundedInternalSetEnumeratorLeftMembershipBranchWitness_sound_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y X n u t C : V}
    (h : V ⊧/![y,X,n,u,t,C] (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ)) :
    y = internalSetEnumeratorLeftMembershipBranch E X n u t := by
  have hData := (eval_boundedInternalSetEnumeratorLeftMembershipBranchWitness_iff φ ![y,X,n,u,t,C]).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨N,_hN,i,_hi,b,_hb,S,_hS,G,_hG,rfl,rfl,rfl,hMap,hGraph,hBex⟩ := hData
  have hS := boundedInternalSetShiftMapContainerWitness_sound hMap
  have hG := boundedInternalSetEnumeratorGraphWitness_sound_of_boundedSource hP hGraph
  have hy := boundedInternalSetMembershipBexWitness_sound hBex
  simpa only [internalSetEnumeratorLeftMembershipBranch,hS,hG] using hy

theorem boundedInternalSetEnumeratorLeftMembershipBranchWitness_mono_support_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y X n u t C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y,X,n,u,t,C] (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ)) :
    V ⊧/![y,X,n,u,t,D] (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ) := by
  have hData := (eval_boundedInternalSetEnumeratorLeftMembershipBranchWitness_iff φ ![y,X,n,u,t,C]).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨N,hN,i,hi,b,hb,S,hS,G,hG,hNEq,h0,hbEq,hMap,hGraph,hBex⟩ := hData
  apply (eval_boundedInternalSetEnumeratorLeftMembershipBranchWitness_iff φ ![y,X,n,u,t,D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨N,hCD _ hN,i,hCD _ hi,b,hCD _ hb,S,hCD _ hS,G,hCD _ hG,hNEq,h0,hbEq,
    boundedInternalSetShiftMapContainerWitness_mono_support hCD hMap,
    boundedInternalSetEnumeratorGraphWitness_mono_support_of_boundedSource hP hCD hGraph,
    boundedInternalSetMembershipBexWitness_mono_support hCD hBex⟩

theorem internalSetEnumeratorLeftMembershipBranch_complete_of_mapHF_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {X n u t : V}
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
  have hbTerm : IsInternalSetTerm X N b := bounded_atomic_zero hu.1
  have hb : b ∈ cumulativeHierarchy (ω : V) := internalSetBvar_mem_cumulativeHierarchy_omega h0
  have hS : S ∈ cumulativeHierarchy (ω : V) :=
    internalSetShiftMap_mem_cumulativeHierarchy_omega hX hnHF htHF
  have hSTyped : S ∈ internalSetTerms X N ^ k := internalSetShiftMap_mem_function ht
  obtain ⟨hG,CG,hCG,hGraph⟩ := internalSetEnumeratorGraph_complete_of_mapHF_of_boundedSource hP hX hbTerm hSTyped hS
  have huHF := hu.mem_cumulativeHierarchy_omega_of_free_codes (bounded_atomic_names_hf hX)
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
  obtain ⟨C,hC,hMem,hSub⟩ :=
    exists_hf_pairEnumerationContainer values supports hValues hSupports
  refine ⟨hOutput,C,hC,?_⟩
  apply (eval_boundedInternalSetEnumeratorLeftMembershipBranchWitness_iff _
    ![internalSetEnumeratorLeftMembershipBranch E X n u t,X,n,u,t,C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨N,hMem 0,0,hMem 1,b,hMem 2,S,hMem 3,G,hMem 4,rfl,rfl,rfl,
    boundedInternalSetShiftMapContainerWitness_mono_support (hSub 0) hMap,
    boundedInternalSetEnumeratorGraphWitness_mono_support_of_boundedSource hP (hSub 1) hGraph,
    boundedInternalSetMembershipBexWitness_mono_support (hSub 2) hBex⟩

theorem internalSetEnumeratorLeftMembershipBranch_complete_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hk : k ∈ (ω : V)) {X n u t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hu : IsInternalSetTerm X n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorLeftMembershipBranch E X n u t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorLeftMembershipBranch E X n u t,X,n,u,t,C]
          (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ) :=
  internalSetEnumeratorLeftMembershipBranch_complete_of_mapHF_of_boundedSource hP hX hu ht
    (internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX hk ht)

theorem internalSetEnumeratorLeftMembershipBranch_mem_cumulativeHierarchy_omega_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hk : k ∈ (ω : V)) {X n u t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hu : IsInternalSetTerm X n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorLeftMembershipBranch E X n u t ∈ cumulativeHierarchy (ω : V) :=
  (internalSetEnumeratorLeftMembershipBranch_complete_of_boundedSource hP hk hX hu ht).1

theorem exists_hf_boundedInternalSetEnumeratorLeftMembershipBranchWitness_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hk : k ∈ (ω : V)) {X n u t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hu : IsInternalSetTerm X n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetEnumeratorLeftMembershipBranch E X n u t,X,n,u,t,C]
        (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ) :=
  (internalSetEnumeratorLeftMembershipBranch_complete_of_boundedSource hP hk hX hu ht).2

theorem internalSetEnumeratorLeftMembershipBranch_eq_iff_hf_bounded_certificate_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hk : k ∈ (ω : V)) {X n u t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hu : IsInternalSetTerm X n u)
    (ht : t ∈ internalSetTerms X n ^ k) (y : V) :
    y = internalSetEnumeratorLeftMembershipBranch E X n u t ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,X,n,u,t,C] (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetEnumeratorLeftMembershipBranchWitness_of_boundedSource hP hk hX hu ht
  · rintro ⟨_C,_hC,h⟩
    exact boundedInternalSetEnumeratorLeftMembershipBranchWitness_sound_of_boundedSource hP h

theorem boundedInternalSetEnumeratorAtomWitness_sound_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y s X n r z u t C : V}
    (h : V ⊧/![y,s,X,n,r,z,u,t,C] (boundedInternalSetEnumeratorAtomWitness φ)) :
    y = internalSetEnumeratorAtom E s X n r z u t := by
  have hData := (eval_boundedInternalSetEnumeratorAtomWitness_iff φ ![y,s,X,n,r,z,u,t,C]).mp h
  dsimp only [Matrix.cons_val] at hData
  by_cases hz : z = internalSetFvar s <;> by_cases hu : u = internalSetFvar s <;>
    by_cases hr : r = (0 : V)
  all_goals simp only [hz,hu,hr,ite_true,ite_false] at hData
  · simpa only [internalSetEnumeratorAtom,if_pos hz,if_pos hu,if_pos hr] using hData
  · simpa only [internalSetEnumeratorAtom,if_pos hz,if_pos hu,if_neg hr] using hData
  · simpa only [internalSetEnumeratorAtom,if_pos hz,if_neg hu,if_pos hr] using
      boundedInternalSetEnumeratorGraphWitness_sound_of_boundedSource hP hData
  · simpa only [internalSetEnumeratorAtom,if_pos hz,if_neg hu,if_neg hr,
      internalSetEnumeratorLeftMembershipBranch] using
      boundedInternalSetEnumeratorLeftMembershipBranchWitness_sound_of_boundedSource hP hData
  · simpa only [internalSetEnumeratorAtom,if_neg hz,if_pos hu,if_pos hr] using
      boundedInternalSetEnumeratorGraphWitness_sound_of_boundedSource hP hData
  · simpa only [internalSetEnumeratorAtom,if_neg hz,if_pos hu,if_neg hr] using
      boundedInternalSetEnumeratorMemWitness_sound_of_boundedSource hP hData
  · simpa only [internalSetEnumeratorAtom,if_neg hz,if_neg hu,hr] using hData
  · simpa only [internalSetEnumeratorAtom,if_neg hz,if_neg hu] using hData

theorem boundedInternalSetEnumeratorAtomWitness_mono_support_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y s X n r z u t C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![y,s,X,n,r,z,u,t,C] (boundedInternalSetEnumeratorAtomWitness φ)) :
    V ⊧/![y,s,X,n,r,z,u,t,D] (boundedInternalSetEnumeratorAtomWitness φ) := by
  have hData := (eval_boundedInternalSetEnumeratorAtomWitness_iff φ ![y,s,X,n,r,z,u,t,C]).mp h
  dsimp only [Matrix.cons_val] at hData
  apply (eval_boundedInternalSetEnumeratorAtomWitness_iff φ ![y,s,X,n,r,z,u,t,D]).mpr
  dsimp only [Matrix.cons_val]
  by_cases hz : z = internalSetFvar s <;> by_cases hu : u = internalSetFvar s <;>
    by_cases hr : r = (0 : V)
  all_goals simp only [hz,hu,hr,ite_true,ite_false] at hData ⊢
  · exact hData
  · exact hData
  · exact boundedInternalSetEnumeratorGraphWitness_mono_support_of_boundedSource hP hCD hData
  · exact boundedInternalSetEnumeratorLeftMembershipBranchWitness_mono_support_of_boundedSource hP hCD hData
  · exact boundedInternalSetEnumeratorGraphWitness_mono_support_of_boundedSource hP hCD hData
  · exact boundedInternalSetEnumeratorMemWitness_mono_support_of_boundedSource hP hCD hData
  · exact hData
  · exact hData

theorem internalSetEnumeratorAtom_complete_of_mapHF_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {s X n r z u t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hrHF : r ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm (insert s X) n z) (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetEnumeratorAtom E s X n r z u t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorAtom E s X n r z u t,s,X,n,r,z,u,t,C]
          (boundedInternalSetEnumeratorAtomWitness φ) := by
  by_cases hzS : z = internalSetFvar s
  · by_cases huS : u = internalSetFvar s
    · by_cases hr0 : r = (0 : V)
      · have hOut : internalSetEnumeratorAtom E s X n r z u t = internalSetVerum := by
          simp only [internalSetEnumeratorAtom,if_pos hzS,if_pos huS,if_pos hr0]
        refine ⟨hOut.symm ▸ internalSetVerum_mem_cumulativeHierarchy_omega,
          ∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,?_⟩
        rw [hOut]
        apply (eval_boundedInternalSetEnumeratorAtomWitness_iff φ _).mpr
        dsimp only [Matrix.cons_val]
        simp only [if_pos hzS,if_pos huS,if_pos hr0]
      · have hOut : internalSetEnumeratorAtom E s X n r z u t = internalSetFalsum := by
          simp only [internalSetEnumeratorAtom,if_pos hzS,if_pos huS,if_neg hr0]
        refine ⟨hOut.symm ▸ internalSetFalsum_mem_cumulativeHierarchy_omega,
          ∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,?_⟩
        rw [hOut]
        apply (eval_boundedInternalSetEnumeratorAtomWitness_iff φ _).mpr
        dsimp only [Matrix.cons_val]
        simp only [if_pos hzS,if_pos huS,if_neg hr0]
    · have hu' := internalSetTerm_without_free_hole hu huS
      by_cases hr0 : r = (0 : V)
      · have hOut : internalSetEnumeratorAtom E s X n r z u t = internalSetEnumeratorGraph E X n u t := by
          simp only [internalSetEnumeratorAtom,if_pos hzS,if_neg huS,if_pos hr0]
        obtain ⟨hy,C,hC,hLeaf⟩ := internalSetEnumeratorGraph_complete_of_mapHF_of_boundedSource hP hX hu' ht htHF
        refine ⟨hOut.symm ▸ hy,C,hC,?_⟩
        rw [hOut]
        apply (eval_boundedInternalSetEnumeratorAtomWitness_iff φ _).mpr
        dsimp only [Matrix.cons_val]
        simpa only [if_pos hzS,if_neg huS,if_pos hr0] using hLeaf
      · have hOut : internalSetEnumeratorAtom E s X n r z u t =
            internalSetEnumeratorLeftMembershipBranch E X n u t := by
          simp only [internalSetEnumeratorAtom,if_pos hzS,if_neg huS,if_neg hr0,
            internalSetEnumeratorLeftMembershipBranch]
        obtain ⟨hy,C,hC,hLeaf⟩ := internalSetEnumeratorLeftMembershipBranch_complete_of_mapHF_of_boundedSource hP hX hu' ht htHF
        refine ⟨hOut.symm ▸ hy,C,hC,?_⟩
        rw [hOut]
        apply (eval_boundedInternalSetEnumeratorAtomWitness_iff φ _).mpr
        dsimp only [Matrix.cons_val]
        simpa only [if_pos hzS,if_neg huS,if_neg hr0] using hLeaf
  · have hz' := internalSetTerm_without_free_hole hz hzS
    by_cases huS : u = internalSetFvar s
    · by_cases hr0 : r = (0 : V)
      · have hOut : internalSetEnumeratorAtom E s X n r z u t = internalSetEnumeratorGraph E X n z t := by
          simp only [internalSetEnumeratorAtom,if_neg hzS,if_pos huS,if_pos hr0]
        obtain ⟨hy,C,hC,hLeaf⟩ := internalSetEnumeratorGraph_complete_of_mapHF_of_boundedSource hP hX hz' ht htHF
        refine ⟨hOut.symm ▸ hy,C,hC,?_⟩
        rw [hOut]
        apply (eval_boundedInternalSetEnumeratorAtomWitness_iff φ _).mpr
        dsimp only [Matrix.cons_val]
        simpa only [if_neg hzS,if_pos huS,if_pos hr0] using hLeaf
      · have hOut : internalSetEnumeratorAtom E s X n r z u t = internalSetEnumeratorMem E X n z t := by
          simp only [internalSetEnumeratorAtom,if_neg hzS,if_pos huS,if_neg hr0]
        obtain ⟨hy,C,hC,hLeaf⟩ := internalSetEnumeratorMem_complete_of_boundedSource hP hX hz' ht htHF
        refine ⟨hOut.symm ▸ hy,C,hC,?_⟩
        rw [hOut]
        apply (eval_boundedInternalSetEnumeratorAtomWitness_iff φ _).mpr
        dsimp only [Matrix.cons_val]
        simpa only [if_neg hzS,if_pos huS,if_neg hr0] using hLeaf
    · have hu' := internalSetTerm_without_free_hole hu huS
      have hOut : internalSetEnumeratorAtom E s X n r z u t = internalSetRel r z u := by
        simp only [internalSetEnumeratorAtom,if_neg hzS,if_neg huS]
      have hHF := internalSetRel_mem_cumulativeHierarchy_omega hrHF
        (hz'.mem_cumulativeHierarchy_omega_of_free_codes (bounded_atomic_names_hf hX))
        (hu'.mem_cumulativeHierarchy_omega_of_free_codes (bounded_atomic_names_hf hX))
      refine ⟨hOut.symm ▸ hHF,∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,?_⟩
      rw [hOut]
      apply (eval_boundedInternalSetEnumeratorAtomWitness_iff φ _).mpr
      dsimp only [Matrix.cons_val]
      simp only [if_neg hzS,if_neg huS]

theorem internalSetEnumeratorAtom_complete_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hk : k ∈ (ω : V))
    {s X n r z u t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hrHF : r ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm (insert s X) n z) (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorAtom E s X n r z u t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorAtom E s X n r z u t,s,X,n,r,z,u,t,C]
          (boundedInternalSetEnumeratorAtomWitness φ) :=
  internalSetEnumeratorAtom_complete_of_mapHF_of_boundedSource hP hX hrHF hz hu ht
    (internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX hk ht)

theorem internalSetEnumeratorAtom_mem_cumulativeHierarchy_omega_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hk : k ∈ (ω : V))
    {s X n r z u t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hrHF : r ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm (insert s X) n z) (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorAtom E s X n r z u t ∈ cumulativeHierarchy (ω : V) :=
  (internalSetEnumeratorAtom_complete_of_boundedSource hP hk hX hrHF hz hu ht).1

theorem exists_hf_boundedInternalSetEnumeratorAtomWitness_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hk : k ∈ (ω : V))
    {s X n r z u t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hrHF : r ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm (insert s X) n z) (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetEnumeratorAtom E s X n r z u t,s,X,n,r,z,u,t,C]
        (boundedInternalSetEnumeratorAtomWitness φ) :=
  (internalSetEnumeratorAtom_complete_of_boundedSource hP hk hX hrHF hz hu ht).2

theorem internalSetEnumeratorAtom_eq_iff_hf_bounded_certificate_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hk : k ∈ (ω : V))
    {s X n r z u t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hrHF : r ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm (insert s X) n z) (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) (y : V) :
    y = internalSetEnumeratorAtom E s X n r z u t ↔ ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y,s,X,n,r,z,u,t,C] (boundedInternalSetEnumeratorAtomWitness φ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetEnumeratorAtomWitness_of_boundedSource hP hk hX hrHF hz hu ht
  · rintro ⟨_C,_hC,h⟩
    exact boundedInternalSetEnumeratorAtomWitness_sound_of_boundedSource hP h

theorem boundedInternalSetEnumeratorAtomWitness_output_bounded_of_boundedSource {F : V → V}
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hE : IsInternalSetDeterministicEnumerator k F E)
    {y s X n r z u t C : V}
    (h : V ⊧/![y,s,X,n,r,z,u,t,C] (boundedInternalSetEnumeratorAtomWitness φ))
    (hr : r ∈ (2 : V)) (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u) (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalBoundedFormula X n y := by
  rw [boundedInternalSetEnumeratorAtomWitness_sound_of_boundedSource hP h]
  exact hE.atom_bounded hr hz hu ht

theorem boundedInternalSetEnumeratorAtomWitness_eliminates_of_boundedSource {F : V → V}
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hE : IsInternalSetDeterministicEnumerator k F E)
    {y s X n r z u t C : V}
    (h : V ⊧/![y,s,X,n,r,z,u,t,C] (boundedInternalSetEnumeratorAtomWitness φ))
    (hr : r ∈ (2 : V)) (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u) (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalSetOperationElimination F s X n t (internalSetRel r z u) y := by
  rw [boundedInternalSetEnumeratorAtomWitness_sound_of_boundedSource hP h]
  exact hE.atom_eliminates hr hz hu ht

theorem boundedInternalSetEnumeratorNAtomWitness_sound_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y s X n r z u t C : V}
    (h : V ⊧/![y,s,X,n,r,z,u,t,C] (boundedInternalSetEnumeratorNAtomWitness φ)) :
    y = internalSetEnumeratorNAtom E s X n r z u t := by
  have hData := (eval_boundedInternalSetEnumeratorNAtomWitness_iff φ ![y,s,X,n,r,z,u,t,C]).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨a,_ha,hA,hN⟩ := hData
  have ha := boundedInternalSetEnumeratorAtomWitness_sound_of_boundedSource hP hA
  have hy := (boundedInternalSetNegContainerWitness_sound hN).2
  simpa only [internalSetEnumeratorNAtom,ha] using hy

theorem boundedInternalSetEnumeratorNAtomWitness_mono_support_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y s X n r z u t C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![y,s,X,n,r,z,u,t,C] (boundedInternalSetEnumeratorNAtomWitness φ)) :
    V ⊧/![y,s,X,n,r,z,u,t,D] (boundedInternalSetEnumeratorNAtomWitness φ) := by
  have hData := (eval_boundedInternalSetEnumeratorNAtomWitness_iff φ ![y,s,X,n,r,z,u,t,C]).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨a,ha,hA,hN⟩ := hData
  apply (eval_boundedInternalSetEnumeratorNAtomWitness_iff φ ![y,s,X,n,r,z,u,t,D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨a,hCD _ ha,boundedInternalSetEnumeratorAtomWitness_mono_support_of_boundedSource hP hCD hA,
    boundedInternalSetNegContainerWitness_mono_support hCD hN⟩

theorem internalSetEnumeratorNAtom_complete_of_mapHF_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {s X n r z u t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hrHF : r ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm (insert s X) n z) (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetEnumeratorNAtom E s X n r z u t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorNAtom E s X n r z u t,s,X,n,r,z,u,t,C]
          (boundedInternalSetEnumeratorNAtomWitness φ) := by
  let a := internalSetEnumeratorAtom E s X n r z u t
  obtain ⟨ha,CA,hCA,hA⟩ := internalSetEnumeratorAtom_complete_of_mapHF_of_boundedSource hP hX hrHF hz hu ht htHF
  have hy : internalSetEnumeratorNAtom E s X n r z u t ∈ cumulativeHierarchy (ω : V) :=
    internalSetNeg_mem_cumulativeHierarchy_omega ha
  obtain ⟨CN,hCN,hN⟩ := exists_hf_boundedInternalSetNegContainerWitness ha
  let values : Fin 1 → V := ![a]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨ha,fun i ↦ Fin.elim0 i⟩
  let supports : Fin 2 → V := ![CA,CN]
  have hSupports : ∀ i, supports i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hCA,hCN,fun i ↦ Fin.elim0 i⟩
  obtain ⟨C,hC,hMem,hSub⟩ :=
    exists_hf_pairEnumerationContainer values supports hValues hSupports
  refine ⟨hy,C,hC,?_⟩
  apply (eval_boundedInternalSetEnumeratorNAtomWitness_iff φ
    ![internalSetEnumeratorNAtom E s X n r z u t,s,X,n,r,z,u,t,C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨a,hMem 0,boundedInternalSetEnumeratorAtomWitness_mono_support_of_boundedSource hP (hSub 0) hA,
    boundedInternalSetNegContainerWitness_mono_support (hSub 1) hN⟩

theorem internalSetEnumeratorNAtom_complete_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hk : k ∈ (ω : V))
    {s X n r z u t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hrHF : r ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm (insert s X) n z) (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorNAtom E s X n r z u t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorNAtom E s X n r z u t,s,X,n,r,z,u,t,C]
          (boundedInternalSetEnumeratorNAtomWitness φ) :=
  internalSetEnumeratorNAtom_complete_of_mapHF_of_boundedSource hP hX hrHF hz hu ht
    (internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX hk ht)

theorem internalSetEnumeratorNAtom_mem_cumulativeHierarchy_omega_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hk : k ∈ (ω : V))
    {s X n r z u t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hrHF : r ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm (insert s X) n z) (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorNAtom E s X n r z u t ∈ cumulativeHierarchy (ω : V) :=
  (internalSetEnumeratorNAtom_complete_of_boundedSource hP hk hX hrHF hz hu ht).1

theorem exists_hf_boundedInternalSetEnumeratorNAtomWitness_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hk : k ∈ (ω : V))
    {s X n r z u t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hrHF : r ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm (insert s X) n z) (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetEnumeratorNAtom E s X n r z u t,s,X,n,r,z,u,t,C]
        (boundedInternalSetEnumeratorNAtomWitness φ) :=
  (internalSetEnumeratorNAtom_complete_of_boundedSource hP hk hX hrHF hz hu ht).2

theorem internalSetEnumeratorNAtom_eq_iff_hf_bounded_certificate_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hk : k ∈ (ω : V))
    {s X n r z u t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hrHF : r ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm (insert s X) n z) (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) (y : V) :
    y = internalSetEnumeratorNAtom E s X n r z u t ↔ ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y,s,X,n,r,z,u,t,C] (boundedInternalSetEnumeratorNAtomWitness φ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetEnumeratorNAtomWitness_of_boundedSource hP hk hX hrHF hz hu ht
  · rintro ⟨_C,_hC,h⟩
    exact boundedInternalSetEnumeratorNAtomWitness_sound_of_boundedSource hP h

theorem boundedInternalSetEnumeratorNAtomWitness_output_bounded_of_boundedSource {F : V → V}
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hE : IsInternalSetDeterministicEnumerator k F E)
    {y s X n r z u t C : V}
    (h : V ⊧/![y,s,X,n,r,z,u,t,C] (boundedInternalSetEnumeratorNAtomWitness φ))
    (hr : r ∈ (2 : V)) (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u) (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalBoundedFormula X n y := by
  rw [boundedInternalSetEnumeratorNAtomWitness_sound_of_boundedSource hP h]
  exact hE.natom_bounded hr hz hu ht

theorem boundedInternalSetEnumeratorNAtomWitness_eliminates_of_boundedSource {F : V → V}
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hE : IsInternalSetDeterministicEnumerator k F E)
    {y s X n r z u t C : V}
    (h : V ⊧/![y,s,X,n,r,z,u,t,C] (boundedInternalSetEnumeratorNAtomWitness φ))
    (hr : r ∈ (2 : V)) (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u) (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalSetOperationElimination F s X n t (internalSetNRel r z u) y := by
  rw [boundedInternalSetEnumeratorNAtomWitness_sound_of_boundedSource hP h]
  exact hE.natom_eliminates hr hz hu ht

end LO.FirstOrder.SetTheory
