module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedCaseCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetAtomicEnumerationBranchCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetDeterministicAtomicElimination
public import Foundation.FirstOrder.SetTheory.InternalSetNegationContainerBounded
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory
open scoped Classical

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A term over an added free name already belongs to the original
term carrier unless it is exactly that distinguished free variable. -/
theorem internalSetTerm_without_free_hole {X s n z : V}
    (hz : IsInternalSetTerm (insert s X) n z) (hs : z ≠ internalSetFvar s) :
    IsInternalSetTerm X n z := by
  refine ⟨hz.1,?_⟩
  rcases hz.2 with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · exact Or.inl ⟨i,hi,rfl⟩
  · rcases (show i = s ∨ i ∈ X from by simpa using hi) with rfl | hi
    · exact (hs rfl).elim
    · exact Or.inr ⟨i,hi,rfl⟩

/-- Literal positive-atom production in order y,s,X,n,r,z,u,t,C.
The intrinsic hole tests do not store the erased hole code in C.
The relation test is exactly r=0, with its full nonzero fallback. -/
def boundedInternalSetEnumeratorAtomWitness (φ : Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 9 :=
  boundedSetSyntaxProductionCase (boundedTaggedKPairGraph 1 #5 #1)
    (boundedSetSyntaxProductionCase (boundedTaggedKPairGraph 1 #6 #1)
      (boundedSetSyntaxProductionCase (boundedNumeralGraph 0 #4)
        (boundedInternalSetVerumGraph #0) (boundedInternalSetFalsumGraph #0))
      (boundedSetSyntaxProductionCase (boundedNumeralGraph 0 #4)
        ((boundedInternalSetEnumeratorGraphWitness φ).subst ![#0,#2,#3,#6,#7,#8])
        ((boundedInternalSetEnumeratorLeftMembershipBranchWitness φ).subst ![#0,#2,#3,#6,#7,#8])))
    (boundedSetSyntaxProductionCase (boundedTaggedKPairGraph 1 #6 #1)
      (boundedSetSyntaxProductionCase (boundedNumeralGraph 0 #4)
        ((boundedInternalSetEnumeratorGraphWitness φ).subst ![#0,#2,#3,#5,#7,#8])
        ((boundedInternalSetEnumeratorMemWitness φ).subst ![#0,#2,#3,#5,#7,#8]))
      (boundedInternalSetRelGraph #0 #4 #5 #6))

theorem boundedInternalSetEnumeratorAtomWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetEnumeratorAtomWitness φ) :=
  boundedSetSyntaxProductionCase_membershipBounded (boundedTaggedKPairGraph_membershipBounded _ _ _)
    (boundedSetSyntaxProductionCase_membershipBounded (boundedTaggedKPairGraph_membershipBounded _ _ _)
      (boundedSetSyntaxProductionCase_membershipBounded (boundedNumeralGraph_membershipBounded _ _)
        (boundedInternalSetVerumGraph_membershipBounded _) (boundedInternalSetFalsumGraph_membershipBounded _))
      (boundedSetSyntaxProductionCase_membershipBounded (boundedNumeralGraph_membershipBounded _ _)
        ((boundedInternalSetEnumeratorGraphWitness_membershipBounded hφ).subst _)
        ((boundedInternalSetEnumeratorLeftMembershipBranchWitness_membershipBounded hφ).subst _)))
    (boundedSetSyntaxProductionCase_membershipBounded (boundedTaggedKPairGraph_membershipBounded _ _ _)
      (boundedSetSyntaxProductionCase_membershipBounded (boundedNumeralGraph_membershipBounded _ _)
        ((boundedInternalSetEnumeratorGraphWitness_membershipBounded hφ).subst _)
        ((boundedInternalSetEnumeratorMemWitness_membershipBounded hφ).subst _))
      (boundedInternalSetRelGraph_membershipBounded _ _ _ _))

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem atomic_leaf_u (ψ : Semisentence ℒₛₑₜ 6) (e : Fin 9 → V) :
    V ⊧/e (ψ.subst ![#0,#2,#3,#6,#7,#8]) ↔
      V ⊧/![e 0,e 2,e 3,e 6,e 7,e 8] ψ := by
  rw [Semiformula.eval_substs]
  have hEnv : (fun i ↦ (![#0,#2,#3,#6,#7,#8] i :
      Semiterm ℒₛₑₜ Empty 9).valm V e Empty.elim) = ![e 0,e 2,e 3,e 6,e 7,e 8] := by
    funext i
    fin_cases i <;> rfl
  rw [hEnv]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem atomic_leaf_z (ψ : Semisentence ℒₛₑₜ 6) (e : Fin 9 → V) :
    V ⊧/e (ψ.subst ![#0,#2,#3,#5,#7,#8]) ↔
      V ⊧/![e 0,e 2,e 3,e 5,e 7,e 8] ψ := by
  rw [Semiformula.eval_substs]
  have hEnv : (fun i ↦ (![#0,#2,#3,#5,#7,#8] i :
      Semiterm ℒₛₑₜ Empty 9).valm V e Empty.elim) = ![e 0,e 2,e 3,e 5,e 7,e 8] := by
    funext i
    fin_cases i <;> rfl
  rw [hEnv]

theorem eval_boundedInternalSetEnumeratorAtomWitness_iff
    (φ : Semisentence ℒₛₑₜ 6) (e : Fin 9 → V) :
    V ⊧/e (boundedInternalSetEnumeratorAtomWitness φ) ↔
      if e 5 = internalSetFvar (e 1) then
        if e 6 = internalSetFvar (e 1) then
          if e 4 = (0 : V) then e 0 = internalSetVerum else e 0 = internalSetFalsum
        else if e 4 = (0 : V) then
          V ⊧/![e 0,e 2,e 3,e 6,e 7,e 8] (boundedInternalSetEnumeratorGraphWitness φ)
        else V ⊧/![e 0,e 2,e 3,e 6,e 7,e 8]
          (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ)
      else if e 6 = internalSetFvar (e 1) then
        if e 4 = (0 : V) then
          V ⊧/![e 0,e 2,e 3,e 5,e 7,e 8] (boundedInternalSetEnumeratorGraphWitness φ)
        else V ⊧/![e 0,e 2,e 3,e 5,e 7,e 8] (boundedInternalSetEnumeratorMemWitness φ)
      else e 0 = internalSetRel (e 4) (e 5) (e 6) := by
  simp only [boundedInternalSetEnumeratorAtomWitness,eval_boundedSetSyntaxProductionCase_if,
    eval_boundedTaggedKPairGraph_iff,eval_boundedNumeralGraph_iff,
    eval_boundedInternalSetVerumGraph_iff,eval_boundedInternalSetFalsumGraph_iff,
    eval_boundedInternalSetRelGraph_iff,Semiterm.val_bvar,internalSetFvar,
    cast_one_def,cast_zero_def,atomic_leaf_u,atomic_leaf_z]

attribute [local irreducible] boundedInternalSetEnumeratorAtomWitness

variable [V ⊧ₘ* 𝗭𝗙]
variable {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

theorem boundedInternalSetEnumeratorAtomWitness_sound
    (hP : IsInternalSetEnumeratorProduction k E φ) {y s X n r z u t C : V}
    (h : V ⊧/![y,s,X,n,r,z,u,t,C] (boundedInternalSetEnumeratorAtomWitness φ)) :
    y = internalSetEnumeratorAtom E s X n r z u t := by
  have hData := (eval_boundedInternalSetEnumeratorAtomWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  by_cases hz : z = internalSetFvar s <;> by_cases hu : u = internalSetFvar s <;>
    by_cases hr : r = (0 : V)
  all_goals simp only [hz,hu,hr,ite_true,ite_false] at hData
  · simpa only [internalSetEnumeratorAtom,if_pos hz,if_pos hu,if_pos hr] using hData
  · simpa only [internalSetEnumeratorAtom,if_pos hz,if_pos hu,if_neg hr] using hData
  · simpa only [internalSetEnumeratorAtom,if_pos hz,if_neg hu,if_pos hr] using
      boundedInternalSetEnumeratorGraphWitness_sound hP hData
  · simpa only [internalSetEnumeratorAtom,if_pos hz,if_neg hu,if_neg hr,
      internalSetEnumeratorLeftMembershipBranch] using
      boundedInternalSetEnumeratorLeftMembershipBranchWitness_sound hP hData
  · simpa only [internalSetEnumeratorAtom,if_neg hz,if_pos hu,if_pos hr] using
      boundedInternalSetEnumeratorGraphWitness_sound hP hData
  · simpa only [internalSetEnumeratorAtom,if_neg hz,if_pos hu,if_neg hr] using
      boundedInternalSetEnumeratorMemWitness_sound hP hData
  · simpa only [internalSetEnumeratorAtom,if_neg hz,if_neg hu,hr] using hData
  · simpa only [internalSetEnumeratorAtom,if_neg hz,if_neg hu] using hData

theorem boundedInternalSetEnumeratorAtomWitness_mono_support
    (hP : IsInternalSetEnumeratorProduction k E φ) {y s X n r z u t C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![y,s,X,n,r,z,u,t,C] (boundedInternalSetEnumeratorAtomWitness φ)) :
    V ⊧/![y,s,X,n,r,z,u,t,D] (boundedInternalSetEnumeratorAtomWitness φ) := by
  have hData := (eval_boundedInternalSetEnumeratorAtomWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  apply (eval_boundedInternalSetEnumeratorAtomWitness_iff φ ![y,s,X,n,r,z,u,t,D]).mpr
  dsimp only [Matrix.cons_val]
  by_cases hz : z = internalSetFvar s <;> by_cases hu : u = internalSetFvar s <;>
    by_cases hr : r = (0 : V)
  all_goals simp only [hz,hu,hr,ite_true,ite_false] at hData ⊢
  · exact hData
  · exact hData
  · exact boundedInternalSetEnumeratorGraphWitness_mono_support hP hCD hData
  · exact boundedInternalSetEnumeratorLeftMembershipBranchWitness_mono_support hP hCD hData
  · exact boundedInternalSetEnumeratorGraphWitness_mono_support hP hCD hData
  · exact boundedInternalSetEnumeratorMemWitness_mono_support hP hCD hData
  · exact hData
  · exact hData

private theorem atomic_names_hf {X : V} (hX : X ∈ cumulativeHierarchy (ω : V)) :
    X ⊆ cumulativeHierarchy (ω : V) :=
  fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx

/-- General guarded completeness needs actual mapHF, not a chosen
external enumeration of its native domain. No HF bound on s is assumed.
Relation tags may be malformed; rHF is enough for the unchanged raw program. -/
theorem internalSetEnumeratorAtom_complete_of_mapHF
    (hP : IsInternalSetEnumeratorProduction k E φ) {s X n r z u t : V}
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
        obtain ⟨hy,C,hC,hLeaf⟩ := internalSetEnumeratorGraph_complete_of_mapHF hP hX hu' ht htHF
        refine ⟨hOut.symm ▸ hy,C,hC,?_⟩
        rw [hOut]
        apply (eval_boundedInternalSetEnumeratorAtomWitness_iff φ _).mpr
        dsimp only [Matrix.cons_val]
        simpa only [if_pos hzS,if_neg huS,if_pos hr0] using hLeaf
      · have hOut : internalSetEnumeratorAtom E s X n r z u t =
            internalSetEnumeratorLeftMembershipBranch E X n u t := by
          simp only [internalSetEnumeratorAtom,if_pos hzS,if_neg huS,if_neg hr0,
            internalSetEnumeratorLeftMembershipBranch]
        obtain ⟨hy,C,hC,hLeaf⟩ := internalSetEnumeratorLeftMembershipBranch_complete_of_mapHF hP hX hu' ht htHF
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
        obtain ⟨hy,C,hC,hLeaf⟩ := internalSetEnumeratorGraph_complete_of_mapHF hP hX hz' ht htHF
        refine ⟨hOut.symm ▸ hy,C,hC,?_⟩
        rw [hOut]
        apply (eval_boundedInternalSetEnumeratorAtomWitness_iff φ _).mpr
        dsimp only [Matrix.cons_val]
        simpa only [if_neg hzS,if_pos huS,if_pos hr0] using hLeaf
      · have hOut : internalSetEnumeratorAtom E s X n r z u t = internalSetEnumeratorMem E X n z t := by
          simp only [internalSetEnumeratorAtom,if_neg hzS,if_pos huS,if_neg hr0]
        obtain ⟨hy,C,hC,hLeaf⟩ := internalSetEnumeratorMem_complete hP hX hz' ht
        refine ⟨hOut.symm ▸ hy,C,hC,?_⟩
        rw [hOut]
        apply (eval_boundedInternalSetEnumeratorAtomWitness_iff φ _).mpr
        dsimp only [Matrix.cons_val]
        simpa only [if_neg hzS,if_pos huS,if_neg hr0] using hLeaf
    · have hu' := internalSetTerm_without_free_hole hu huS
      have hOut : internalSetEnumeratorAtom E s X n r z u t = internalSetRel r z u := by
        simp only [internalSetEnumeratorAtom,if_neg hzS,if_neg huS]
      have hHF := internalSetRel_mem_cumulativeHierarchy_omega hrHF
        (hz'.mem_cumulativeHierarchy_omega_of_free_codes (atomic_names_hf hX))
        (hu'.mem_cumulativeHierarchy_omega_of_free_codes (atomic_names_hf hX))
      refine ⟨hOut.symm ▸ hHF,∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,?_⟩
      rw [hOut]
      apply (eval_boundedInternalSetEnumeratorAtomWitness_iff φ _).mpr
      dsimp only [Matrix.cons_val]
      simp only [if_neg hzS,if_neg huS]

theorem internalSetEnumeratorAtom_complete
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V))
    {s X n r z u t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hrHF : r ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm (insert s X) n z) (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorAtom E s X n r z u t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorAtom E s X n r z u t,s,X,n,r,z,u,t,C]
          (boundedInternalSetEnumeratorAtomWitness φ) :=
  internalSetEnumeratorAtom_complete_of_mapHF hP hX hrHF hz hu ht
    (internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX hk ht)

theorem internalSetEnumeratorAtom_mem_cumulativeHierarchy_omega
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V))
    {s X n r z u t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hrHF : r ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm (insert s X) n z) (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorAtom E s X n r z u t ∈ cumulativeHierarchy (ω : V) :=
  (internalSetEnumeratorAtom_complete hP hk hX hrHF hz hu ht).1

theorem exists_hf_boundedInternalSetEnumeratorAtomWitness
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V))
    {s X n r z u t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hrHF : r ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm (insert s X) n z) (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetEnumeratorAtom E s X n r z u t,s,X,n,r,z,u,t,C]
        (boundedInternalSetEnumeratorAtomWitness φ) :=
  (internalSetEnumeratorAtom_complete hP hk hX hrHF hz hu ht).2

theorem internalSetEnumeratorAtom_eq_iff_hf_bounded_certificate
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V))
    {s X n r z u t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hrHF : r ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm (insert s X) n z) (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) (y : V) :
    y = internalSetEnumeratorAtom E s X n r z u t ↔ ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y,s,X,n,r,z,u,t,C] (boundedInternalSetEnumeratorAtomWitness φ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetEnumeratorAtomWitness hP hk hX hrHF hz hu ht
  · rintro ⟨_C,_hC,h⟩
    exact boundedInternalSetEnumeratorAtomWitness_sound hP h

theorem boundedInternalSetEnumeratorAtomWitness_output_bounded {F : V → V}
    (hP : IsInternalSetEnumeratorProduction k E φ) (hE : IsInternalSetDeterministicEnumerator k F E)
    {y s X n r z u t C : V}
    (h : V ⊧/![y,s,X,n,r,z,u,t,C] (boundedInternalSetEnumeratorAtomWitness φ))
    (hr : r ∈ (2 : V)) (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u) (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalBoundedFormula X n y := by
  rw [boundedInternalSetEnumeratorAtomWitness_sound hP h]
  exact hE.atom_bounded hr hz hu ht

theorem boundedInternalSetEnumeratorAtomWitness_eliminates {F : V → V}
    (hP : IsInternalSetEnumeratorProduction k E φ) (hE : IsInternalSetDeterministicEnumerator k F E)
    {y s X n r z u t C : V}
    (h : V ⊧/![y,s,X,n,r,z,u,t,C] (boundedInternalSetEnumeratorAtomWitness φ))
    (hr : r ∈ (2 : V)) (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u) (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalSetOperationElimination F s X n t (internalSetRel r z u) y := by
  rw [boundedInternalSetEnumeratorAtomWitness_sound hP h]
  exact hE.atom_eliminates hr hz hu ht

/-- Negative atom production is the literal positive production followed
by the existing total native negation checker, in the same nine slots. -/
def boundedInternalSetEnumeratorNAtomWitness (ψ : Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 9 :=
  membershipBex #8
    ((boundedInternalSetEnumeratorAtomWitness ψ).subst ![#0,#2,#3,#4,#5,#6,#7,#8,#9] ⋏
      boundedInternalSetNegContainerWitness.subst ![#1,#0,#9])

theorem boundedInternalSetEnumeratorNAtomWitness_membershipBounded
    {ψ : Semisentence ℒₛₑₜ 6} (hψ : IsMembershipBounded ψ) :
    IsMembershipBounded (boundedInternalSetEnumeratorNAtomWitness ψ) :=
  .bex #8 (.and ((boundedInternalSetEnumeratorAtomWitness_membershipBounded hψ).subst _)
    (boundedInternalSetNegContainerWitness_membershipBounded.subst _))

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalSetEnumeratorNAtomWitness_iff
    (ψ : Semisentence ℒₛₑₜ 6) (e : Fin 9 → V) :
    V ⊧/e (boundedInternalSetEnumeratorNAtomWitness ψ) ↔
      ∃ a ∈ e 8,
        (V ⊧/![a,e 1,e 2,e 3,e 4,e 5,e 6,e 7,e 8]
          (boundedInternalSetEnumeratorAtomWitness ψ)) ∧
        (V ⊧/![e 0,a,e 8] boundedInternalSetNegContainerWitness) := by
  have hAtom (ρ : Fin 10 → V) :
      V ⊧/ρ ((boundedInternalSetEnumeratorAtomWitness ψ).subst ![#0,#2,#3,#4,#5,#6,#7,#8,#9]) ↔
        V ⊧/![ρ 0,ρ 2,ρ 3,ρ 4,ρ 5,ρ 6,ρ 7,ρ 8,ρ 9]
          (boundedInternalSetEnumeratorAtomWitness ψ) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#0,#2,#3,#4,#5,#6,#7,#8,#9] i :
        Semiterm ℒₛₑₜ Empty 10).valm V ρ Empty.elim) =
        ![ρ 0,ρ 2,ρ 3,ρ 4,ρ 5,ρ 6,ρ 7,ρ 8,ρ 9] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hNeg (ρ : Fin 10 → V) :
      V ⊧/ρ (boundedInternalSetNegContainerWitness.subst ![#1,#0,#9]) ↔
        V ⊧/![ρ 1,ρ 0,ρ 9] boundedInternalSetNegContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#1,#0,#9] i : Semiterm ℒₛₑₜ Empty 10).valm V ρ Empty.elim) =
        ![ρ 1,ρ 0,ρ 9] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetEnumeratorNAtomWitness,eval_membershipBex,
    Semiterm.val_bvar,Matrix.cons_val,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,hAtom,hNeg]

attribute [local irreducible] boundedInternalSetEnumeratorNAtomWitness

theorem boundedInternalSetEnumeratorNAtomWitness_sound
    (hP : IsInternalSetEnumeratorProduction k E φ) {y s X n r z u t C : V}
    (h : V ⊧/![y,s,X,n,r,z,u,t,C] (boundedInternalSetEnumeratorNAtomWitness φ)) :
    y = internalSetEnumeratorNAtom E s X n r z u t := by
  have hData := (eval_boundedInternalSetEnumeratorNAtomWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨a,_ha,hA,hN⟩ := hData
  have ha := boundedInternalSetEnumeratorAtomWitness_sound hP hA
  have hy := (boundedInternalSetNegContainerWitness_sound hN).2
  simpa only [internalSetEnumeratorNAtom,ha] using hy

theorem boundedInternalSetEnumeratorNAtomWitness_mono_support
    (hP : IsInternalSetEnumeratorProduction k E φ) {y s X n r z u t C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![y,s,X,n,r,z,u,t,C] (boundedInternalSetEnumeratorNAtomWitness φ)) :
    V ⊧/![y,s,X,n,r,z,u,t,D] (boundedInternalSetEnumeratorNAtomWitness φ) := by
  have hData := (eval_boundedInternalSetEnumeratorNAtomWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨a,ha,hA,hN⟩ := hData
  apply (eval_boundedInternalSetEnumeratorNAtomWitness_iff φ ![y,s,X,n,r,z,u,t,D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨a,hCD _ ha,boundedInternalSetEnumeratorAtomWitness_mono_support hP hCD hA,
    boundedInternalSetNegContainerWitness_mono_support hCD hN⟩

theorem internalSetEnumeratorNAtom_complete_of_mapHF
    (hP : IsInternalSetEnumeratorProduction k E φ) {s X n r z u t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hrHF : r ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm (insert s X) n z) (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetEnumeratorNAtom E s X n r z u t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorNAtom E s X n r z u t,s,X,n,r,z,u,t,C]
          (boundedInternalSetEnumeratorNAtomWitness φ) := by
  let a := internalSetEnumeratorAtom E s X n r z u t
  obtain ⟨ha,CA,hCA,hA⟩ := internalSetEnumeratorAtom_complete_of_mapHF hP hX hrHF hz hu ht htHF
  have hy : internalSetEnumeratorNAtom E s X n r z u t ∈ cumulativeHierarchy (ω : V) :=
    internalSetNeg_mem_cumulativeHierarchy_omega ha
  obtain ⟨CN,hCN,hN⟩ := exists_hf_boundedInternalSetNegContainerWitness ha
  let S := quoteInternalFiniteSet (fun _ : Fin 1 ↦ a) Finset.univ
  have hS : S ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite _ Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact ha)
  let C := (CA ∪ CN) ∪ S
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCA hCN) hS
  have hCAC : CA ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl hx)))
  have hCNC : CN ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr hx)))
  have haC : a ∈ C := mem_union_iff.mpr (.inr
    (mem_quoteInternalFiniteSet.mpr ⟨0,Finset.mem_univ 0,rfl⟩))
  refine ⟨hy,C,hC,?_⟩
  apply (eval_boundedInternalSetEnumeratorNAtomWitness_iff φ
    ![internalSetEnumeratorNAtom E s X n r z u t,s,X,n,r,z,u,t,C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨a,haC,boundedInternalSetEnumeratorAtomWitness_mono_support hP hCAC hA,
    boundedInternalSetNegContainerWitness_mono_support hCNC hN⟩

theorem internalSetEnumeratorNAtom_complete
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V))
    {s X n r z u t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hrHF : r ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm (insert s X) n z) (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorNAtom E s X n r z u t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorNAtom E s X n r z u t,s,X,n,r,z,u,t,C]
          (boundedInternalSetEnumeratorNAtomWitness φ) :=
  internalSetEnumeratorNAtom_complete_of_mapHF hP hX hrHF hz hu ht
    (internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX hk ht)

theorem internalSetEnumeratorNAtom_mem_cumulativeHierarchy_omega
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V))
    {s X n r z u t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hrHF : r ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm (insert s X) n z) (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorNAtom E s X n r z u t ∈ cumulativeHierarchy (ω : V) :=
  (internalSetEnumeratorNAtom_complete hP hk hX hrHF hz hu ht).1

theorem exists_hf_boundedInternalSetEnumeratorNAtomWitness
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V))
    {s X n r z u t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hrHF : r ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm (insert s X) n z) (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetEnumeratorNAtom E s X n r z u t,s,X,n,r,z,u,t,C]
        (boundedInternalSetEnumeratorNAtomWitness φ) :=
  (internalSetEnumeratorNAtom_complete hP hk hX hrHF hz hu ht).2

theorem internalSetEnumeratorNAtom_eq_iff_hf_bounded_certificate
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V))
    {s X n r z u t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hrHF : r ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm (insert s X) n z) (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) (y : V) :
    y = internalSetEnumeratorNAtom E s X n r z u t ↔ ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y,s,X,n,r,z,u,t,C] (boundedInternalSetEnumeratorNAtomWitness φ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetEnumeratorNAtomWitness hP hk hX hrHF hz hu ht
  · rintro ⟨_C,_hC,h⟩
    exact boundedInternalSetEnumeratorNAtomWitness_sound hP h

theorem boundedInternalSetEnumeratorNAtomWitness_output_bounded {F : V → V}
    (hP : IsInternalSetEnumeratorProduction k E φ) (hE : IsInternalSetDeterministicEnumerator k F E)
    {y s X n r z u t C : V}
    (h : V ⊧/![y,s,X,n,r,z,u,t,C] (boundedInternalSetEnumeratorNAtomWitness φ))
    (hr : r ∈ (2 : V)) (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u) (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalBoundedFormula X n y := by
  rw [boundedInternalSetEnumeratorNAtomWitness_sound hP h]
  exact hE.natom_bounded hr hz hu ht

theorem boundedInternalSetEnumeratorNAtomWitness_eliminates {F : V → V}
    (hP : IsInternalSetEnumeratorProduction k E φ) (hE : IsInternalSetDeterministicEnumerator k F E)
    {y s X n r z u t C : V}
    (h : V ⊧/![y,s,X,n,r,z,u,t,C] (boundedInternalSetEnumeratorNAtomWitness φ))
    (hr : r ∈ (2 : V)) (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u) (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalSetOperationElimination F s X n t (internalSetNRel r z u) y := by
  rw [boundedInternalSetEnumeratorNAtomWitness_sound hP h]
  exact hE.natom_eliminates hr hz hu ht

end LO.FirstOrder.SetTheory
