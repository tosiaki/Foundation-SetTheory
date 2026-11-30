module

public import Foundation.FirstOrder.SetTheory.InternalGodelRelationalEnumerationTemplates
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedTemplateCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetFiniteTermMapCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetPrefixSubstitutionCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetGuardedConstructorCertificates
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Fixed external iteration of the unchanged raw term shift. The
intermediate outputs and local shift supports lie in the common outer
container; no native formula tree is recursively decoded externally. -/
def boundedInternalSetNativeTermLiftWitness : ℕ → Semisentence ℒₛₑₜ 3
  | 0 => .rel Language.Eq.eq ![#0,#1]
  | k+1 => membershipBex #2
      ((boundedInternalSetNativeTermLiftWitness k).subst ![#0,#2,#3] ⋏
        boundedInternalSetTermShiftContainerWitness.subst ![#1,#0,#3])

theorem boundedInternalSetNativeTermLiftWitness_membershipBounded (k : ℕ) :
    IsMembershipBounded (boundedInternalSetNativeTermLiftWitness k) := by
  induction k with
  | zero => exact .rel _ _
  | succ k ih => exact .bex #2 (.and (ih.subst _)
      (boundedInternalSetTermShiftContainerWitness_membershipBounded.subst _))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedInternalSetNativeTermLiftWitness_succ_iff (k : ℕ) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetNativeTermLiftWitness (k+1)) ↔
      ∃ u ∈ e 2, (V ⊧/![u,e 1,e 2] (boundedInternalSetNativeTermLiftWitness k)) ∧
        (V ⊧/![e 0,u,e 2] boundedInternalSetTermShiftContainerWitness) := by
  have hInner (ρ : Fin 4 → V) :
      V ⊧/ρ ((boundedInternalSetNativeTermLiftWitness k).subst ![#0,#2,#3]) ↔
        V ⊧/![ρ 0,ρ 2,ρ 3] (boundedInternalSetNativeTermLiftWitness k) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#0,#2,#3] i : Semiterm ℒₛₑₜ Empty 4).valm V ρ Empty.elim) =
        ![ρ 0,ρ 2,ρ 3] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  have hShift (ρ : Fin 4 → V) :
      V ⊧/ρ (boundedInternalSetTermShiftContainerWitness.subst ![#1,#0,#3]) ↔
        V ⊧/![ρ 1,ρ 0,ρ 3] boundedInternalSetTermShiftContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#1,#0,#3] i : Semiterm ℒₛₑₜ Empty 4).valm V ρ Empty.elim) =
        ![ρ 1,ρ 0,ρ 3] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetNativeTermLiftWitness,eval_membershipBex,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,hInner,hShift,
    Semiterm.val_bvar,Matrix.cons_val]

theorem boundedInternalSetNativeTermLiftWitness_sound (k : ℕ) {y t C : V}
    (h : V ⊧/![y,t,C] (boundedInternalSetNativeTermLiftWitness k)) :
    y = internalSetNativeTermLift k t := by
  induction k generalizing y C with
  | zero =>
    change y = t at h
    exact h
  | succ k ih =>
    obtain ⟨u,_,hU,hS⟩ := (eval_boundedInternalSetNativeTermLiftWitness_succ_iff k _).mp h
    have hu := ih hU
    simpa only [internalSetNativeTermLift,hu] using boundedInternalSetTermShiftContainerWitness_sound hS

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem boundedInternalSetNativeTermLiftWitness_mono_support (k : ℕ) {y t C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y,t,C] (boundedInternalSetNativeTermLiftWitness k)) :
    V ⊧/![y,t,D] (boundedInternalSetNativeTermLiftWitness k) := by
  induction k generalizing y C D with
  | zero =>
    change y = t at h ⊢
    exact h
  | succ k ih =>
    obtain ⟨u,hu,hU,hS⟩ := (eval_boundedInternalSetNativeTermLiftWitness_succ_iff k _).mp h
    exact (eval_boundedInternalSetNativeTermLiftWitness_succ_iff k _).mpr
      ⟨u,hCD _ hu,ih hCD hU,boundedInternalSetTermShiftContainerWitness_mono_support hCD hS⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- Full source grammar is preserved by a membership existential in
every native context. Bounded source grammar is a separate property. -/
theorem internalSetRowMembershipBex_formula {X n s p : V}
    (hs : IsInternalSetTerm X n s) (hp : IsInternalSetFormula X (succ n) p) :
    IsInternalSetFormula X n (internalSetMembershipBex s p) := by
  have h0 : IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
    apply isInternalSetTerm_bvar_iff.mpr
    exact ⟨ω_succ_closed hs.1,by
      simpa only [internalSetNativeContext,cast_zero_def] using
        internalSetNativeContext_prefixIndex hs.1 (0 : Fin 1)⟩
  exact isInternalSetFormula_exs_iff.mpr ⟨hs.1,
    isInternalSetFormula_and_iff.mpr
      ⟨isInternalSetFormula_rel_iff.mpr ⟨ω_succ_closed hs.1,by simp,h0,hs.shift⟩,hp⟩⟩

private theorem pair_finite_hf {m : ℕ} (a : Fin m → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

/-- One finite amalgamation handles actual syntax values and arbitrary
finite families of local supports. The result need not be transitive. -/
theorem exists_hf_pairEnumerationContainer {m l : ℕ} (a : Fin m → V) (W : Fin l → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V))
    (hW : ∀ i, W i ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V), (∀ i, a i ∈ C) ∧ ∀ i, W i ⊆ C := by
  let A := quoteInternalFiniteSet a Finset.univ
  let S := quoteInternalFiniteSet W Finset.univ
  let C := A ∪ ⋃ˢ S
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy (pair_finite_hf a ha)
      (isLimitOrdinal_omega.sUnion_mem_cumulativeHierarchy (pair_finite_hf W hW))
  refine ⟨C,hC,?_,?_⟩
  · intro i
    exact mem_union_iff.mpr (.inl (mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  · intro i x hx
    exact mem_union_iff.mpr (.inr (mem_sUnion_iff.mpr
      ⟨W i,mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩,hx⟩))

theorem internalSetNativeTermLift_mem_cumulativeHierarchy_omega (k : ℕ) {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetNativeTermLift k t ∈ cumulativeHierarchy (ω : V) := by
  induction k with
  | zero => exact ht
  | succ k ih => exact internalSetTermShift_mem_cumulativeHierarchy_omega ih

theorem exists_hf_boundedInternalSetNativeTermLiftWitness (k : ℕ) {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetNativeTermLift k t,t,C] (boundedInternalSetNativeTermLiftWitness k) := by
  induction k with
  | zero =>
    exact ⟨∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,by change t = t; rfl⟩
  | succ k ih =>
    obtain ⟨A,hA,hPrev⟩ := ih
    have hu := internalSetNativeTermLift_mem_cumulativeHierarchy_omega k ht
    obtain ⟨B,hB,hShift⟩ := exists_hf_boundedInternalSetTermShiftContainerWitness hu
    obtain ⟨C,hC,hMem,hSub⟩ := exists_hf_pairEnumerationContainer
      ![internalSetNativeTermLift k t] ![A,B]
      (by simpa only [Fin.forall_fin_succ,Matrix.cons_val] using ⟨hu,fun i ↦ Fin.elim0 i⟩)
      (by simpa only [Fin.forall_fin_succ,Matrix.cons_val] using ⟨hA,hB,fun i ↦ Fin.elim0 i⟩)
    exact ⟨C,hC,(eval_boundedInternalSetNativeTermLiftWitness_succ_iff k _).mpr
      ⟨_,hMem 0,boundedInternalSetNativeTermLiftWitness_mono_support k (hSub 0) hPrev,
        boundedInternalSetTermShiftContainerWitness_mono_support (hSub 1) hShift⟩⟩

/-- Exact production of the old fixed pair-equality template. The
literal three-entry map is checked first; accepted target typing then
identifies it with the unchanged carrier-filtered quotation. -/
def boundedInternalSetRelationalPairTestWitness : Semisentence ℒₛₑₜ 7 :=
  membershipBex #6
    ((boundedInternalSetFiniteTermMapWitness 3).subst ![#0,#4,#5,#6,#7] ⋏
      (boundedInternalSetTemplateInstantiationWitness
        (boundedKPairGraph (#0 : Semiterm ℒₛₑₜ Empty 3) #1 #2)).subst ![#1,#2,#3,#0,#7])

theorem boundedInternalSetRelationalPairTestWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetRelationalPairTestWitness :=
  .bex #6 (.and ((boundedInternalSetFiniteTermMapWitness_membershipBounded 3).subst _)
    ((boundedInternalSetTemplateInstantiationWitness_membershipBounded _).subst _))

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalSetRelationalPairTestWitness_iff (e : Fin 7 → V) :
    V ⊧/e boundedInternalSetRelationalPairTestWitness ↔
      ∃ b ∈ e 6,
        (V ⊧/![b,e 3,e 4,e 5,e 6] (boundedInternalSetFiniteTermMapWitness 3)) ∧
        (V ⊧/![e 0,e 1,e 2,b,e 6]
          (boundedInternalSetTemplateInstantiationWitness
            (boundedKPairGraph (#0 : Semiterm ℒₛₑₜ Empty 3) #1 #2))) := by
  have hFinite (ρ : Fin 8 → V) :
      V ⊧/ρ ((boundedInternalSetFiniteTermMapWitness 3).subst ![#0,#4,#5,#6,#7]) ↔
        V ⊧/![ρ 0,ρ 4,ρ 5,ρ 6,ρ 7] (boundedInternalSetFiniteTermMapWitness 3) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#0,#4,#5,#6,#7] i : Semiterm ℒₛₑₜ Empty 8).valm V ρ Empty.elim) =
        ![ρ 0,ρ 4,ρ 5,ρ 6,ρ 7] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  have hTemplate (ρ : Fin 8 → V) :
      V ⊧/ρ ((boundedInternalSetTemplateInstantiationWitness
        (boundedKPairGraph (#0 : Semiterm ℒₛₑₜ Empty 3) #1 #2)).subst ![#1,#2,#3,#0,#7]) ↔
        V ⊧/![ρ 1,ρ 2,ρ 3,ρ 0,ρ 7] (boundedInternalSetTemplateInstantiationWitness
          (boundedKPairGraph (#0 : Semiterm ℒₛₑₜ Empty 3) #1 #2)) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#1,#2,#3,#0,#7] i : Semiterm ℒₛₑₜ Empty 8).valm V ρ Empty.elim) =
        ![ρ 1,ρ 2,ρ 3,ρ 0,ρ 7] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetRelationalPairTestWitness,eval_membershipBex,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,hFinite,hTemplate,
    Semiterm.val_bvar,Matrix.cons_val]

theorem boundedInternalSetRelationalPairTestWitness_sound {y X n z x u C : V}
    (h : V ⊧/![y,X,n,z,x,u,C] boundedInternalSetRelationalPairTestWitness) :
    y = internalSetRelationalPairTest X n z x u := by
  obtain ⟨b,_,hFinite,hTemplate⟩ := (eval_boundedInternalSetRelationalPairTestWitness_iff _).mp h
  have hb := (boundedInternalSetTemplateInstantiationWitness_sound hTemplate).2.2.1
  have hQuote : b = quoteInternalAssignment (internalSetTerms X n) ![z,x,u] := by
    simpa only [Matrix.cons_val] using
      boundedInternalSetFiniteTermMapWitness_eq_quoteInternalAssignment_of_mem_function
        (internalSetTerms X n) hb hFinite
  rw [hQuote] at hTemplate
  exact boundedInternalSetTemplateInstantiationWitness_sound_of_quote hTemplate

omit [V ⊧ₘ* 𝗭𝗙] in
/-- The intrinsic finite-map checker depends only on its output and
actual entries, not on the unused support coordinate. Abstract
environments prevent inference through a concrete Fin.lastCases graph. -/
theorem boundedInternalSetPairFiniteMap_transfer {r : ℕ} {e f : Fin (r+2) → V}
    (h0 : e 0 = f 0) (hEntries : ∀ i : Fin r, e i.castSucc.succ = f i.castSucc.succ)
    (h : V ⊧/e (boundedInternalSetFiniteTermMapWitness r)) :
    V ⊧/f (boundedInternalSetFiniteTermMapWitness r) := by
  have hTuple : (fun i : Fin r ↦ e i.castSucc.succ) =
      (fun i : Fin r ↦ f i.castSucc.succ) := funext hEntries
  exact (eval_boundedInternalSetFiniteTermMapWitness_iff f).mpr
    (h0.symm.trans (((eval_boundedInternalSetFiniteTermMapWitness_iff e).mp h).trans
      (congrArg (internalSetFiniteTupleMap (k := r) (V := V)) hTuple)))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalSetRelationalPairTestWitness_mono_support {y X n z x u C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![y,X,n,z,x,u,C] boundedInternalSetRelationalPairTestWitness) :
    V ⊧/![y,X,n,z,x,u,D] boundedInternalSetRelationalPairTestWitness := by
  obtain ⟨b,hb,hFinite,hTemplate⟩ :=
    (eval_boundedInternalSetRelationalPairTestWitness_iff ![y,X,n,z,x,u,C]).mp h
  have hFiniteD : V ⊧/![b,z,x,u,D] (boundedInternalSetFiniteTermMapWitness 3) :=
    boundedInternalSetPairFiniteMap_transfer (r := 3)
      (e := ![b,z,x,u,C]) (f := ![b,z,x,u,D]) rfl
      (by intro i; fin_cases i <;> rfl) hFinite
  have hTemplateD := boundedInternalSetTemplateInstantiationWitness_mono_support
    (boundedKPairGraph (#0 : Semiterm ℒₛₑₜ Empty 3) #1 #2)
    (y := y) (X := X) (n := n) (b := b) (W := C) (D := D) hCD hTemplate
  exact (eval_boundedInternalSetRelationalPairTestWitness_iff ![y,X,n,z,x,u,D]).mpr
    ⟨b,hCD _ hb,hFiniteD,hTemplateD⟩

private theorem pair_names_hf {X : V} (hX : X ∈ cumulativeHierarchy (ω : V)) :
    X ⊆ cumulativeHierarchy (ω : V) :=
  fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx

theorem internalSetRelationalPairTest_mem_cumulativeHierarchy_omega {X n z x u : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hz : IsInternalSetTerm X n z)
    (hx : IsInternalSetTerm X n x) (hu : IsInternalSetTerm X n u) :
    internalSetRelationalPairTest X n z x u ∈ cumulativeHierarchy (ω : V) :=
  (internalSetRelationalPairTest_bounded hz hx hu).formula.mem_cumulativeHierarchy_omega_of_free_codes
    (pair_names_hf hX)

theorem internalSetRelationalPairTest_complete {X n z x u : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hz : IsInternalSetTerm X n z)
    (hx : IsInternalSetTerm X n x) (hu : IsInternalSetTerm X n u) :
    internalSetRelationalPairTest X n z x u ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetRelationalPairTest X n z x u,X,n,z,x,u,C]
          boundedInternalSetRelationalPairTestWitness := by
  let tuple : Fin 3 → V := ![z,x,u]
  have hTerms : ∀ i, tuple i ∈ internalSetTerms X n := by
    simp only [tuple,Fin.forall_fin_succ,Matrix.cons_val]
    exact ⟨mem_internalSetTerms.mpr hz,mem_internalSetTerms.mpr hx,mem_internalSetTerms.mpr hu,
      fun i ↦ Fin.elim0 i⟩
  let b := quoteInternalAssignment (internalSetTerms X n) tuple
  have hb := (quoteInternalAssignment_valid tuple hTerms).2
  have hbHF : b ∈ cumulativeHierarchy (ω : V) :=
    quoteInternalAssignment_mem_cumulativeHierarchy_omega_of_entries _ hTerms (by
      simp only [tuple,Fin.forall_fin_succ,Matrix.cons_val]
      exact ⟨hz.mem_cumulativeHierarchy_omega_of_free_codes (pair_names_hf hX),
        hx.mem_cumulativeHierarchy_omega_of_free_codes (pair_names_hf hX),
        hu.mem_cumulativeHierarchy_omega_of_free_codes (pair_names_hf hX),fun i ↦ Fin.elim0 i⟩)
  obtain ⟨A,hA,hFinite⟩ := exists_hf_boundedInternalSetFiniteTermMapWitness_quote _ hTerms
  obtain ⟨B,hB,hTemplate⟩ := exists_hf_boundedInternalSetTemplateInstantiationWitness
    (boundedKPairGraph (#0 : Semiterm ℒₛₑₜ Empty 3) #1 #2) hX hz.1 hb
  obtain ⟨C,hC,hMem,hSub⟩ := exists_hf_pairEnumerationContainer ![b] ![A,B]
    (by simpa only [Fin.forall_fin_succ,Matrix.cons_val] using ⟨hbHF,fun i ↦ Fin.elim0 i⟩)
    (by simpa only [Fin.forall_fin_succ,Matrix.cons_val] using ⟨hA,hB,fun i ↦ Fin.elim0 i⟩)
  refine ⟨internalSetRelationalPairTest_mem_cumulativeHierarchy_omega hX hz hx hu,
    C,hC,(eval_boundedInternalSetRelationalPairTestWitness_iff _).mpr ⟨b,hMem 0,?_,?_⟩⟩
  · exact boundedInternalSetPairFiniteMap_transfer (r := 3)
      (e := internalSetFiniteTermMapEnvironment b tuple A) (f := ![b,z,x,u,C]) rfl
      (by intro i; fin_cases i <;> rfl) hFinite
  · exact boundedInternalSetTemplateInstantiationWitness_mono_support
      (boundedKPairGraph (#0 : Semiterm ℒₛₑₜ Empty 3) #1 #2) (hSub 1) hTemplate

def boundedInternalSetPairComponentsEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9 (membershipBex #10 (membershipBex #11 (membershipBex #12 (membershipBex #13 (membershipBex #14 (membershipBex #15 (membershipBex #16 (membershipBex #17 ((boundedInternalSetFixedContextGraph 4 #12 #15 ⋏ (boundedNumeralGraph 0 #11 ⋏ (boundedNumeralGraph 2 #10 ⋏ (boundedTaggedKPairGraph 0 #9 #11 ⋏ (boundedTaggedKPairGraph 0 #8 #10 ⋏ ((boundedInternalSetNativeTermLiftWitness 2).subst ![#7,#16,#18] ⋏ ((boundedInternalSetNativeTermLiftWitness 4).subst ![#6,#16,#18] ⋏ (boundedInternalSetRelationalPairTestWitness.subst ![#5,#14,#12,#6,#8,#9,#18] ⋏ ((boundedInternalSetPrefixSubstitutionWitness (![2,0] : Fin 2 → Fin 4)).subst ![#4,#14,#15,#17,#18] ⋏ (boundedInternalSetAndGraph #3 #5 #4 ⋏ (boundedInternalSetMembershipBexWitness.subst ![#2,#9,#3,#18] ⋏ (boundedInternalSetMembershipBexWitness.subst ![#1,#7,#2,#18] ⋏ (boundedInternalSetMembershipBexWitness.subst ![#0,#9,#1,#18] ⋏ boundedInternalSetMembershipBexWitness.subst ![#13,#16,#0,#18]))))))))))))))))))))))))))

theorem boundedInternalSetPairComponentsEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetPairComponentsEnumerationWitness :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12 (.bex #13 (.bex #14 (.bex #15 (.bex #16 (.bex #17 ((.and (boundedInternalSetFixedContextGraph_membershipBounded _ _ _) (.and (boundedNumeralGraph_membershipBounded _ _) (.and (boundedNumeralGraph_membershipBounded _ _) (.and (boundedTaggedKPairGraph_membershipBounded _ _ _) (.and (boundedTaggedKPairGraph_membershipBounded _ _ _) (.and ((boundedInternalSetNativeTermLiftWitness_membershipBounded 2).subst _) (.and ((boundedInternalSetNativeTermLiftWitness_membershipBounded 4).subst _) (.and (boundedInternalSetRelationalPairTestWitness_membershipBounded.subst _) (.and ((boundedInternalSetPrefixSubstitutionWitness_membershipBounded _).subst _) (.and (boundedInternalSetAndGraph_membershipBounded _ _ _) (.and (boundedInternalSetMembershipBexWitness_membershipBounded.subst _) (.and (boundedInternalSetMembershipBexWitness_membershipBounded.subst _) (.and (boundedInternalSetMembershipBexWitness_membershipBounded.subst _) (boundedInternalSetMembershipBexWitness_membershipBounded.subst _)))))))))))))))))))))))))))

def boundedInternalSetPairRowsEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9 ((boundedInsertGraph #4 #7 #7 ⋏ (boundedNumeralGraph 0 #3 ⋏ (boundedTaggedKPairGraph 0 #2 #3 ⋏ ((boundedInternalSetPrefixSubstitutionWitness (![0,1] : Fin 2 → Fin 3)).subst ![#1,#6,#7,#9,#10] ⋏ (boundedInternalSetPairComponentsEnumerationWitness.subst ![#0,#6,#4,#2,#1,#10] ⋏ boundedInternalSetMembershipBexWitness.subst ![#5,#8,#0,#10]))))))))))

theorem boundedInternalSetPairRowsEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetPairRowsEnumerationWitness :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 ((.and (boundedInsertGraph_membershipBounded _ _ _) (.and (boundedNumeralGraph_membershipBounded _ _) (.and (boundedTaggedKPairGraph_membershipBounded _ _ _) (.and ((boundedInternalSetPrefixSubstitutionWitness_membershipBounded _).subst _) (.and (boundedInternalSetPairComponentsEnumerationWitness_membershipBounded.subst _) (boundedInternalSetMembershipBexWitness_membershipBounded.subst _)))))))))))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalSetPairComponentsEnumerationWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalSetPairComponentsEnumerationWitness ↔
      ∃ N4 ∈ e 5, ∃ i0 ∈ e 5, ∃ i2 ∈ e 5, ∃ z0 ∈ e 5, ∃ z2 ∈ e 5,
        ∃ L2 ∈ e 5, ∃ L4 ∈ e 5, ∃ G ∈ e 5, ∃ R ∈ e 5, ∃ A ∈ e 5,
          ∃ Q3 ∈ e 5, ∃ Q2 ∈ e 5, ∃ Q1 ∈ e 5,
            N4 = internalSetNativeContext 4 (e 2) ∧ i0 = (0 : V) ∧ i2 = (2 : V) ∧
              z0 = internalSetBvar i0 ∧ z2 = internalSetBvar i2 ∧
              (V ⊧/![L2,e 3,e 5] (boundedInternalSetNativeTermLiftWitness 2)) ∧
              (V ⊧/![L4,e 3,e 5] (boundedInternalSetNativeTermLiftWitness 4)) ∧
              (V ⊧/![G,e 1,N4,L4,z2,z0,e 5] boundedInternalSetRelationalPairTestWitness) ∧
              (V ⊧/![R,e 1,e 2,e 4,e 5]
                (boundedInternalSetPrefixSubstitutionWitness (![2,0] : Fin 2 → Fin 4))) ∧
              A = internalSetAnd G R ∧
              (V ⊧/![Q3,z0,A,e 5] boundedInternalSetMembershipBexWitness) ∧
              (V ⊧/![Q2,L2,Q3,e 5] boundedInternalSetMembershipBexWitness) ∧
              (V ⊧/![Q1,z0,Q2,e 5] boundedInternalSetMembershipBexWitness) ∧
              V ⊧/![e 0,e 3,Q1,e 5] boundedInternalSetMembershipBexWitness := by
  have hL2 (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetNativeTermLiftWitness 2).subst ![#7,#16,#18]) ↔
      V ⊧/![ρ 7,ρ 16,ρ 18] (boundedInternalSetNativeTermLiftWitness 2) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#7,#16,#18] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 7,ρ 16,ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]

  have hL4 (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetNativeTermLiftWitness 4).subst ![#6,#16,#18]) ↔
      V ⊧/![ρ 6,ρ 16,ρ 18] (boundedInternalSetNativeTermLiftWitness 4) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#6,#16,#18] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 6,ρ 16,ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]

  have hG (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetRelationalPairTestWitness).subst ![#5,#14,#12,#6,#8,#9,#18]) ↔
      V ⊧/![ρ 5,ρ 14,ρ 12,ρ 6,ρ 8,ρ 9,ρ 18] (boundedInternalSetRelationalPairTestWitness) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#5,#14,#12,#6,#8,#9,#18] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 5,ρ 14,ρ 12,ρ 6,ρ 8,ρ 9,ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]

  have hR (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetPrefixSubstitutionWitness (![2,0] : Fin 2 → Fin 4)).subst ![#4,#14,#15,#17,#18]) ↔
      V ⊧/![ρ 4,ρ 14,ρ 15,ρ 17,ρ 18] (boundedInternalSetPrefixSubstitutionWitness (![2,0] : Fin 2 → Fin 4)) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#4,#14,#15,#17,#18] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 4,ρ 14,ρ 15,ρ 17,ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]

  have hQ3 (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetMembershipBexWitness).subst ![#2,#9,#3,#18]) ↔
      V ⊧/![ρ 2,ρ 9,ρ 3,ρ 18] (boundedInternalSetMembershipBexWitness) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#2,#9,#3,#18] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 2,ρ 9,ρ 3,ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]

  have hQ2 (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetMembershipBexWitness).subst ![#1,#7,#2,#18]) ↔
      V ⊧/![ρ 1,ρ 7,ρ 2,ρ 18] (boundedInternalSetMembershipBexWitness) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#1,#7,#2,#18] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 1,ρ 7,ρ 2,ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]

  have hQ1 (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetMembershipBexWitness).subst ![#0,#9,#1,#18]) ↔
      V ⊧/![ρ 0,ρ 9,ρ 1,ρ 18] (boundedInternalSetMembershipBexWitness) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#0,#9,#1,#18] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 0,ρ 9,ρ 1,ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]

  have hY (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetMembershipBexWitness).subst ![#13,#16,#0,#18]) ↔
      V ⊧/![ρ 13,ρ 16,ρ 0,ρ 18] (boundedInternalSetMembershipBexWitness) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#13,#16,#0,#18] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 13,ρ 16,ρ 0,ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]

  simp only [boundedInternalSetPairComponentsEnumerationWitness,eval_membershipBex,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    eval_boundedInternalSetFixedContextGraph_iff,eval_boundedNumeralGraph_iff,
    eval_boundedTaggedKPairGraph_iff,eval_boundedInternalSetAndGraph_iff,
    hL2,hL4,hG,hR,hQ3,hQ2,hQ1,hY,Semiterm.val_bvar,Matrix.cons_val,
    internalSetBvar,cast_zero_def]
  all_goals rfl

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalSetPairRowsEnumerationWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalSetPairRowsEnumerationWitness ↔
      ∃ N1 ∈ e 5, ∃ i0 ∈ e 5, ∃ z0 ∈ e 5, ∃ R ∈ e 5, ∃ Q ∈ e 5,
        N1 = succ (e 2) ∧ i0 = (0 : V) ∧ z0 = internalSetBvar i0 ∧
          (V ⊧/![R,e 1,e 2,e 4,e 5]
            (boundedInternalSetPrefixSubstitutionWitness (![0,1] : Fin 2 → Fin 3))) ∧
          (V ⊧/![Q,e 1,N1,z0,R,e 5] boundedInternalSetPairComponentsEnumerationWitness) ∧
          V ⊧/![e 0,e 3,Q,e 5] boundedInternalSetMembershipBexWitness := by
  have hR (ρ : Fin 11 → V) :
      V ⊧/ρ ((boundedInternalSetPrefixSubstitutionWitness (![0,1] : Fin 2 → Fin 3)).subst ![#1,#6,#7,#9,#10]) ↔
      V ⊧/![ρ 1,ρ 6,ρ 7,ρ 9,ρ 10] (boundedInternalSetPrefixSubstitutionWitness (![0,1] : Fin 2 → Fin 3)) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#1,#6,#7,#9,#10] i :
        Semiterm ℒₛₑₜ Empty 11).valm V ρ Empty.elim) = ![ρ 1,ρ 6,ρ 7,ρ 9,ρ 10] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]

  have hQ (ρ : Fin 11 → V) :
      V ⊧/ρ ((boundedInternalSetPairComponentsEnumerationWitness).subst ![#0,#6,#4,#2,#1,#10]) ↔
      V ⊧/![ρ 0,ρ 6,ρ 4,ρ 2,ρ 1,ρ 10] (boundedInternalSetPairComponentsEnumerationWitness) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#0,#6,#4,#2,#1,#10] i :
        Semiterm ℒₛₑₜ Empty 11).valm V ρ Empty.elim) = ![ρ 0,ρ 6,ρ 4,ρ 2,ρ 1,ρ 10] := by
      funext i
      fin_cases i <;> rfl

    rw [hEnv]

  have hY (ρ : Fin 11 → V) :
      V ⊧/ρ ((boundedInternalSetMembershipBexWitness).subst ![#5,#8,#0,#10]) ↔
      V ⊧/![ρ 5,ρ 8,ρ 0,ρ 10] (boundedInternalSetMembershipBexWitness) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#5,#8,#0,#10] i :
        Semiterm ℒₛₑₜ Empty 11).valm V ρ Empty.elim) = ![ρ 5,ρ 8,ρ 0,ρ 10] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]

  simp only [boundedInternalSetPairRowsEnumerationWitness,eval_membershipBex,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    eval_boundedInsertGraph_iff,eval_boundedNumeralGraph_iff,eval_boundedTaggedKPairGraph_iff,
    hR,hQ,hY,Semiterm.val_bvar,Matrix.cons_val,internalSetBvar,cast_zero_def]
  all_goals rfl

attribute [local irreducible] boundedInternalSetPairComponentsEnumerationWitness
  boundedInternalSetPairRowsEnumerationWitness

theorem internalSetPairComponentsEnumeration_formula {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    IsInternalSetFormula X n (internalSetPairComponentsEnumeration X n t p) := by
  have hZ (k : ℕ) (i : Fin k) : IsInternalSetTerm X (internalSetNativeContext k n)
      (internalSetBvar ((i.val : ℕ) : V)) :=
    isInternalSetTerm_bvar_iff.mpr ⟨internalSetNativeContext_mem_omega ht.1 k,
      internalSetNativeContext_prefixIndex ht.1 i⟩
  have hz1 : IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
    simpa only [cast_zero_def] using hZ 1 0
  have hz3 : IsInternalSetTerm X (internalSetNativeContext 3 n) (internalSetBvar (0 : V)) := by
    simpa only [cast_zero_def] using hZ 3 0
  have hz4 : IsInternalSetTerm X (internalSetNativeContext 4 n) (internalSetBvar (0 : V)) := by
    simpa only [cast_zero_def] using hZ 4 0
  have hx4 : IsInternalSetTerm X (internalSetNativeContext 4 n) (internalSetBvar (2 : V)) := hZ 4 2
  have hg := (internalSetRelationalPairTest_bounded (ht.nativeLift 4) hx4 hz4).formula
  have hr := internalSetBoundedPrefixSubst_formula (![2,0] : Fin 2 → Fin 4) ht.1 hp
  have hBody := isInternalSetFormula_and_iff.mpr ⟨hg,hr⟩
  exact internalSetRowMembershipBex_formula ht
    (internalSetRowMembershipBex_formula hz1
      (internalSetRowMembershipBex_formula (ht.nativeLift 2)
        (internalSetRowMembershipBex_formula hz3 hBody)))

theorem internalSetPairRowsEnumeration_formula {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    IsInternalSetFormula X n (internalSetPairRowsEnumeration X n t p) := by
  have hz : IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
    simpa only [internalSetNativeContext,cast_zero_def] using
      (isInternalSetTerm_bvar_iff.mpr
        ⟨internalSetNativeContext_mem_omega ht.1 1,
          internalSetNativeContext_prefixIndex ht.1 (0 : Fin 1)⟩ :
        IsInternalSetTerm X (internalSetNativeContext 1 n) (internalSetBvar ((0 : ℕ) : V)))
  have hPrefix := internalSetBoundedPrefixSubst_formula (![0,1] : Fin 2 → Fin 3) ht.1 hp
  exact internalSetRowMembershipBex_formula ht (internalSetPairComponentsEnumeration_formula hz hPrefix)

theorem boundedInternalSetPairComponentsEnumerationWitness_sound {y X n t p C : V}
    (h : V ⊧/![y,X,n,t,p,C] boundedInternalSetPairComponentsEnumerationWitness) :
    y = internalSetPairComponentsEnumeration X n t p := by
  obtain ⟨N4,_hN4,i0,_hi0,i2,_hi2,z0,_hz0,z2,_hz2,L2,_hL2,L4,_hL4,G,_hG,R,_hR,A,_hA,
    Q3,_hQ3,Q2,_hQ2,Q1,_hQ1,rfl,rfl,rfl,rfl,rfl,hL2,hL4,hG,hR,rfl,h3,h2,h1,hY⟩ :=
    (eval_boundedInternalSetPairComponentsEnumerationWitness_iff _).mp h
  have heL2 := boundedInternalSetNativeTermLiftWitness_sound 2 hL2
  have heL4 := boundedInternalSetNativeTermLiftWitness_sound 4 hL4
  have heG := boundedInternalSetRelationalPairTestWitness_sound hG
  have heR := (boundedInternalSetPrefixSubstitutionWitness_sound (![2,0] : Fin 2 → Fin 4) hR).2.2.2
  have he3 := boundedInternalSetMembershipBexWitness_sound h3
  have he2 := boundedInternalSetMembershipBexWitness_sound h2
  have he1 := boundedInternalSetMembershipBexWitness_sound h1
  have heY := boundedInternalSetMembershipBexWitness_sound hY
  rw [heL4] at heG
  rw [heG,heR] at he3
  rw [heL2,he3] at he2
  rw [he2] at he1
  rw [he1] at heY
  exact heY

theorem boundedInternalSetPairRowsEnumerationWitness_sound {y X n t p C : V}
    (h : V ⊧/![y,X,n,t,p,C] boundedInternalSetPairRowsEnumerationWitness) :
    y = internalSetPairRowsEnumeration X n t p := by
  obtain ⟨N1,_hN1,i0,_hi0,z0,_hz0,R,_hR,Q,_hQ,rfl,rfl,rfl,hR,hQ,hY⟩ :=
    (eval_boundedInternalSetPairRowsEnumerationWitness_iff _).mp h
  have heR := (boundedInternalSetPrefixSubstitutionWitness_sound (![0,1] : Fin 2 → Fin 3) hR).2.2.2
  have heQ := boundedInternalSetPairComponentsEnumerationWitness_sound hQ
  have heY := boundedInternalSetMembershipBexWitness_sound hY
  rw [heR] at heQ
  rw [heQ] at heY
  exact heY

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalSetPairComponentsEnumerationWitness_mono_support {y X n t p C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![y,X,n,t,p,C] boundedInternalSetPairComponentsEnumerationWitness) :
    V ⊧/![y,X,n,t,p,D] boundedInternalSetPairComponentsEnumerationWitness := by
  obtain ⟨N4,hN4,i0,hi0,i2,hi2,z0,hz0,z2,hz2,L2,hL2,L4,hL4,G,hG,R,hR,A,hA,Q3,hQ3,Q2,hQ2,Q1,hQ1,
    hN,hi0Eq,hi2Eq,hz0Eq,hz2Eq,hLift2,hLift4,hTest,hPrefix,hAnd,h3,h2,h1,hY⟩ :=
    (eval_boundedInternalSetPairComponentsEnumerationWitness_iff ![y,X,n,t,p,C]).mp h
  exact (eval_boundedInternalSetPairComponentsEnumerationWitness_iff ![y,X,n,t,p,D]).mpr
    ⟨N4,hCD _ hN4,i0,hCD _ hi0,i2,hCD _ hi2,z0,hCD _ hz0,z2,hCD _ hz2,
      L2,hCD _ hL2,L4,hCD _ hL4,G,hCD _ hG,R,hCD _ hR,A,hCD _ hA,
      Q3,hCD _ hQ3,Q2,hCD _ hQ2,Q1,hCD _ hQ1,hN,hi0Eq,hi2Eq,hz0Eq,hz2Eq,
      boundedInternalSetNativeTermLiftWitness_mono_support 2 (y := L2) (t := t) (C := C) (D := D) hCD hLift2,
      boundedInternalSetNativeTermLiftWitness_mono_support 4 (y := L4) (t := t) (C := C) (D := D) hCD hLift4,
      boundedInternalSetRelationalPairTestWitness_mono_support (y := G) (X := X) (n := N4)
        (z := L4) (x := z2) (u := z0) (C := C) (D := D) hCD hTest,
      boundedInternalSetPrefixSubstitutionWitness_mono_support (![2,0] : Fin 2 → Fin 4)
        (y := R) (X := X) (n := n) (p := p) (W := C) (D := D) hCD hPrefix,hAnd,
      boundedInternalSetMembershipBexWitness_mono_support (y := Q3) (u := z0)
        (p := A) (C := C) (D := D) hCD h3,
      boundedInternalSetMembershipBexWitness_mono_support (y := Q2) (u := L2)
        (p := Q3) (C := C) (D := D) hCD h2,
      boundedInternalSetMembershipBexWitness_mono_support (y := Q1) (u := z0)
        (p := Q2) (C := C) (D := D) hCD h1,
      boundedInternalSetMembershipBexWitness_mono_support (y := y) (u := t)
        (p := Q1) (C := C) (D := D) hCD hY⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalSetPairRowsEnumerationWitness_mono_support {y X n t p C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y,X,n,t,p,C] boundedInternalSetPairRowsEnumerationWitness) :
    V ⊧/![y,X,n,t,p,D] boundedInternalSetPairRowsEnumerationWitness := by
  obtain ⟨N1,hN1,i0,hi0,z0,hz0,R,hR,Q,hQ,hN,hiEq,hzEq,hPrefix,hComp,hY⟩ :=
    (eval_boundedInternalSetPairRowsEnumerationWitness_iff ![y,X,n,t,p,C]).mp h
  exact (eval_boundedInternalSetPairRowsEnumerationWitness_iff ![y,X,n,t,p,D]).mpr
    ⟨N1,hCD _ hN1,i0,hCD _ hi0,z0,hCD _ hz0,R,hCD _ hR,Q,hCD _ hQ,hN,hiEq,hzEq,
      boundedInternalSetPrefixSubstitutionWitness_mono_support (![0,1] : Fin 2 → Fin 3)
        (y := R) (X := X) (n := n) (p := p) (W := C) (D := D) hCD hPrefix,
      boundedInternalSetPairComponentsEnumerationWitness_mono_support (y := Q) (X := X) (n := N1)
        (t := z0) (p := R) (C := C) (D := D) hCD hComp,
      boundedInternalSetMembershipBexWitness_mono_support (y := y) (u := t)
        (p := Q) (C := C) (D := D) hCD hY⟩

theorem internalSetPairComponentsEnumeration_mem_cumulativeHierarchy_omega {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    internalSetPairComponentsEnumeration X n t p ∈ cumulativeHierarchy (ω : V) :=
  (internalSetPairComponentsEnumeration_formula ht hp).mem_cumulativeHierarchy_omega_of_free_codes
    (pair_names_hf hX)

theorem internalSetPairRowsEnumeration_mem_cumulativeHierarchy_omega {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    internalSetPairRowsEnumeration X n t p ∈ cumulativeHierarchy (ω : V) :=
  (internalSetPairRowsEnumeration_formula ht hp).mem_cumulativeHierarchy_omega_of_free_codes
    (pair_names_hf hX)

-- Completeness/existence tail follows below.

theorem internalSetPairComponentsEnumeration_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    internalSetPairComponentsEnumeration X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetPairComponentsEnumeration X n t p,X,n,t,p,C]
          boundedInternalSetPairComponentsEnumerationWitness := by
  let N4 := internalSetNativeContext 4 n
  let i0 : V := 0
  let i2 : V := 2
  let z0 := internalSetBvar i0
  let z2 := internalSetBvar i2
  let L2 := internalSetNativeTermLift 2 t
  let L4 := internalSetNativeTermLift 4 t
  let G := internalSetRelationalPairTest X N4 L4 z2 z0
  let R := internalSetBoundedPrefixSubst X n (![2,0] : Fin 2 → Fin 4) p
  let A := internalSetAnd G R
  let Q3 := internalSetMembershipBex z0 A
  let Q2 := internalSetMembershipBex L2 Q3
  let Q1 := internalSetMembershipBex z0 Q2
  have hN4 := mem_cumulativeHierarchy_omega_of_mem_omega (internalSetNativeContext_mem_omega ht.1 4)
  have hi0 := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) 0)
  have hi2 := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) 2)
  have hz0 := internalSetBvar_mem_cumulativeHierarchy_omega hi0
  have hz2 := internalSetBvar_mem_cumulativeHierarchy_omega hi2
  have htHF := ht.mem_cumulativeHierarchy_omega_of_free_codes (pair_names_hf hX)
  have hL2 := internalSetNativeTermLift_mem_cumulativeHierarchy_omega 2 htHF
  have hL4 := internalSetNativeTermLift_mem_cumulativeHierarchy_omega 4 htHF
  have hTerm0 : IsInternalSetTerm X N4 z0 := isInternalSetTerm_bvar_iff.mpr
    ⟨internalSetNativeContext_mem_omega ht.1 4,internalSetNativeContext_prefixIndex ht.1 (0 : Fin 4)⟩
  have hTerm2 : IsInternalSetTerm X N4 z2 := isInternalSetTerm_bvar_iff.mpr
    ⟨internalSetNativeContext_mem_omega ht.1 4,internalSetNativeContext_prefixIndex ht.1 (2 : Fin 4)⟩

  obtain ⟨hG,WG,hWG,hAcceptG⟩ := internalSetRelationalPairTest_complete hX (ht.nativeLift 4) hTerm2 hTerm0
  have hR := internalSetBoundedPrefixSubst_mem_cumulativeHierarchy_omega
    (![2,0] : Fin 2 → Fin 4) hX ht.1 hp
  have hA := internalSetAnd_mem_cumulativeHierarchy_omega hG hR
  have hQ3 := internalSetMembershipBex_mem_cumulativeHierarchy_omega hz0 hA
  have hQ2 := internalSetMembershipBex_mem_cumulativeHierarchy_omega hL2 hQ3
  have hQ1 := internalSetMembershipBex_mem_cumulativeHierarchy_omega hz0 hQ2
  obtain ⟨W2,hW2,hAccept2⟩ := exists_hf_boundedInternalSetNativeTermLiftWitness 2 htHF
  obtain ⟨W4,hW4,hAccept4⟩ := exists_hf_boundedInternalSetNativeTermLiftWitness 4 htHF
  obtain ⟨WR,hWR,hAcceptR⟩ := exists_hf_boundedInternalSetPrefixSubstitutionWitness
    (![2,0] : Fin 2 → Fin 4) hX ht.1 hp
  obtain ⟨WQ3,hWQ3,hAcceptQ3⟩ := exists_hf_boundedInternalSetMembershipBexWitness hz0 hA
  obtain ⟨WQ2,hWQ2,hAcceptQ2⟩ := exists_hf_boundedInternalSetMembershipBexWitness hL2 hQ3
  obtain ⟨WQ1,hWQ1,hAcceptQ1⟩ := exists_hf_boundedInternalSetMembershipBexWitness hz0 hQ2
  obtain ⟨WY,hWY,hAcceptY⟩ := exists_hf_boundedInternalSetMembershipBexWitness htHF hQ1
  let values : Fin 13 → V := ![N4,i0,i2,z0,z2,L2,L4,G,R,A,Q3,Q2,Q1]
  let supports : Fin 8 → V := ![W2,W4,WG,WR,WQ3,WQ2,WQ1,WY]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hN4,hi0,hi2,hz0,hz2,hL2,hL4,hG,hR,hA,hQ3,hQ2,hQ1,fun i ↦ Fin.elim0 i⟩
  have hSupports : ∀ i, supports i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hW2,hW4,hWG,hWR,hWQ3,hWQ2,hWQ1,hWY,fun i ↦ Fin.elim0 i⟩
  obtain ⟨C,hC,hMem,hSub⟩ := exists_hf_pairEnumerationContainer values supports hValues hSupports
  exact ⟨internalSetPairComponentsEnumeration_mem_cumulativeHierarchy_omega hX ht hp,
    C,hC,(eval_boundedInternalSetPairComponentsEnumerationWitness_iff _).mpr
      ⟨N4,hMem 0,i0,hMem 1,i2,hMem 2,z0,hMem 3,z2,hMem 4,L2,hMem 5,L4,hMem 6,
        G,hMem 7,R,hMem 8,A,hMem 9,Q3,hMem 10,Q2,hMem 11,Q1,hMem 12,rfl,rfl,rfl,rfl,rfl,
        boundedInternalSetNativeTermLiftWitness_mono_support 2 (hSub 0) hAccept2,
        boundedInternalSetNativeTermLiftWitness_mono_support 4 (hSub 1) hAccept4,
        boundedInternalSetRelationalPairTestWitness_mono_support (hSub 2) hAcceptG,
        boundedInternalSetPrefixSubstitutionWitness_mono_support _ (hSub 3) hAcceptR,rfl,
        boundedInternalSetMembershipBexWitness_mono_support (hSub 4) hAcceptQ3,
        boundedInternalSetMembershipBexWitness_mono_support (hSub 5) hAcceptQ2,
        boundedInternalSetMembershipBexWitness_mono_support (hSub 6) hAcceptQ1,
        boundedInternalSetMembershipBexWitness_mono_support (hSub 7) hAcceptY⟩⟩

theorem internalSetPairRowsEnumeration_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    internalSetPairRowsEnumeration X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetPairRowsEnumeration X n t p,X,n,t,p,C]
          boundedInternalSetPairRowsEnumerationWitness := by
  let N1 := succ n
  let i0 : V := 0
  let z0 := internalSetBvar i0
  let R := internalSetBoundedPrefixSubst X n (![0,1] : Fin 2 → Fin 3) p
  let Q := internalSetPairComponentsEnumeration X N1 z0 R
  have hN1 := mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed ht.1)
  have hi0 := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) 0)
  have hz0 := internalSetBvar_mem_cumulativeHierarchy_omega hi0
  have hTerm : IsInternalSetTerm X N1 z0 := by
    simpa only [N1,z0,i0,internalSetNativeContext,cast_zero_def] using
      (isInternalSetTerm_bvar_iff.mpr
        ⟨internalSetNativeContext_mem_omega ht.1 1,internalSetNativeContext_prefixIndex ht.1 (0 : Fin 1)⟩ :
        IsInternalSetTerm X (internalSetNativeContext 1 n) (internalSetBvar ((0 : ℕ) : V)))
  have hRFormula := internalSetBoundedPrefixSubst_formula (![0,1] : Fin 2 → Fin 3) ht.1 hp
  have hR := internalSetBoundedPrefixSubst_mem_cumulativeHierarchy_omega
    (![0,1] : Fin 2 → Fin 3) hX ht.1 hp
  obtain ⟨hQ,WC,hWC,hAcceptC⟩ := internalSetPairComponentsEnumeration_complete hX hTerm hRFormula
  obtain ⟨WR,hWR,hAcceptR⟩ := exists_hf_boundedInternalSetPrefixSubstitutionWitness
    (![0,1] : Fin 2 → Fin 3) hX ht.1 hp
  have htHF := ht.mem_cumulativeHierarchy_omega_of_free_codes (pair_names_hf hX)
  obtain ⟨WY,hWY,hAcceptY⟩ := exists_hf_boundedInternalSetMembershipBexWitness htHF hQ
  let values : Fin 5 → V := ![N1,i0,z0,R,Q]
  let supports : Fin 3 → V := ![WR,WC,WY]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hN1,hi0,hz0,hR,hQ,fun i ↦ Fin.elim0 i⟩
  have hSupports : ∀ i, supports i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hWR,hWC,hWY,fun i ↦ Fin.elim0 i⟩
  obtain ⟨C,hC,hMem,hSub⟩ := exists_hf_pairEnumerationContainer values supports hValues hSupports
  exact ⟨internalSetPairRowsEnumeration_mem_cumulativeHierarchy_omega hX ht hp,
    C,hC,(eval_boundedInternalSetPairRowsEnumerationWitness_iff _).mpr
      ⟨N1,hMem 0,i0,hMem 1,z0,hMem 2,R,hMem 3,Q,hMem 4,rfl,rfl,rfl,
        boundedInternalSetPrefixSubstitutionWitness_mono_support _ (hSub 0) hAcceptR,
        boundedInternalSetPairComponentsEnumerationWitness_mono_support (hSub 1) hAcceptC,
        boundedInternalSetMembershipBexWitness_mono_support (hSub 2) hAcceptY⟩⟩

theorem exists_hf_boundedInternalSetPairComponentsEnumerationWitness {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetPairComponentsEnumeration X n t p,X,n,t,p,C]
        boundedInternalSetPairComponentsEnumerationWitness :=
  (internalSetPairComponentsEnumeration_complete hX ht hp).2

theorem exists_hf_boundedInternalSetPairRowsEnumerationWitness {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetPairRowsEnumeration X n t p,X,n,t,p,C]
        boundedInternalSetPairRowsEnumerationWitness :=
  (internalSetPairRowsEnumeration_complete hX ht hp).2

end LO.FirstOrder.SetTheory
