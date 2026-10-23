module

public import Foundation.FirstOrder.SetTheory.InternalSetSyntacticOperations
public import Foundation.FirstOrder.SetTheory.InternalSetFreeBounds
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionAgreement
public import Foundation.FirstOrder.SetTheory.InternalSetHFFunctionBounds
public import Foundation.FirstOrder.SetTheory.InternalSetTermsBounded
public import Foundation.FirstOrder.SetTheory.BoundedSetFunctions
public import Foundation.FirstOrder.SetTheory.RankStageFunctionBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The index action is independent of the target syntax context. -/
noncomputable def internalSetFiniteFreeIndex (shift : Bool) (i : V) : V :=
  if shift then succ i else i

instance internalSetFiniteFreeIndex.definable (shift : Bool) :
    ℒₛₑₜ-function₁[V] (internalSetFiniteFreeIndex shift : V → V) := by
  cases shift
  · change ℒₛₑₜ-function₁[V] (fun i : V ↦ i)
    definability
  · change ℒₛₑₜ-function₁[V] (succ : V → V)
    definability

noncomputable def internalSetFiniteFreeValue (shift : Bool) (i : V) : V :=
  internalSetFvar (internalSetFiniteFreeIndex shift i)

instance internalSetFiniteFreeValue.definable (shift : Bool) :
    ℒₛₑₜ-function₁[V] (internalSetFiniteFreeValue shift : V → V) :=
  Language.DefinableFunction₁.comp (F := internalSetFvar)
    (internalSetFiniteFreeIndex.definable shift)

/-- A finite-source free action. Its source may be any native set; its
HF theorem below uses native finiteness, not an external enumeration. -/
noncomputable def internalSetFiniteFreeMap (shift : Bool) (K : V) : V :=
  classFunctionRestriction (internalSetFiniteFreeValue shift)
    (internalSetFiniteFreeValue.definable shift) K

noncomputable def internalSetFiniteFreeIdentityMap (K : V) : V := internalSetFiniteFreeMap false K
noncomputable def internalSetFiniteFreeShiftMap (K : V) : V := internalSetFiniteFreeMap true K

instance internalSetFiniteFreeMap.definable (shift : Bool) :
    ℒₛₑₜ-function₁[V] (internalSetFiniteFreeMap shift : V → V) :=
  classFunctionRestriction.definable (internalSetFiniteFreeValue shift)
    (internalSetFiniteFreeValue.definable shift)

theorem mem_internalSetFiniteFreeMap {shift : Bool} {K p : V} :
    p ∈ internalSetFiniteFreeMap shift K ↔
      ∃ i ∈ K, p = ⟨i, internalSetFvar (internalSetFiniteFreeIndex shift i)⟩ₖ :=
  mem_classFunctionRestriction

@[simp] theorem kpair_mem_internalSetFiniteFreeMap {shift : Bool} {K i t : V} :
    ⟨i,t⟩ₖ ∈ internalSetFiniteFreeMap shift K ↔
      i ∈ K ∧ t = internalSetFvar (internalSetFiniteFreeIndex shift i) :=
  kpair_mem_classFunctionRestriction

instance internalSetFiniteFreeMap.isFunction (shift : Bool) (K : V) :
    IsFunction (internalSetFiniteFreeMap shift K) := classFunctionRestriction.isFunction _ _ _

@[simp] theorem internalSetFiniteFreeMap_domain (shift : Bool) (K : V) :
    domain (internalSetFiniteFreeMap shift K) = K := domain_classFunctionRestriction _ _ _

theorem internalSetFiniteFreeMap_value {shift : Bool} {K i : V} (hi : i ∈ K) :
    (internalSetFiniteFreeMap shift K) ‘ i =
      internalSetFvar (internalSetFiniteFreeIndex shift i) :=
  value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_internalSetFiniteFreeMap.mpr ⟨hi,rfl⟩)

theorem internalSetFiniteFreeMap_mem_function {shift : Bool} {K L n : V}
    (hn : n ∈ (ω : V)) (hKL : ∀ i ∈ K, internalSetFiniteFreeIndex shift i ∈ L) :
    internalSetFiniteFreeMap shift K ∈ internalSetTerms L n ^ K := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_internalSetFiniteFreeMap.mp hp
    exact kpair_mem_iff.mpr ⟨hi,mem_internalSetTerms.mpr
      (isInternalSetTerm_fvar_iff.mpr ⟨hn,hKL i hi⟩)⟩
  · intro i hi
    exact ⟨internalSetFvar (internalSetFiniteFreeIndex shift i),
      kpair_mem_internalSetFiniteFreeMap.mpr ⟨hi,rfl⟩,
      fun t ht ↦ (kpair_mem_internalSetFiniteFreeMap.mp ht).2⟩

theorem internalSetFiniteFreeIdentityMap_mem_function {K L n : V}
    (hn : n ∈ (ω : V)) (hKL : K ⊆ L) :
    internalSetFiniteFreeIdentityMap K ∈ internalSetTerms L n ^ K :=
  internalSetFiniteFreeMap_mem_function hn hKL

theorem internalSetFiniteFreeShiftMap_mem_function {K n : V}
    (hK : K ∈ (ω : V)) (hn : n ∈ (ω : V)) :
    internalSetFiniteFreeShiftMap K ∈ internalSetTerms (succ K) n ^ K := by
  apply internalSetFiniteFreeMap_mem_function hn
  intro i hi
  letI := IsOrdinal.nat hK
  letI := IsOrdinal.of_mem hi
  change succ i ∈ succ K
  exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem hi))

theorem internalSetFiniteFreeIdentityMap_value {K i : V} (hi : i ∈ K) :
    (internalSetFiniteFreeIdentityMap K) ‘ i = internalSetFvar i :=
  internalSetFiniteFreeMap_value hi

theorem internalSetFiniteFreeShiftMap_value {K i : V} (hi : i ∈ K) :
    (internalSetFiniteFreeShiftMap K) ‘ i = internalSetFvar (succ i) :=
  internalSetFiniteFreeMap_value hi

theorem internalSetFiniteFreeIdentityMap_agrees {K i : V}
    (hK : K ∈ (ω : V)) (hi : i ∈ K) :
    (internalSetFiniteFreeIdentityMap K) ‘ i = (internalSetFreeIdentityMap : V) ‘ i := by
  rw [internalSetFiniteFreeIdentityMap_value hi,
    internalSetFreeIdentityMap_value (IsOrdinal.ω.transitive K hK i hi)]

theorem internalSetFiniteFreeShiftMap_agrees {K i : V}
    (hK : K ∈ (ω : V)) (hi : i ∈ K) :
    (internalSetFiniteFreeShiftMap K) ‘ i = (internalSetFreeShiftMap : V) ‘ i := by
  rw [internalSetFiniteFreeShiftMap_value hi,
    internalSetFreeShiftMap_value (IsOrdinal.ω.transitive K hK i hi)]

theorem internalSetFiniteFreeMap_mem_cumulativeHierarchy_omega {K : V}
    (shift : Bool) (hK : K ∈ (ω : V)) :
    internalSetFiniteFreeMap shift K ∈ cumulativeHierarchy (ω : V) := by
  apply classFunctionRestriction_mem_cumulativeHierarchy_omega _ _
    (mem_cumulativeHierarchy_omega_of_mem_omega hK)
  intro i hi
  apply internalSetFvar_mem_cumulativeHierarchy_omega
  have hiω := IsOrdinal.ω.transitive K hK i hi
  cases shift
  · exact mem_cumulativeHierarchy_omega_of_mem_omega hiω
  · exact mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hiω)

theorem internalSetFiniteFreeIdentityMap_mem_cumulativeHierarchy_omega {K : V}
    (hK : K ∈ (ω : V)) :
    internalSetFiniteFreeIdentityMap K ∈ cumulativeHierarchy (ω : V) :=
  internalSetFiniteFreeMap_mem_cumulativeHierarchy_omega false hK

theorem internalSetFiniteFreeShiftMap_mem_cumulativeHierarchy_omega {K : V}
    (hK : K ∈ (ω : V)) :
    internalSetFiniteFreeShiftMap K ∈ cumulativeHierarchy (ω : V) :=
  internalSetFiniteFreeMap_mem_cumulativeHierarchy_omega true hK

omit [V ⊧ₘ* 𝗭𝗙] in
/-- The singleton bound action is typed in any supplied native free context. -/
theorem internalSetBoundSingletonMap_mem_function_of_term {L t : V}
    (ht : IsInternalSetTerm L (0 : V) t) :
    internalSetBoundSingletonMap t ∈ internalSetTerms L (0 : V) ^ (1 : V) := by
  apply mem_function.intro
  · intro p hp
    have he : p = ⟨(0 : V),t⟩ₖ := mem_singleton_iff.mp hp
    subst p
    exact kpair_mem_iff.mpr ⟨by simp [one_def,zero_def],mem_internalSetTerms.mpr ht⟩
  · intro i hi
    have hi0 : i = (0 : V) := by simpa only [one_def,mem_singleton_iff] using hi
    subst i
    exact ⟨t,kpair_mem_internalSetBoundSingletonMap.mpr ⟨rfl,rfl⟩,
      fun u hu ↦ (kpair_mem_internalSetBoundSingletonMap.mp hu).2⟩

theorem internalSetBoundSingletonMap_mem_cumulativeHierarchy_omega {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetBoundSingletonMap t ∈ cumulativeHierarchy (ω : V) := by
  exact isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω) ht)
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω) ht)

/-- Finite-source versions deliberately keep every seed component HF. -/
noncomputable def internalSetFiniteSyntacticShift (K p : V) : V :=
  internalSetSubst (succ K) 0 ∅ (internalSetFiniteFreeShiftMap K) p

noncomputable def internalSetFiniteSyntacticFree (K p : V) : V :=
  internalSetSubst (succ K) 0 (internalSetBoundSingletonMap (internalSetFvar (0 : V)))
    (internalSetFiniteFreeShiftMap K) p

noncomputable def internalSetFiniteSyntacticSubst (K t p : V) : V :=
  internalSetSubst K 0 (internalSetBoundSingletonMap t) (internalSetFiniteFreeIdentityMap K) p

/-- The exact packed finite-action seed, with no omega-sized component. -/
noncomputable def internalSetFiniteFreeActionSeed (shift : Bool) (K b : V) : V :=
  ⟨(if shift then succ K else K),
    ⟨(0 : V),⟨b,internalSetFiniteFreeMap shift K⟩ₖ⟩ₖ⟩ₖ

theorem internalSetFiniteFreeActionSeed_mem_cumulativeHierarchy_omega
    (shift : Bool) {K b : V} (hK : K ∈ (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V)) :
    internalSetFiniteFreeActionSeed shift K b ∈ cumulativeHierarchy (ω : V) := by
  have hKHF := mem_cumulativeHierarchy_omega_of_mem_omega hK
  apply isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
  · cases shift
    · exact hKHF
    · exact isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hKHF hKHF
  · exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hb
        (internalSetFiniteFreeMap_mem_cumulativeHierarchy_omega shift hK))

theorem IsInternalSetFormula.finiteSyntacticShift {K p : V} (hK : K ∈ (ω : V))
    (hp : IsInternalSetFormula K (0 : V) p) :
    IsInternalSetFormula (succ K) (0 : V) (internalSetFiniteSyntacticShift K p) :=
  hp.subst zero_mem_ω (IsInternalAssignment.empty (internalSetTerms (succ K) (0 : V))).2
    (internalSetFiniteFreeShiftMap_mem_function hK zero_mem_ω)

theorem IsInternalSetFormula.finiteSyntacticFree {K p : V} (hK : K ∈ (ω : V))
    (hp : IsInternalSetFormula K (1 : V) p) :
    IsInternalSetFormula (succ K) (0 : V) (internalSetFiniteSyntacticFree K p) := by
  apply hp.subst zero_mem_ω _ (internalSetFiniteFreeShiftMap_mem_function hK zero_mem_ω)
  apply internalSetBoundSingletonMap_mem_function_of_term
  exact isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,by
    letI := IsOrdinal.nat hK
    have hZero : (∅ : V) ∈ succ K :=
      IsOrdinal.empty_mem_iff_nonempty.mpr ⟨K,mem_succ_self K⟩
    simpa only [zero_def] using hZero⟩

theorem IsInternalSetFormula.finiteSyntacticSubst {K t p : V} (_hK : K ∈ (ω : V))
    (hp : IsInternalSetFormula K (1 : V) p) (ht : IsInternalSetTerm K (0 : V) t) :
    IsInternalSetFormula K (0 : V) (internalSetFiniteSyntacticSubst K t p) :=
  hp.subst zero_mem_ω (internalSetBoundSingletonMap_mem_function_of_term ht)
    (internalSetFiniteFreeIdentityMap_mem_function zero_mem_ω (subset_refl K))

/-- Restricting the free action to a sufficient finite source context
does not change the native result, including under native binders. -/
theorem internalSetFiniteSyntacticShift_eq {K p : V} (hK : K ∈ (ω : V))
    (hp : IsInternalSetFormula K (0 : V) p) :
    internalSetFiniteSyntacticShift K p = internalSetSyntacticShift p := by
  apply internalSetSubst_eq_of_agree hp zero_mem_ω zero_mem_ω
    (IsInternalAssignment.empty (internalSetTerms (succ K) (0 : V))).2
    (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
    (internalSetFiniteFreeShiftMap_mem_function hK zero_mem_ω)
    internalSetFreeShiftMap_mem_function (subset_refl K) (IsOrdinal.ω.transitive K hK)
  · intro i _hi
    rfl
  · exact fun i hi ↦ internalSetFiniteFreeShiftMap_agrees hK hi

theorem internalSetFiniteSyntacticFree_eq {K p : V} (hK : K ∈ (ω : V))
    (hp : IsInternalSetFormula K (1 : V) p) :
    internalSetFiniteSyntacticFree K p = internalSetSyntacticFree p := by
  have hZero : (0 : V) ∈ succ K := by
    letI := IsOrdinal.nat hK
    have he : (∅ : V) ∈ succ K :=
      IsOrdinal.empty_mem_iff_nonempty.mpr ⟨K,mem_succ_self K⟩
    simpa only [zero_def] using he
  apply internalSetSubst_eq_of_agree hp zero_mem_ω zero_mem_ω
    (internalSetBoundSingletonMap_mem_function_of_term
      (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,hZero⟩))
    (internalSetBoundSingletonMap_mem_function
      (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩))
    (internalSetFiniteFreeShiftMap_mem_function hK zero_mem_ω)
    internalSetFreeShiftMap_mem_function (subset_refl K) (IsOrdinal.ω.transitive K hK)
  · intro i _hi
    rfl
  · exact fun i hi ↦ internalSetFiniteFreeShiftMap_agrees hK hi

theorem internalSetFiniteSyntacticSubst_eq {K t p : V} (hK : K ∈ (ω : V))
    (hp : IsInternalSetFormula K (1 : V) p) (ht : IsInternalSetTerm K (0 : V) t) :
    internalSetFiniteSyntacticSubst K t p = internalSetSyntacticSubst t p := by
  apply internalSetSubst_eq_of_agree hp zero_mem_ω zero_mem_ω
    (internalSetBoundSingletonMap_mem_function_of_term ht)
    (internalSetBoundSingletonMap_mem_function (ht.mono_free (IsOrdinal.ω.transitive K hK)))
    (internalSetFiniteFreeIdentityMap_mem_function zero_mem_ω (subset_refl K))
    internalSetFreeIdentityMap_mem_function (subset_refl K) (IsOrdinal.ω.transitive K hK)
  · intro i _hi
    rfl
  · exact fun i hi ↦ internalSetFiniteFreeIdentityMap_agrees hK hi

/-- A shifted index witness, when needed, is bounded by explicit support. -/
def boundedInternalSetFiniteFreeValueGraph (shift : Bool)
    (t i C : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  if shift then membershipBex C
    (boundedInsertGraph #0 (Rew.bShift i) (Rew.bShift i) ⋏
      boundedTaggedKPairGraph 1 (Rew.bShift t) #0)
  else boundedTaggedKPairGraph 1 t i

theorem boundedInternalSetFiniteFreeValueGraph_membershipBounded (shift : Bool)
    (t i C : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetFiniteFreeValueGraph shift t i C) := by
  cases shift
  · exact boundedTaggedKPairGraph_membershipBounded _ _ _
  · exact .bex C (.and (boundedInsertGraph_membershipBounded _ _ _)
      (boundedTaggedKPairGraph_membershipBounded _ _ _))

/-- Complete finite-source map verification: neither junk rows nor missing
rows are allowed. The Boolean selects a fixed syntax, not a native bound. -/
def boundedInternalSetFiniteFreeMapGraph (shift : Bool)
    (f K C : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedFunctionGraph f K C ⋏
    membershipBall K (membershipBall (Rew.bShift C)
      (boundedPairMemGraph (Rew.bShift (Rew.bShift f)) #1 #0 ➝
        boundedInternalSetFiniteFreeValueGraph shift #0 #1 (Rew.bShift (Rew.bShift C))))

theorem boundedInternalSetFiniteFreeMapGraph_membershipBounded (shift : Bool)
    (f K C : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetFiniteFreeMapGraph shift f K C) :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.ball K (.ball _ ((boundedPairMemGraph_membershipBounded _ _ _).imp
      (boundedInternalSetFiniteFreeValueGraph_membershipBounded _ _ _ _))))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalSetFiniteFreeValueGraph_iff (shift : Bool)
    (t i C : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetFiniteFreeValueGraph shift t i C) ↔
      (if shift then succ (i.valm V e ε) ∈ C.valm V e ε else True) ∧
        t.valm V e ε = internalSetFvar (internalSetFiniteFreeIndex shift (i.valm V e ε)) := by
  cases shift <;> simp [boundedInternalSetFiniteFreeValueGraph,
    eval_boundedInsertGraph_iff,eval_boundedTaggedKPairGraph_iff,
    internalSetFiniteFreeIndex,internalSetFvar,SetTheory.succ]

theorem eval_boundedInternalSetFiniteFreeMapGraph_iff (shift : Bool)
    (f K C : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetFiniteFreeMapGraph shift f K C) ↔
      f.valm V e ε = internalSetFiniteFreeMap shift (K.valm V e ε) ∧
        ∀ i ∈ K.valm V e ε,
          internalSetFvar (internalSetFiniteFreeIndex shift i) ∈ C.valm V e ε ∧
            (if shift then succ i ∈ C.valm V e ε else True) := by
  have hRaw : Semiformula.Evalm V e ε (boundedInternalSetFiniteFreeMapGraph shift f K C) ↔
      f.valm V e ε ∈ C.valm V e ε ^ K.valm V e ε ∧
        ∀ i ∈ K.valm V e ε, ∀ t ∈ C.valm V e ε,
          ⟨i,t⟩ₖ ∈ f.valm V e ε →
            (if shift then succ i ∈ C.valm V e ε else True) ∧
              t = internalSetFvar (internalSetFiniteFreeIndex shift i) := by
    simp [boundedInternalSetFiniteFreeMapGraph,eval_boundedFunctionGraph_iff,
      eval_boundedInternalSetFiniteFreeValueGraph_iff]
  rw [hRaw]
  constructor
  · rintro ⟨hf,hEach⟩
    have hValues (i : V) (hi : i ∈ K.valm V e ε) :
        (f.valm V e ε) ‘ i = internalSetFvar (internalSetFiniteFreeIndex shift i) ∧
          internalSetFvar (internalSetFiniteFreeIndex shift i) ∈ C.valm V e ε ∧
            (if shift then succ i ∈ C.valm V e ε else True) := by
      obtain ⟨t,ht,_hUnique⟩ := exists_unique_of_mem_function hf i hi
      have htC : t ∈ C.valm V e ε :=
        (kpair_mem_iff.mp (subset_prod_of_mem_function hf _ ht)).2
      obtain ⟨hs,he⟩ := hEach i hi t htC ht
      exact ⟨(value_eq_of_kpair_mem hf ht).trans he,he ▸ htC,hs⟩
    refine ⟨?_,fun i hi ↦ (hValues i hi).2⟩
    apply mem_ext_iff.mpr
    intro p
    constructor
    · intro hp
      obtain ⟨i,hi,t,_ht,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf p hp)
      exact kpair_mem_internalSetFiniteFreeMap.mpr
        ⟨hi,(value_eq_of_kpair_mem hf hp).symm.trans (hValues i hi).1⟩
    · intro hp
      obtain ⟨i,hi,rfl⟩ := mem_internalSetFiniteFreeMap.mp hp
      rw [← (hValues i hi).1]
      obtain ⟨t,ht,_hUnique⟩ := exists_unique_of_mem_function hf i hi
      simpa only [value_eq_of_kpair_mem hf ht] using ht
  · rintro ⟨hEq,hBounds⟩
    rw [hEq]
    constructor
    · apply mem_function.intro
      · intro p hp
        obtain ⟨i,hi,rfl⟩ := mem_internalSetFiniteFreeMap.mp hp
        exact kpair_mem_iff.mpr ⟨hi,(hBounds i hi).1⟩
      · intro i hi
        exact ⟨internalSetFvar (internalSetFiniteFreeIndex shift i),
          kpair_mem_internalSetFiniteFreeMap.mpr ⟨hi,rfl⟩,
          fun t ht ↦ (kpair_mem_internalSetFiniteFreeMap.mp ht).2⟩
    · intro i hi t _ht hp
      exact ⟨(hBounds i hi).2,(kpair_mem_internalSetFiniteFreeMap.mp hp).2⟩

theorem boundedInternalSetFiniteFreeMapGraph_mono_support (shift : Bool)
    {f K C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![f,K,C] (boundedInternalSetFiniteFreeMapGraph shift #0 #1 #2)) :
    V ⊧/![f,K,D] (boundedInternalSetFiniteFreeMapGraph shift #0 #1 #2) := by
  have hSem := (eval_boundedInternalSetFiniteFreeMapGraph_iff shift #0 #1 #2 _ Empty.elim).mp h
  apply (eval_boundedInternalSetFiniteFreeMapGraph_iff shift #0 #1 #2 _ Empty.elim).mpr
  refine ⟨hSem.1,?_⟩
  intro i hi
  refine ⟨hCD _ (hSem.2 i hi).1,?_⟩
  cases shift
  · trivial
  · exact hCD _ (hSem.2 i hi).2

theorem exists_hf_boundedInternalSetFiniteFreeMapGraph (shift : Bool) {K : V}
    (hK : K ∈ (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetFiniteFreeMap shift K,K,C]
        (boundedInternalSetFiniteFreeMapGraph shift #0 #1 #2) := by
  let I := classFunctionRestriction (internalSetFiniteFreeIndex shift)
    (internalSetFiniteFreeIndex.definable shift) K
  have hI : I ∈ cumulativeHierarchy (ω : V) := by
    apply classFunctionRestriction_mem_cumulativeHierarchy_omega _ _
      (mem_cumulativeHierarchy_omega_of_mem_omega hK)
    intro i hi
    have hiω := IsOrdinal.ω.transitive K hK i hi
    cases shift
    · exact mem_cumulativeHierarchy_omega_of_mem_omega hiω
    · exact mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hiω)
  let C := range (internalSetFiniteFreeMap shift K) ∪ range I
  refine ⟨C,isLimitOrdinal_omega.union_mem_cumulativeHierarchy
    (IsOrdinal.ω.range_mem_cumulativeHierarchy
      (internalSetFiniteFreeMap_mem_cumulativeHierarchy_omega shift hK))
    (IsOrdinal.ω.range_mem_cumulativeHierarchy hI),?_⟩
  apply (eval_boundedInternalSetFiniteFreeMapGraph_iff shift #0 #1 #2 _ Empty.elim).mpr
  refine ⟨rfl,?_⟩
  intro i hi
  refine ⟨mem_union_iff.mpr (.inl (mem_range_of_kpair_mem
    (kpair_mem_internalSetFiniteFreeMap.mpr ⟨hi,rfl⟩))),?_⟩
  cases shift
  · trivial
  · exact mem_union_iff.mpr (.inr (mem_range_of_kpair_mem
      (kpair_mem_classFunctionRestriction.mpr ⟨hi,rfl⟩)))

end LO.FirstOrder.SetTheory
