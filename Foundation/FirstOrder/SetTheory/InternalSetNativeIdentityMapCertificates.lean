module

public import Foundation.FirstOrder.SetTheory.InternalSetNativeTermMaps
public import Foundation.FirstOrder.SetTheory.InternalSetHFFunctionBounds
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaConstructorsBounded
public import Foundation.FirstOrder.SetTheory.BoundedSetFunctions

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A literal checker for a native tagged identity map. Arguments f,D,R.
The named R is a codomain bound, not asserted to be the exact range.
Every native domain element must have its tagged row in the function. -/
def boundedInternalSetTaggedIdentityMap (tag : ℕ) : Semisentence ℒₛₑₜ 3 :=
  boundedFunctionGraph #0 #1 #2 ⋏
    membershipBall #1 (membershipBex #3
      (boundedTaggedKPairGraph tag #0 #1 ⋏ boundedPairMemGraph #2 #1 #0))

theorem boundedInternalSetTaggedIdentityMap_membershipBounded (tag : ℕ) :
    IsMembershipBounded (boundedInternalSetTaggedIdentityMap tag) :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.ball #1 (.bex #3 (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
      (boundedPairMemGraph_membershipBounded _ _ _))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

@[simp] theorem eval_boundedInternalSetTaggedIdentityMap_iff (tag : ℕ) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetTaggedIdentityMap tag) ↔
      e 0 ∈ (e 2) ^ (e 1) ∧
        ∀ i ∈ e 1, ∃ t ∈ e 2, t = (⟨(tag : V),i⟩ₖ : V) ∧ ⟨i,t⟩ₖ ∈ e 0 := by
  simp [boundedInternalSetTaggedIdentityMap,eval_boundedFunctionGraph_iff,
    eval_boundedTaggedKPairGraph_iff,eval_boundedPairMemGraph_iff]

/-- Enlarging the codomain support keeps every actual production row. -/
theorem boundedInternalSetTaggedIdentityMap_mono_range (tag : ℕ) {f D R S : V}
    (hRS : R ⊆ S)
    (h : V ⊧/![f,D,R] (boundedInternalSetTaggedIdentityMap tag)) :
    V ⊧/![f,D,S] (boundedInternalSetTaggedIdentityMap tag) := by
  obtain ⟨hf,hRows⟩ := (eval_boundedInternalSetTaggedIdentityMap_iff tag _).mp h
  apply (eval_boundedInternalSetTaggedIdentityMap_iff tag _).mpr
  refine ⟨mem_function_of_mem_function_of_subset hf hRS,?_⟩
  intro i hi
  obtain ⟨t,ht,hTag,hRow⟩ := hRows i hi
  exact ⟨t,hRS t ht,hTag,hRow⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- The actual total syntax map on an arbitrary native set domain. -/
noncomputable def internalSetTaggedIdentityMap (tag : ℕ) (D : V) : V :=
  classFunctionRestriction (fun i ↦ (⟨(tag : V),i⟩ₖ : V)) (by definability) D

instance internalSetTaggedIdentityMap.definable (tag : ℕ) :
    ℒₛₑₜ-function₁[V] (internalSetTaggedIdentityMap tag) := by
  have hd : ℒₛₑₜ-relation[V] (fun f D ↦
      ∀ z, z ∈ f ↔ ∃ i ∈ D, z = (⟨i,⟨(tag : V),i⟩ₖ⟩ₖ : V)) := by definability
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff,internalSetTaggedIdentityMap,mem_classFunctionRestriction]
  rfl

@[simp] theorem kpair_mem_internalSetTaggedIdentityMap_iff {tag : ℕ} {D i t : V} :
    ⟨i,t⟩ₖ ∈ internalSetTaggedIdentityMap tag D ↔
      i ∈ D ∧ t = (⟨(tag : V),i⟩ₖ : V) :=
  kpair_mem_classFunctionRestriction

theorem internalSetTaggedIdentityMap_mem_function (tag : ℕ) (D : V) :
    internalSetTaggedIdentityMap tag D ∈ range (internalSetTaggedIdentityMap tag D) ^ D := by
  let G : V → V := fun i ↦ (⟨(tag : V),i⟩ₖ : V)
  have hG : ℒₛₑₜ-function₁[V] G :=
    Language.DefinableFunction₂.comp (F := kpair) (.const (tag : V)) (.projection 0)
  change classFunctionRestriction G hG D ∈ range (classFunctionRestriction G hG D) ^ D
  simpa only [domain_classFunctionRestriction] using
    (classFunctionRestriction.isFunction G hG D).mem_function

/-- Functionhood and the checked native rows determine the whole map.
Neither the domain nor the claimed graph needs to be HF or externally
finite; in particular no native ordinal is decoded as an external index. -/
theorem boundedInternalSetTaggedIdentityMap_sound (tag : ℕ) {f D R : V}
    (h : V ⊧/![f,D,R] (boundedInternalSetTaggedIdentityMap tag)) :
    f = internalSetTaggedIdentityMap tag D := by
  obtain ⟨hf,hRows⟩ := (eval_boundedInternalSetTaggedIdentityMap_iff tag _).mp h
  letI : IsFunction f := IsFunction.of_mem hf
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,t,_ht,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf z hz)
    obtain ⟨u,_hu,hTag,hRow⟩ := hRows i hi
    exact kpair_mem_internalSetTaggedIdentityMap_iff.mpr
      ⟨hi,(IsFunction.unique hz hRow).trans hTag⟩
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_classFunctionRestriction.mp hz
    obtain ⟨t,_ht,hTag,hRow⟩ := hRows i hi
    exact hTag ▸ hRow

theorem boundedInternalSetTaggedIdentityMap_complete (tag : ℕ) (D : V) :
    V ⊧/![internalSetTaggedIdentityMap tag D,D,range (internalSetTaggedIdentityMap tag D)]
      (boundedInternalSetTaggedIdentityMap tag) := by
  apply (eval_boundedInternalSetTaggedIdentityMap_iff tag _).mpr
  refine ⟨internalSetTaggedIdentityMap_mem_function tag D,?_⟩
  intro i hi
  have hRow : (⟨i,⟨(tag : V),i⟩ₖ⟩ₖ : V) ∈ internalSetTaggedIdentityMap tag D :=
    kpair_mem_internalSetTaggedIdentityMap_iff.mpr ⟨hi,rfl⟩
  exact ⟨_,mem_range_of_kpair_mem hRow,rfl,hRow⟩

theorem internalSetTaggedIdentityMap_mem_cumulativeHierarchy_omega (tag : ℕ) {D : V}
    (hD : D ∈ cumulativeHierarchy (ω : V)) :
    internalSetTaggedIdentityMap tag D ∈ cumulativeHierarchy (ω : V) := by
  apply classFunctionRestriction_mem_cumulativeHierarchy_omega _ _ hD
  intro i hi
  exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω tag))
    ((cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive D hD i hi)

theorem internalSetTaggedIdentityMap_range_mem_cumulativeHierarchy_omega (tag : ℕ) {D : V}
    (hD : D ∈ cumulativeHierarchy (ω : V)) :
    range (internalSetTaggedIdentityMap tag D) ∈ cumulativeHierarchy (ω : V) := by
  apply classFunctionRestriction_range_mem_cumulativeHierarchy_omega _ _ hD
  intro i hi
  exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω tag))
    ((cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive D hD i hi)

theorem internalSetBoundIdentity_eq_taggedIdentityMap (D : V) :
    internalSetBoundIdentity D = internalSetTaggedIdentityMap 0 D := by
  ext z
  simp only [internalSetBoundIdentity,internalSetTaggedIdentityMap,
    mem_classFunctionRestriction,internalSetBvar,cast_zero_def]

theorem internalSetFreeIdentity_eq_taggedIdentityMap (D : V) :
    internalSetFreeIdentity D = internalSetTaggedIdentityMap 1 D := by
  ext z
  simp only [internalSetFreeIdentity,internalSetTaggedIdentityMap,
    mem_classFunctionRestriction,internalSetFvar,cast_one_def]

/-- The bound-index identity checker is exact on arbitrary raw domains,
not only on native natural numbers. Grammar is a separate condition. -/
theorem boundedInternalSetBoundIdentityMap_sound {f D R : V}
    (h : V ⊧/![f,D,R] (boundedInternalSetTaggedIdentityMap 0)) :
    f = internalSetBoundIdentity D :=
  (boundedInternalSetTaggedIdentityMap_sound 0 h).trans
    (internalSetBoundIdentity_eq_taggedIdentityMap D).symm

theorem boundedInternalSetFreeIdentityMap_sound {f D R : V}
    (h : V ⊧/![f,D,R] (boundedInternalSetTaggedIdentityMap 1)) :
    f = internalSetFreeIdentity D :=
  (boundedInternalSetTaggedIdentityMap_sound 1 h).trans
    (internalSetFreeIdentity_eq_taggedIdentityMap D).symm

theorem boundedInternalSetBoundIdentityMap_complete (D : V) :
    V ⊧/![internalSetBoundIdentity D,D,range (internalSetBoundIdentity D)]
      (boundedInternalSetTaggedIdentityMap 0) := by
  rw [internalSetBoundIdentity_eq_taggedIdentityMap]
  exact boundedInternalSetTaggedIdentityMap_complete 0 D

theorem boundedInternalSetFreeIdentityMap_complete (D : V) :
    V ⊧/![internalSetFreeIdentity D,D,range (internalSetFreeIdentity D)]
      (boundedInternalSetTaggedIdentityMap 1) := by
  rw [internalSetFreeIdentity_eq_taggedIdentityMap]
  exact boundedInternalSetTaggedIdentityMap_complete 1 D

theorem internalSetBoundIdentity_mem_cumulativeHierarchy_omega {D : V}
    (hD : D ∈ cumulativeHierarchy (ω : V)) :
    internalSetBoundIdentity D ∈ cumulativeHierarchy (ω : V) := by
  rw [internalSetBoundIdentity_eq_taggedIdentityMap]
  exact internalSetTaggedIdentityMap_mem_cumulativeHierarchy_omega 0 hD

theorem internalSetFreeIdentity_mem_cumulativeHierarchy_omega {D : V}
    (hD : D ∈ cumulativeHierarchy (ω : V)) :
    internalSetFreeIdentity D ∈ cumulativeHierarchy (ω : V) := by
  rw [internalSetFreeIdentity_eq_taggedIdentityMap]
  exact internalSetTaggedIdentityMap_mem_cumulativeHierarchy_omega 1 hD

theorem internalSetBoundIdentity_range_mem_cumulativeHierarchy_omega {D : V}
    (hD : D ∈ cumulativeHierarchy (ω : V)) :
    range (internalSetBoundIdentity D) ∈ cumulativeHierarchy (ω : V) := by
  rw [internalSetBoundIdentity_eq_taggedIdentityMap]
  exact internalSetTaggedIdentityMap_range_mem_cumulativeHierarchy_omega 0 hD

theorem internalSetFreeIdentity_range_mem_cumulativeHierarchy_omega {D : V}
    (hD : D ∈ cumulativeHierarchy (ω : V)) :
    range (internalSetFreeIdentity D) ∈ cumulativeHierarchy (ω : V) := by
  rw [internalSetFreeIdentity_eq_taggedIdentityMap]
  exact internalSetTaggedIdentityMap_range_mem_cumulativeHierarchy_omega 1 hD

/-- Actual HF range witnesses suffice for composition with a surrounding
bounded syntax-production certificate. -/
theorem exists_hf_boundedInternalSetBoundIdentityMap {D : V}
    (hD : D ∈ cumulativeHierarchy (ω : V)) :
    ∃ R ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetBoundIdentity D,D,R] (boundedInternalSetTaggedIdentityMap 0) :=
  ⟨range (internalSetBoundIdentity D),internalSetBoundIdentity_range_mem_cumulativeHierarchy_omega hD,
    boundedInternalSetBoundIdentityMap_complete D⟩

theorem exists_hf_boundedInternalSetFreeIdentityMap {D : V}
    (hD : D ∈ cumulativeHierarchy (ω : V)) :
    ∃ R ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetFreeIdentity D,D,R] (boundedInternalSetTaggedIdentityMap 1) :=
  ⟨range (internalSetFreeIdentity D),internalSetFreeIdentity_range_mem_cumulativeHierarchy_omega hD,
    boundedInternalSetFreeIdentityMap_complete D⟩

end LO.FirstOrder.SetTheory

