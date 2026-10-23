module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionComposition
public import Foundation.FirstOrder.SetTheory.InternalSetSyntacticOperations

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Apply a raw term action pointwise on the actual domain of a native
map. Replacement supplies the map without any external enumeration. -/
noncomputable def internalSetTermSubstMap (b f g : V) : V :=
  classFunctionRestriction (fun i ↦ internalSetTermSubst b f (g ‘ i))
    (by definability) (domain g)

instance internalSetTermSubstMap.definable :
    ℒₛₑₜ-function₃[V] internalSetTermSubstMap := by
  have hd : ℒₛₑₜ-relation₄[V] (fun u b f g ↦ ∀ p,
      p ∈ u ↔ ∃ i ∈ domain g, p = ⟨i, internalSetTermSubst b f (g ‘ i)⟩ₖ) := by
    definability
  apply hd.of_iff
  intro e
  simp only [mem_ext_iff,internalSetTermSubstMap,mem_classFunctionRestriction]
  rfl

theorem mem_internalSetTermSubstMap {b f g p : V} :
    p ∈ internalSetTermSubstMap b f g ↔
      ∃ i ∈ domain g, p = ⟨i, internalSetTermSubst b f (g ‘ i)⟩ₖ :=
  mem_classFunctionRestriction

@[simp] theorem kpair_mem_internalSetTermSubstMap {b f g i t : V} :
    ⟨i,t⟩ₖ ∈ internalSetTermSubstMap b f g ↔
      i ∈ domain g ∧ t = internalSetTermSubst b f (g ‘ i) :=
  kpair_mem_classFunctionRestriction

instance internalSetTermSubstMap.isFunction (b f g : V) :
    IsFunction (internalSetTermSubstMap b f g) := classFunctionRestriction.isFunction _ _ _

@[simp] theorem internalSetTermSubstMap_domain (b f g : V) :
    domain (internalSetTermSubstMap b f g) = domain g := domain_classFunctionRestriction _ _ _

theorem internalSetTermSubstMap_value {b f g i : V} (hi : i ∈ domain g) :
    (internalSetTermSubstMap b f g) ‘ i = internalSetTermSubst b f (g ‘ i) :=
  value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_internalSetTermSubstMap.mpr ⟨hi,rfl⟩)

theorem internalSetTermSubstMap_mem_function {X n Y m b f g D : V}
    (hg : g ∈ internalSetTerms X n ^ D)
    (hb : b ∈ internalSetTerms Y m ^ n) (hf : f ∈ internalSetTerms Y m ^ X) :
    internalSetTermSubstMap b f g ∈ internalSetTerms Y m ^ D := by
  have hDom := domain_eq_of_mem_function hg
  have hTerm (i : V) (hi : i ∈ D) :
      IsInternalSetTerm Y m (internalSetTermSubst b f (g ‘ i)) :=
    (mem_internalSetTerms.mp (range_subset_of_mem_function hg _
      (value_mem_range hg hi))).subst hb hf
  apply mem_function.intro
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_internalSetTermSubstMap.mp hp
    exact kpair_mem_iff.mpr ⟨hDom ▸ hi,mem_internalSetTerms.mpr (hTerm i (hDom ▸ hi))⟩
  · intro i hi
    refine ⟨internalSetTermSubst b f (g ‘ i),
      kpair_mem_internalSetTermSubstMap.mpr ⟨hDom.symm ▸ hi,rfl⟩,?_⟩
    intro t ht
    exact (kpair_mem_internalSetTermSubstMap.mp ht).2

/-- Shift free names in a zero-context term. This is deliberately
different from internalSetTermShift, which shifts bound indices. -/
noncomputable def internalSetTermFreeShift (t : V) : V :=
  internalSetTermSubst ∅ internalSetFreeShiftMap t

instance internalSetTermFreeShift.definable :
    ℒₛₑₜ-function₁[V] internalSetTermFreeShift := by
  unfold internalSetTermFreeShift
  exact Language.DefinableFunction₃.comp (F := internalSetTermSubst)
    (Language.DefinableFunction.const (∅ : V))
    (Language.DefinableFunction.const (internalSetFreeShiftMap : V))
    (Language.DefinableFunction.projection 0)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetTermFreeShift_fvar {i : V} (hi : i ∈ (ω : V)) :
    internalSetTermFreeShift (internalSetFvar i) = internalSetFvar (succ i) := by
  rw [internalSetTermFreeShift,internalSetTermSubst_fvar,internalSetFreeShiftMap_value hi]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsInternalSetTerm.termFreeShift {t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    IsInternalSetTerm (ω : V) (0 : V) (internalSetTermFreeShift t) := by
  exact ht.subst (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
    internalSetFreeShiftMap_mem_function

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem termSubst_open_shift {t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetTermSubst (internalSetBoundSingletonMap (internalSetFvar (0 : V)))
      internalSetFreeShiftMap (internalSetTermShift t) = internalSetTermFreeShift t := by
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨i,_hi,rfl⟩
  · simp only [zero_def,not_mem_empty] at hi
  · simp only [internalSetTermShift_fvar,internalSetTermSubst_fvar,internalSetTermFreeShift]

/-- Lift a zero-target-context bound action through a binder, and then
open its new bound variable as fresh free name zero. -/
noncomputable def internalSetOpenedBoundMap (b : V) : V :=
  internalSetTermSubstMap (internalSetBoundSingletonMap (internalSetFvar (0 : V)))
    internalSetFreeShiftMap (internalSetBoundLift (ω : V) 0 b)

/-- The matching free action after opening a substituted binder. -/
noncomputable def internalSetOpenedFreeMap (f : V) : V :=
  internalSetTermSubstMap (internalSetBoundSingletonMap (internalSetFvar (0 : V)))
    internalSetFreeShiftMap (internalSetShiftMap (ω : V) 0 f)

instance internalSetOpenedBoundMap.definable :
    ℒₛₑₜ-function₁[V] internalSetOpenedBoundMap := by
  unfold internalSetOpenedBoundMap
  definability

instance internalSetOpenedFreeMap.definable :
    ℒₛₑₜ-function₁[V] internalSetOpenedFreeMap := by
  unfold internalSetOpenedFreeMap
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fresh_bound_map_mem_function :
    internalSetBoundSingletonMap (internalSetFvar (0 : V)) ∈
      internalSetTerms (ω : V) (0 : V) ^ (1 : V) :=
  internalSetBoundSingletonMap_mem_function
    (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩)

theorem internalSetOpenedBoundMap_mem_function {n b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    internalSetOpenedBoundMap b ∈ internalSetTerms (ω : V) (0 : V) ^ succ n := by
  apply internalSetTermSubstMap_mem_function
    (internalSetBoundLift_mem_function hn zero_mem_ω hb)
  · simpa only [num_succ_def,cast_zero_def] using (fresh_bound_map_mem_function (V := V))
  · exact internalSetFreeShiftMap_mem_function

theorem internalSetOpenedFreeMap_mem_function {D f : V}
    (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ D) :
    internalSetOpenedFreeMap f ∈ internalSetTerms (ω : V) (0 : V) ^ D := by
  apply internalSetTermSubstMap_mem_function (internalSetShiftMap_mem_function hf)
  · simpa only [num_succ_def,cast_zero_def] using (fresh_bound_map_mem_function (V := V))
  · exact internalSetFreeShiftMap_mem_function

theorem internalSetOpenedBoundMap_zero {n b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    (internalSetOpenedBoundMap b) ‘ (0 : V) = internalSetFvar (0 : V) := by
  have hLift := internalSetBoundLift_mem_function hn zero_mem_ω hb
  have hZero : (0 : V) ∈ succ n := by
    letI := IsOrdinal.nat hn
    have hh : (∅ : V) ∈ succ n :=
      IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
    simpa only [zero_def] using hh
  rw [internalSetOpenedBoundMap,internalSetTermSubstMap_value
    ((domain_eq_of_mem_function hLift).symm ▸ hZero),
    internalSetBoundLift_zero hn zero_mem_ω hb,internalSetTermSubst_bvar,
    internalSetBoundSingletonMap_value]

theorem internalSetOpenedBoundMap_succ {n b i : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hi : i ∈ n) :
    (internalSetOpenedBoundMap b) ‘ (succ i) = internalSetTermFreeShift (b ‘ i) := by
  have hLift := internalSetBoundLift_mem_function hn zero_mem_ω hb
  have hSucc : succ i ∈ succ n := by
    letI := IsOrdinal.nat hn
    letI := IsOrdinal.of_mem hi
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem hi))
  rw [internalSetOpenedBoundMap,internalSetTermSubstMap_value
    ((domain_eq_of_mem_function hLift).symm ▸ hSucc),
    internalSetBoundLift_succ hn zero_mem_ω hb hi]
  exact termSubst_open_shift (mem_internalSetTerms.mp
    (range_subset_of_mem_function hb _ (value_mem_range hb hi)))

theorem internalSetOpenedFreeMap_value {D f x : V}
    (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ D) (hx : x ∈ D) :
    (internalSetOpenedFreeMap f) ‘ x = internalSetTermFreeShift (f ‘ x) := by
  have hShift := internalSetShiftMap_mem_function hf
  rw [internalSetOpenedFreeMap,internalSetTermSubstMap_value
    ((domain_eq_of_mem_function hShift).symm ▸ hx),internalSetShiftMap_value hf hx]
  exact termSubst_open_shift (mem_internalSetTerms.mp
    (range_subset_of_mem_function hf _ (value_mem_range hf hx)))

/-- The fresh-variable body of a substituted quantifier is exactly the
simultaneous substitution by the opened maps. All contexts and syntax
are native, including internally nonstandard contexts and formulas. -/
theorem internalSetSyntacticFree_substBody {n p b f : V}
    (hp : IsInternalSetFormula (ω : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V)) :
    internalSetSyntacticFree (internalSetSubstAt (ω : V) 0 b f (1 : V) p) =
      internalSetSubst (ω : V) 0 (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f) p := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hLift := internalSetBoundLift_mem_function hn zero_mem_ω hb
  have hShift := internalSetShiftMap_mem_function hf
  have hCompose : InternalSetSubstMapsComposeOn
      (ω : V) (succ n) (ω : V) (1 : V)
      (internalSetBoundLift (ω : V) 0 b) (internalSetShiftMap (ω : V) 0 f) ω
      (ω : V) 0 (internalSetBoundSingletonMap (internalSetFvar (0 : V))) internalSetFreeShiftMap ω
      0 (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f) ω := by
    refine ⟨ofNat_mem_ω 1,zero_mem_ω,zero_mem_ω,?_,?_,fresh_bound_map_mem_function,
      internalSetFreeShiftMap_mem_function,internalSetOpenedBoundMap_mem_function hn hb,
      internalSetOpenedFreeMap_mem_function hf,subset_refl _,subset_refl _,subset_refl _,?_,?_⟩
    · simpa only [num_succ_def,cast_zero_def] using hLift
    · simpa only [num_succ_def,cast_zero_def] using hShift
    · intro i hi
      exact (internalSetTermSubstMap_value
        ((domain_eq_of_mem_function hLift).symm ▸ hi)).symm
    · intro x hx
      exact (internalSetTermSubstMap_value
        ((domain_eq_of_mem_function hShift).symm ▸ hx)).symm
  change internalSetSubstAt (ω : V) 0
      (internalSetBoundSingletonMap (internalSetFvar (0 : V))) internalSetFreeShiftMap 0
      (internalSetSubstAt (ω : V) 0 b f (1 : V) p) =
    internalSetSubstAt (ω : V) 0 (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f) 0 p
  apply internalSetSubstAt_comp (D₁ := (ω : V)) (D₂ := (ω : V)) (D₃ := (ω : V))
    hp (ofNat_mem_ω 1) zero_mem_ω zero_mem_ω
  simpa only [num_succ_def,cast_zero_def,
    internalSetSubstContextAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstBoundAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstFreeAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero]
    using hCompose

/-- Raw constructor equalities identify the free-name term action used
when shifting actual equality-premise proofs. -/
theorem internalSetSyntacticShift_rel (r t u : V) :
    internalSetSyntacticShift (internalSetRel r t u) =
      internalSetRel r (internalSetTermFreeShift t) (internalSetTermFreeShift u) := by
  simpa only [internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero] using
    (internalSetSubstAt_rel (Y := (ω : V)) (m := (0 : V)) (b := (∅ : V))
      (f := (internalSetFreeShiftMap : V)) (k := (0 : V)) (r := r) (t := t) (u := u) zero_mem_ω)

theorem internalSetSyntacticShift_nrel (r t u : V) :
    internalSetSyntacticShift (internalSetNRel r t u) =
      internalSetNRel r (internalSetTermFreeShift t) (internalSetTermFreeShift u) := by
  simpa only [internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero] using
    (internalSetSubstAt_nrel (Y := (ω : V)) (m := (0 : V)) (b := (∅ : V))
      (f := (internalSetFreeShiftMap : V)) (k := (0 : V)) (r := r) (t := t) (u := u) zero_mem_ω)

end LO.FirstOrder.SetTheory
