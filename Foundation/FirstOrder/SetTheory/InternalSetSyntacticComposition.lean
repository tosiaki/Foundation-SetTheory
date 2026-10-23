module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionComposition
public import Foundation.FirstOrder.SetTheory.InternalSetSyntacticOperations

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Opening the body of a shifted quantifier returns exactly the
checker's native fresh-variable body. The source may have arbitrary
native free natural-number names and a nonstandard formula tree. -/
theorem internalSetSyntacticSubst_shiftBody_eq_free {p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    internalSetSyntacticSubst (internalSetFvar (0 : V))
        (internalSetSubstAt (ω : V) 0 ∅ internalSetFreeShiftMap (1 : V) p) =
      internalSetSyntacticFree p := by
  have hEmpty : (∅ : V) ∈ internalSetTerms (ω : V) (0 : V) ^ (0 : V) := by
    simpa only [zero_def] using
      (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
  have hFvar : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  have hBound := internalSetBoundSingletonMap_mem_function hFvar
  have hCompose : InternalSetSubstMapsComposeOn
      (ω : V) (1 : V) (ω : V) (1 : V)
      (internalSetBoundLift (ω : V) 0 ∅) (internalSetShiftMap (ω : V) 0 internalSetFreeShiftMap) ω
      (ω : V) 0 (internalSetBoundSingletonMap (internalSetFvar (0 : V))) internalSetFreeIdentityMap ω
      0 (internalSetBoundSingletonMap (internalSetFvar (0 : V))) internalSetFreeShiftMap ω := by
    refine ⟨ofNat_mem_ω 1,zero_mem_ω,zero_mem_ω,?_,?_,hBound,
      internalSetFreeIdentityMap_mem_function,hBound,internalSetFreeShiftMap_mem_function,
      subset_refl _,subset_refl _,subset_refl _,?_,?_⟩
    · simpa only [num_succ_def,cast_zero_def] using
        internalSetBoundLift_mem_function zero_mem_ω zero_mem_ω hEmpty
    · simpa only [num_succ_def,cast_zero_def] using
        internalSetShiftMap_mem_function internalSetFreeShiftMap_mem_function
    · intro i hi
      have hiZero : i = (0 : V) := by simpa only [one_def,mem_singleton_iff] using hi
      subst i
      rw [internalSetBoundLift_zero zero_mem_ω zero_mem_ω hEmpty,internalSetTermSubst_bvar]
    · intro x hx
      simp only [internalSetShiftMap_value internalSetFreeShiftMap_mem_function hx,
        internalSetFreeShiftMap_value hx,internalSetTermShift_fvar,internalSetTermSubst_fvar,
        internalSetFreeIdentityMap_value (ω_succ_closed hx)]
  change internalSetSubstAt (ω : V) 0 (internalSetBoundSingletonMap (internalSetFvar (0 : V)))
      internalSetFreeIdentityMap 0
      (internalSetSubstAt (ω : V) 0 ∅ internalSetFreeShiftMap (1 : V) p) =
    internalSetSubstAt (ω : V) 0 (internalSetBoundSingletonMap (internalSetFvar (0 : V)))
      internalSetFreeShiftMap 0 p
  apply internalSetSubstAt_comp (D₁ := (ω : V)) (D₂ := (ω : V)) (D₃ := (ω : V))
    hp (ofNat_mem_ω 1) zero_mem_ω zero_mem_ω
  simpa only [num_succ_def,cast_zero_def,
    internalSetSubstContextAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstBoundAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstFreeAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero]
    using hCompose

/-- The body is the actual depth-one substitution, not a simplification
of free-name movement under the quantifier. No grammar guard is needed. -/
theorem internalSetSyntacticShift_all (p : V) :
    internalSetSyntacticShift (internalSetAll p) =
      internalSetAll (internalSetSubstAt (ω : V) 0 ∅ internalSetFreeShiftMap (1 : V) p) := by
  exact internalSetSubstAt_all zero_mem_ω

theorem internalSetSyntacticShift_exs (p : V) :
    internalSetSyntacticShift (internalSetExs p) =
      internalSetExs (internalSetSubstAt (ω : V) 0 ∅ internalSetFreeShiftMap (1 : V) p) := by
  exact internalSetSubstAt_exs zero_mem_ω

end LO.FirstOrder.SetTheory
