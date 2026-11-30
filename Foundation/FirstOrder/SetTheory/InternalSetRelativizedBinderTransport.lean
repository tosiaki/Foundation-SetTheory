module

public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedContextQuantifiers
public import Foundation.FirstOrder.SetTheory.InternalSetRelativizationSubstitution
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionOpening

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Opening after substituting at the first binder works for any source
free-name domain X, including the empty or internally finite domains. -/
theorem internalSetSyntacticFree_substBody_on {X n p b f : V}
    (hp : IsInternalSetFormula X (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ X) :
    internalSetSyntacticFree (internalSetSubstAt (ω : V) 0 b f (1 : V) p) =
      internalSetSubst (ω : V) 0 (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f) p := by
  have hn := IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hLift := internalSetBoundLift_mem_function hn zero_mem_ω hb
  have hShift := internalSetShiftMap_mem_function hf
  have ht : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  have hCompose : InternalSetSubstMapsComposeOn
      X (succ n) (ω : V) (1 : V)
      (internalSetBoundLift (ω : V) 0 b) (internalSetShiftMap (ω : V) 0 f) X
      (ω : V) 0 (internalSetBoundSingletonMap (internalSetFvar (0 : V))) internalSetFreeShiftMap ω
      0 (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f) X := by
    refine ⟨ofNat_mem_ω 1,zero_mem_ω,zero_mem_ω,?_,?_,internalSetBoundSingletonMap_mem_function ht,
      internalSetFreeShiftMap_mem_function,internalSetOpenedBoundMap_mem_function hn hb,
      internalSetOpenedFreeMap_mem_function hf,subset_refl _,subset_refl _,subset_refl _,?_,?_⟩
    · simpa only [num_succ_def,cast_zero_def] using hLift
    · simpa only [num_succ_def,cast_zero_def] using hShift
    · intro i hi
      exact (internalSetTermSubstMap_value ((domain_eq_of_mem_function hLift).symm ▸ hi)).symm
    · intro x hx
      exact (internalSetTermSubstMap_value ((domain_eq_of_mem_function hShift).symm ▸ hx)).symm
  apply internalSetSubstAt_comp (D₁ := X) (D₂ := (ω : V)) (D₃ := X)
    hp (ofNat_mem_ω 1) zero_mem_ω zero_mem_ω
  simpa only [num_succ_def,cast_zero_def,
    internalSetSubstContextAt_succ _ _ _ _ zero_mem_ω,internalSetSubstBoundAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstFreeAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero] using hCompose

/-- The matrix behind the guarded quantifier after the outer substitution.
The outer maps are lifted once; the guard itself has no free names. -/
noncomputable def internalSetRelativizedBinderBody (G b f p : V) : V :=
  internalSetRelativize G (internalSetSubstAt (ω : V) 0 b f (1 : V) p)

private theorem substBody_typed {X n p b f : V}
    (hp : IsInternalSetFormula X (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ X) :
    IsInternalSetFormula (ω : V) (1 : V) (internalSetSubstAt (ω : V) 0 b f (1 : V) p) := by
  have hn := IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have h := (isInternalSetFormula_all_iff.mpr ⟨hn,hp⟩).subst zero_mem_ω hb hf
  rw [internalSetSubst,internalSetSubstAt_all zero_mem_ω] at h
  exact (isInternalSetFormula_all_iff.mp h).2

theorem internalSetRelativizedBinderBody_formula {X n G b f p : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hp : IsInternalSetFormula X (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ X) :
    IsInternalSetFormula (ω : V) (1 : V) (internalSetRelativizedBinderBody G b f p) :=
  (substBody_typed hp hb hf).relativize (hG.mono_free (empty_subset _))

/-- The actual open matrix is the inductive target with the eigenvariable
in bound slot zero and all old terms shifted, on the very same guard. -/
theorem internalSetRelativizedBinderBody_open {X n G b f p : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hp : IsInternalSetFormula X (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ X) :
    internalSetSyntacticFree (internalSetRelativizedBinderBody G b f p) =
      internalSetSubst (ω : V) 0 (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f)
        (internalSetRelativize G p) := by
  have hn := IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  rw [internalSetRelativizedBinderBody,internalSetSyntacticFree_relativize (substBody_typed hp hb hf) hG,
    internalSetSyntacticFree_substBody_on hp hb hf,
    internalSetSubst_relativize hp hG zero_mem_ω (ω_succ_closed hn) (internalSetOpenedBoundMap_mem_function hn hb)]

theorem internalSetRelativized_all_subst {X n G b f p : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hp : IsInternalSetFormula X (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    internalSetSubst (ω : V) 0 b f (internalSetRelativize G (internalSetAll p)) =
      internalSetAll (internalSetOr (internalSetNeg G) (internalSetRelativizedBinderBody G b f p)) := by
  have hn := IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  rw [internalSetSubst_relativize (isInternalSetFormula_all_iff.mpr ⟨hn,hp⟩) hG zero_mem_ω hn hb,
    internalSetSubst,internalSetSubstAt_all zero_mem_ω,internalSetRelativize_all]
  rfl

theorem internalSetRelativized_exs_subst {X n G b f p : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hp : IsInternalSetFormula X (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    internalSetSubst (ω : V) 0 b f (internalSetRelativize G (internalSetExs p)) =
      internalSetExs (internalSetAnd G (internalSetRelativizedBinderBody G b f p)) := by
  have hn := IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  rw [internalSetSubst_relativize (isInternalSetFormula_exs_iff.mpr ⟨hn,hp⟩) hG zero_mem_ω hn hb,
    internalSetSubst,internalSetSubstAt_exs zero_mem_ω,internalSetRelativize_exs]
  rfl

namespace InternalSetSignedEquivalenceIn

/-- The child comparison may assume that the fresh variable satisfies G.
The conclusion contains the literal simultaneous substitution at the
original guarded quantifier, rather than a propositionally equivalent target. -/
theorem relativized_all {T Γ X n G b f p q : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hp : IsInternalSetFormula X (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ X)
    (hq : IsInternalSetFormula (ω : V) (1 : V) q) (hΓ : IsInternalSetSequent Γ)
    (ih : InternalSetSignedEquivalenceIn T
      (insert (internalSetNeg (internalSetSyntacticFree G)) (internalSetShiftSequent Γ))
      (internalSetSyntacticFree q)
      (internalSetSubst (ω : V) 0 (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f) (internalSetRelativize G p))) :
    InternalSetSignedEquivalenceIn T Γ (internalSetAll (internalSetOr (internalSetNeg G) q))
      (internalSetSubst (ω : V) 0 b f (internalSetRelativize G (internalSetAll p))) := by
  rw [internalSetRelativized_all_subst hG hp hb]
  apply guarded_all (hG.mono_free (empty_subset _)) hq (internalSetRelativizedBinderBody_formula hG hp hb hf) hΓ
  rwa [internalSetRelativizedBinderBody_open hG hp hb hf]

theorem relativized_exs {T Γ X n G b f p q : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hp : IsInternalSetFormula X (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ X)
    (hq : IsInternalSetFormula (ω : V) (1 : V) q) (hΓ : IsInternalSetSequent Γ)
    (ih : InternalSetSignedEquivalenceIn T
      (insert (internalSetNeg (internalSetSyntacticFree G)) (internalSetShiftSequent Γ))
      (internalSetSyntacticFree q)
      (internalSetSubst (ω : V) 0 (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f) (internalSetRelativize G p))) :
    InternalSetSignedEquivalenceIn T Γ (internalSetExs (internalSetAnd G q))
      (internalSetSubst (ω : V) 0 b f (internalSetRelativize G (internalSetExs p))) := by
  rw [internalSetRelativized_exs_subst hG hp hb]
  apply guarded_exs (hG.mono_free (empty_subset _)) hq (internalSetRelativizedBinderBody_formula hG hp hb hf) hΓ
  rwa [internalSetRelativizedBinderBody_open hG hp hb hf]

end InternalSetSignedEquivalenceIn
end LO.FirstOrder.SetTheory
