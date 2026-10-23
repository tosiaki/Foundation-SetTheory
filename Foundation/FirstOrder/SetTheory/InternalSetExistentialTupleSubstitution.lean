module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionOpening
public import Foundation.FirstOrder.SetTheory.InternalSetTaitQuantifierClosure
public import Foundation.FirstOrder.SetTheory.InternalAssignmentQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Prepend a zero-context term to a native simultaneous substitution.
The graph is the existing bounded de Bruijn assignment prepend. -/
noncomputable def internalSetBoundCons (n t b : V) : V :=
  assignmentPrepend (internalSetTerms (ω : V) (0 : V)) n t b

instance internalSetBoundCons.definable :
    ℒₛₑₜ-function₃[V] internalSetBoundCons := by
  unfold internalSetBoundCons
  exact Language.DefinableFunction₄.comp (F := assignmentPrepend)
    (Language.DefinableFunction.const (internalSetTerms (ω : V) (0 : V)))
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1)
    (Language.DefinableFunction.projection 2)

theorem internalSetBoundCons_mem_function {n t b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetBoundCons n t b ∈ internalSetTerms (ω : V) (0 : V) ^ succ n :=
  (IsInternalAssignment.prepend ⟨hn,hb⟩ (mem_internalSetTerms.mpr ht)).2

theorem internalSetBoundCons_zero {n t b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    (internalSetBoundCons n t b) ‘ (0 : V) = t :=
  assignmentPrepend_zero ⟨hn,hb⟩ (mem_internalSetTerms.mpr ht)

theorem internalSetBoundCons_succ {n t b i : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hi : i ∈ n) :
    (internalSetBoundCons n t b) ‘ (succ i) = b ‘ i :=
  assignmentPrepend_succ ⟨hn,hb⟩ (mem_internalSetTerms.mpr ht) hi

/-- Fixed external tuple notation agrees literally with the native cons;
this does not identify arbitrary native naturals with external ones. -/
theorem internalSetBoundCons_quoteAssignment (n : ℕ) (t : V) (b : Fin n → V) :
    internalSetBoundCons (n : V) t
      (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b) =
      quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) (t :> b) := rfl

private theorem termSubst_zero_eq_self {t s : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetTermSubst (internalSetBoundSingletonMap s) internalSetFreeIdentityMap t = t := by
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨x,hx,rfl⟩
  · simp only [zero_def,not_mem_empty] at hi
  · rw [internalSetTermSubst_fvar,internalSetFreeIdentityMap_value hx]

private theorem termShift_zero_eq_self {t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) : internalSetTermShift t = t := by
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨x,_hx,rfl⟩
  · simp only [zero_def,not_mem_empty] at hi
  · exact internalSetTermShift_fvar x

variable [V ⊧ₘ* 𝗭𝗙]

/-- Instantiating the body of a simultaneous substituted existential is
exactly simultaneous substitution by the cons tuple. The proof fuses
native substitution at independently chosen depths 1, 0 and 0. -/
theorem internalSetSyntacticSubst_substBody {n p b t : V}
    (hp : IsInternalSetFormula (ω : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSyntacticSubst t
        (internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V) p) =
      internalSetSubst (ω : V) 0 (internalSetBoundCons n t b) internalSetFreeIdentityMap p := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hLift := internalSetBoundLift_mem_function hn zero_mem_ω hb
  have hShift := internalSetShiftMap_mem_function (internalSetFreeIdentityMap_mem_function (V := V))
  have hCompose : InternalSetSubstMapsComposeOn
      (ω : V) (succ n) (ω : V) (1 : V)
      (internalSetBoundLift (ω : V) 0 b)
      (internalSetShiftMap (ω : V) 0 internalSetFreeIdentityMap) ω
      (ω : V) 0 (internalSetBoundSingletonMap t) internalSetFreeIdentityMap ω
      0 (internalSetBoundCons n t b) internalSetFreeIdentityMap ω := by
    refine ⟨ofNat_mem_ω 1,zero_mem_ω,zero_mem_ω,?_,?_,
      internalSetBoundSingletonMap_mem_function ht,internalSetFreeIdentityMap_mem_function,
      internalSetBoundCons_mem_function hn hb ht,internalSetFreeIdentityMap_mem_function,
      subset_refl _,subset_refl _,subset_refl _,?_,?_⟩
    · simpa only [num_succ_def,cast_zero_def] using hLift
    · simpa only [num_succ_def,cast_zero_def] using hShift
    · intro i hi
      rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j,hj,rfl⟩
      · rw [internalSetBoundLift_zero hn zero_mem_ω hb,internalSetTermSubst_bvar,
          internalSetBoundSingletonMap_value,internalSetBoundCons_zero hn hb ht]
      · have hjTerm : IsInternalSetTerm (ω : V) (0 : V) (b ‘ j) :=
          mem_internalSetTerms.mp (range_subset_of_mem_function hb _ (value_mem_range hb hj))
        rw [internalSetBoundLift_succ hn zero_mem_ω hb hj,
          termShift_zero_eq_self hjTerm,termSubst_zero_eq_self hjTerm,
          internalSetBoundCons_succ hn hb ht hj]
    · intro x hx
      rw [internalSetShiftMap_value internalSetFreeIdentityMap_mem_function hx,
        internalSetFreeIdentityMap_value hx,internalSetTermShift_fvar,
        internalSetTermSubst_fvar,internalSetFreeIdentityMap_value hx]
  change internalSetSubstAt (ω : V) 0 (internalSetBoundSingletonMap t) internalSetFreeIdentityMap 0
      (internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V) p) =
    internalSetSubstAt (ω : V) 0 (internalSetBoundCons n t b) internalSetFreeIdentityMap 0 p
  apply internalSetSubstAt_comp (D₁ := (ω : V)) (D₂ := (ω : V)) (D₃ := (ω : V))
    hp (ofNat_mem_ω 1) zero_mem_ω zero_mem_ω
  simpa only [num_succ_def,cast_zero_def,
    internalSetSubstContextAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstBoundAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstFreeAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero]
    using hCompose

/-- Existential introduction after simultaneous substitution, with an
arbitrary native context and native body, term and tuple. -/
theorem InternalSetTaitProvable.exs_intro_subst {T Γ n p b t : V}
    (hp : IsInternalSetFormula (ω : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 (internalSetBoundCons n t b) internalSetFreeIdentityMap p) Γ)) :
    InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (internalSetExs p)) Γ) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hExs : IsInternalSetFormula (ω : V) n (internalSetExs p) :=
    isInternalSetFormula_exs_iff.mpr ⟨hn,hp⟩
  have hSub := hExs.subst zero_mem_ω hb internalSetFreeIdentityMap_mem_function
  have hEq : internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (internalSetExs p) =
      internalSetExs (internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V) p) := by
    unfold internalSetSubst
    simpa only [num_succ_def,cast_zero_def] using internalSetSubstAt_exs (Y := (ω : V))
      (m := (0 : V)) (b := b) (f := internalSetFreeIdentityMap) (p := p) zero_mem_ω
  rw [hEq] at hSub ⊢
  have hBody := (isInternalSetFormula_exs_iff.mp hSub).2
  apply InternalSetTaitProvable.exs_intro_context (by simpa only [num_succ_def,cast_zero_def] using hBody) ht hΓ
  simpa only [internalSetSyntacticSubst_substBody hp hb ht] using h

/-- Convenience form for fixed external arity; the formula itself and
its native proof can still be internally nonstandard. -/
theorem InternalSetTaitProvable.exs_intro_subst_quote {T Γ p t : V} {n : ℕ} {b : Fin n → V}
    (hp : IsInternalSetFormula (ω : V) ((n + 1 : ℕ) : V) p)
    (hb : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (b i))
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T (insert (internalSetSubst (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) (t :> b))
      internalSetFreeIdentityMap p) Γ)) :
    InternalSetTaitProvable T (insert (internalSetSubst (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b)
      internalSetFreeIdentityMap (internalSetExs p)) Γ) := by
  apply InternalSetTaitProvable.exs_intro_subst hp
    (quoteInternalAssignment_valid b (fun i ↦ mem_internalSetTerms.mpr (hb i))).2 ht hΓ
  simpa only [internalSetBoundCons_quoteAssignment] using h

end LO.FirstOrder.SetTheory
