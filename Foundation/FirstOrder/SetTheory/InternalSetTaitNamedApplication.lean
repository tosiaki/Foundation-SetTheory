module

public import Foundation.FirstOrder.SetTheory.InternalSetNamedApplication
public import Foundation.FirstOrder.SetTheory.InternalSetTaitClosedGraphCall
public import Foundation.FirstOrder.SetTheory.InternalSetExistentialTupleSubstitution

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem subst_empty_sentence {q : V} (hq : IsInternalSetSentence q) :
    internalSetSubst (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) 0) (![] : Fin 0 → V))
      internalSetFreeIdentityMap q = q := by
  apply internalSetSubst_eq_self hq
  refine ⟨zero_mem_ω,?_,internalSetFreeIdentityMap_mem_function,empty_subset _,?_,?_⟩
  · exact (quoteInternalAssignment_valid ![] (fun i ↦ Fin.elim0 i)).2
  · intro i hi
    simp only [zero_def,not_mem_empty] at hi
  · intro x hx
    exact (not_mem_empty hx).elim

/-- Introduce the literal named-application AST from an actual common
witness and two actual native contextual proofs. No uniqueness premise,
external quotation of either body, or semantic truth-to-proof step is used. -/
theorem InternalSetTaitProvable.apply_intro {T Γ a p t : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Γ))
    (hP : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetApply a p) Γ) := by
  let b : V := quoteInternalAssignment (internalSetTerms (ω : V) 0) ![t]
  have hb : b ∈ internalSetTerms (ω : V) 0 ^ (1 : V) :=
    (quoteInternalAssignment_valid ![t] (by simp [mem_internalSetTerms.mpr ht])).2
  have hValue : b ‘ (0 : V) = t :=
    quoteInternalAssignment_value_fin ![t] (by simp [mem_internalSetTerms.mpr ht]) (0 : Fin 1)
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro q hq; simp [hq])
  have hAc : InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedGraphCall (m := 1) ![0] a)) Γ) := by
    apply InternalSetTaitProvable.closedGraphCall_intro ![0] (b := b) _ ha hb hRefl hSymm hRel
    simpa only [Matrix.cons_val_zero,Fin.val_zero,cast_zero_def,hValue] using hA
  have hPc : InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedGraphCall (m := 1) ![0] p)) Γ) := by
    apply InternalSetTaitProvable.closedGraphCall_intro ![0] (b := b) _ hp hb hRefl hSymm hRel
    simpa only [Matrix.cons_val_zero,Fin.val_zero,cast_zero_def,hValue] using hP
  have hbody : IsInternalSetFormula (ω : V) (1 : V)
      (internalSetAnd (internalSetClosedGraphCall (m := 1) ![0] a)
        (internalSetClosedGraphCall (m := 1) ![0] p)) :=
    (isInternalSetFormula_and_iff.mpr
      ⟨ha.closedGraphCall ![0],hp.closedGraphCall ![0]⟩).mono_free (empty_subset _)
  have hAnd := hAc.and_intro_context hPc
  have hAnd' : InternalSetTaitProvable T (insert (internalSetSubst (ω : V) 0 b
      internalSetFreeIdentityMap (internalSetAnd
        (internalSetClosedGraphCall (m := 1) ![0] a)
        (internalSetClosedGraphCall (m := 1) ![0] p))) Γ) := by
    simpa only [internalSetSubst,internalSetSubstAt_and zero_mem_ω] using hAnd
  have hEx := InternalSetTaitProvable.exs_intro_subst_quote (n := 0) (b := ![])
    hbody (fun i ↦ Fin.elim0 i) ht hΓ hAnd'
  change InternalSetTaitProvable T (insert (internalSetSubst (ω : V) 0
    (quoteInternalAssignment (internalSetTerms (ω : V) 0) (![] : Fin 0 → V))
    internalSetFreeIdentityMap (internalSetApply a p)) Γ) at hEx
  rw [subst_empty_sentence (internalSetApply_sentence ha hp)] at hEx
  exact hEx

/-- Eliminate named application through a genuine fresh-witness case.
The entire side context is shifted exactly as required by the native
eigenvariable rule. The supplied case sees both direct native bodies;
neither a unique denotation nor any truth-reflection premise is assumed. -/
theorem InternalSetTaitProvable.apply_elim {T Γ a p : V}
    (h : InternalSetTaitProvable T (insert (internalSetApply a p) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hCase : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) a))
        (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) p))
          (internalSetShiftSequent Γ)))) :
    InternalSetTaitProvable T Γ := by
  let t : V := internalSetFvar (0 : V)
  let b : V := internalSetBoundSingletonMap t
  let C : V := internalSetClosedGraphCall (m := 1) ![0] a
  let D : V := internalSetClosedGraphCall (m := 1) ![0] p
  let body : V := internalSetAnd C D
  have ht : IsInternalSetTerm (ω : V) (0 : V) t :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  have hb := internalSetBoundSingletonMap_mem_function ht
  have hC : IsInternalSetFormula (∅ : V) (1 : V) C := ha.closedGraphCall ![0]
  have hD : IsInternalSetFormula (∅ : V) (1 : V) D := hp.closedGraphCall ![0]
  have hbody : IsInternalSetFormula (∅ : V) (1 : V) body :=
    isInternalSetFormula_and_iff.mpr ⟨hC,hD⟩
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro q hq; simp [hq])
  have hAf : IsInternalSetOpenFormula (internalSetSyntacticSubst t a) :=
    (ha.mono_free (empty_subset _)).syntacticSubst ht
  have hPf : IsInternalSetOpenFormula (internalSetSyntacticSubst t p) :=
    (hp.mono_free (empty_subset _)).syntacticSubst ht
  let Δ : V := insert (internalSetNeg (internalSetSyntacticFree body))
    (internalSetShiftSequent Γ)
  have hΔ : IsInternalSetSequent Δ := hΓ.shift.insert
    (hbody.mono_free (empty_subset _)).syntacticFree.neg
  have hId : InternalSetTaitProvable T
      (insert (internalSetSyntacticFree body) Δ) :=
    internalSetTaitProvable_closed
      (p := internalSetSyntacticFree body)
      (hΔ.insert (hbody.mono_free (empty_subset _)).syntacticFree)
      (by simp) (by simp [Δ])
  have hOpened : internalSetSyntacticFree body =
      internalSetAnd (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap C)
        (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap D) := by
    rw [internalSetSyntacticFree_eq_subst_of_closed hbody]
    exact internalSetSubstAt_and zero_mem_ω
  rw [hOpened] at hId
  have hAc := hId.and_elim_left_context
  have hPc := hId.and_elim_right_context
  have hA : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst t a) Δ) := by
    have hA' := hAc.closedGraphCall_elim (m := 1) ![0] ha hb hRefl
    simpa only [b,Matrix.cons_val_zero,Fin.val_zero,cast_zero_def,
      internalSetBoundSingletonMap_value] using hA'
  have hP : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst t p) Δ) := by
    have hP' := hPc.closedGraphCall_elim (m := 1) ![0] hp hb hRefl
    simpa only [b,Matrix.cons_val_zero,Fin.val_zero,cast_zero_def,
      internalSetBoundSingletonMap_value] using hP'
  let Θ : V := insert (internalSetNeg (internalSetSyntacticSubst t p)) Δ
  have hΘ : IsInternalSetSequent Θ := hΔ.insert hPf.neg
  have hCase' : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst t a)) Θ) :=
    hCase.weaken (hΘ.insert hAf.neg) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp [t]
      · rcases mem_insert.mp hq with rfl | hq
        · simp [Θ,t]
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
            (mem_insert.mpr (Or.inr hq))))))
  have hA' : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Θ) :=
    hA.weaken (hΘ.insert hAf) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr hq))))
  have hNotP : InternalSetTaitProvable T Θ := hA'.cut hCase' hΘ hAf
  have hCaseBody : InternalSetTaitProvable T Δ := hP.cut hNotP hΔ hPf
  exact h.exs_elim (hbody.mono_free (empty_subset _)) hΓ hCaseBody

end LO.FirstOrder.SetTheory
