module

public import Foundation.FirstOrder.SetTheory.InternalSetClosedGraphCallSubstitution
public import Foundation.FirstOrder.SetTheory.InternalSetTaitEqualitySubstitution
public import Foundation.FirstOrder.SetTheory.InternalSetTaitClosedQuantifiers

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The normalized literal unary graph wrapper. The argument term is not
free-name-shifted until the quantifier is opened; the trailing verum from
the original finite conjunction is retained. -/
noncomputable def internalSetUnaryGraphCall (t p : V) : V :=
  internalSetAll (internalSetImp
    (internalSetAnd (internalSetRel (0 : V) (internalSetBvar (0 : V)) t) internalSetVerum) p)

instance internalSetUnaryGraphCall.definable :
    ℒₛₑₜ-function₂[V] internalSetUnaryGraphCall := by
  unfold internalSetUnaryGraphCall
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem insert_comm_native (p q Γ : V) :
    insert p (insert q Γ) = insert q (insert p Γ) := by
  ext x
  simp [or_left_comm]

private theorem unary_graph_guard_formula {t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    IsInternalSetFormula (ω : V) (1 : V)
      (internalSetAnd (internalSetRel (0 : V) (internalSetBvar (0 : V)) t) internalSetVerum) := by
  obtain ⟨i,hi,rfl⟩ := ht.exists_fvar_of_zero
  exact isInternalSetFormula_and_iff.mpr
    ⟨isInternalSetFormula_rel_iff.mpr ⟨ofNat_mem_ω 1,by simp,
      isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω 1,by simp⟩,
      isInternalSetTerm_fvar_iff.mpr ⟨ofNat_mem_ω 1,hi⟩⟩,
      isInternalSetFormula_verum_iff.mpr (ofNat_mem_ω 1)⟩

private theorem unary_graph_body_formula {p t : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    IsInternalSetFormula (ω : V) (1 : V)
      (internalSetImp
        (internalSetAnd (internalSetRel (0 : V) (internalSetBvar (0 : V)) t) internalSetVerum) p) :=
  (unary_graph_guard_formula ht).imp (hp.mono_free (empty_subset _))

/-- Grammar preservation for the normalized graph wrapper with an
arbitrary native closed unary body. -/
theorem IsInternalSetFormula.unaryGraphCall {p t : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    IsInternalSetOpenFormula (internalSetUnaryGraphCall t p) := by
  apply isInternalSetFormula_all_iff.mpr
  refine ⟨zero_mem_ω,?_⟩
  simpa only [num_succ_def,cast_zero_def] using unary_graph_body_formula hp ht

/-- Eliminate the literal graph wrapper by native universal
instantiation, equality reflexivity, conjunction introduction and cut. -/
theorem InternalSetTaitProvable.unaryGraphCall_elim {T Γ p t : V}
    (h : InternalSetTaitProvable T (insert (internalSetUnaryGraphCall t p) Γ))
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hInst := h.all_elim_context (unary_graph_body_formula hp ht) ht
  rw [internalSetSyntacticSubst_unaryGraphBody t ht] at hInst
  have hEq := internalSetTaitProvable_eq_refl hRefl ht
  have hEqΓ := hEq.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp hEq.sequent)) (by simp)
  have hTop : InternalSetTaitProvable T (insert (internalSetVerum : V) Γ) :=
    internalSetTaitProvable_verum
      (hΓ.insert (isInternalSetFormula_verum_iff.mpr zero_mem_ω)) (by simp)
  exact hInst.modusPonens_context (hEqΓ.and_intro_context hTop)

/-- Introduce the graph wrapper in the checker's shifted eigenvariable
context. The arbitrary native body is handled by equality substitution,
not by quotation of an external formula. -/
theorem InternalSetTaitProvable.unaryGraphCall_intro {T Γ p t : V}
    (h : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ))
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetUnaryGraphCall t p) Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hpω : IsInternalSetFormula (ω : V) (1 : V) p := hp.mono_free (empty_subset _)
  have hz : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  have hSource := h.shift
  rw [internalSetShiftSequent_insert,internalSetSyntacticShift_subst_of_closed hp ht] at hSource
  let G : V := internalSetAnd
    (internalSetRel (0 : V) (internalSetFvar (0 : V)) (internalSetTermFreeShift t)) internalSetVerum
  have hG : IsInternalSetOpenFormula G :=
    isInternalSetFormula_and_iff.mpr
      ⟨isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,by simp,hz,ht.termFreeShift⟩,
        isInternalSetFormula_verum_iff.mpr zero_mem_ω⟩
  let Δ : V := insert (internalSetNeg G) (internalSetShiftSequent Γ)
  have hΔ : IsInternalSetSequent Δ := hΓ.shift.insert hG.neg
  have hGuard : InternalSetTaitProvable T (insert G Δ) :=
    internalSetTaitProvable_closed (p := G) (hΔ.insert hG) (by simp) (by simp [Δ])
  have hEq : InternalSetTaitProvable T
      (insert (internalSetRel (0 : V) (internalSetTermFreeShift t) (internalSetFvar (0 : V))) Δ) :=
    hGuard.and_elim_left_context.eq_symm_context hSymm
  have hSourceΔ : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (internalSetTermFreeShift t) p) Δ) :=
    hSource.weaken
      (hΔ.insert (hpω.syntacticSubst ht.termFreeShift)) (by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · simp
        · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))
  have hScalar := internalSetTaitProvable_eq_substitution_imp
    hRefl hSymm hRel hpω ht.termFreeShift hz
  have hScalarΔ := hScalar.weaken
    (hΔ.insert (isInternalSetSequent_singleton_iff.mp hScalar.sequent)) (by simp)
  have hTarget := (hScalarΔ.modusPonens_context hEq).modusPonens_context hSourceΔ
  have hTarget' : InternalSetTaitProvable T
      (insert (internalSetNeg G)
        (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) p)
          (internalSetShiftSequent Γ))) := by
    simpa only [Δ,insert_comm_native] using hTarget
  have hImp := hTarget'.imp_intro_context hG
  have hCase : InternalSetTaitProvable T
      (insert (internalSetSyntacticFree
        (internalSetImp
          (internalSetAnd (internalSetRel (0 : V) (internalSetBvar (0 : V)) t) internalSetVerum) p))
        (internalSetShiftSequent Γ)) := by
    rw [internalSetSyntacticFree_unaryGraphBody ht,internalSetSyntacticFree_eq_subst_of_closed hp]
    exact hImp
  exact hCase.all_intro_context (unary_graph_body_formula hp ht) hΓ

/-- A native signed sequent witnessing elimination of the normalized
wrapper, retaining any typed native side context. -/
theorem internalSetTaitProvable_unaryGraphCall_elim {T Γ p t : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hΓ : IsInternalSetSequent Γ)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetUnaryGraphCall t p))
        (insert (internalSetSyntacticSubst t p) Γ)) := by
  have hC := hp.unaryGraphCall ht
  have hId : InternalSetTaitProvable T
      (insert (internalSetUnaryGraphCall t p) (insert (internalSetNeg (internalSetUnaryGraphCall t p)) Γ)) :=
    internalSetTaitProvable_closed (p := internalSetUnaryGraphCall t p)
      ((hΓ.insert hC.neg).insert hC) (by simp) (by simp)
  simpa only [insert_comm_native] using hId.unaryGraphCall_elim hp ht hRefl

/-- A native signed sequent witnessing introduction of the normalized
wrapper. No standardness of the body, term names or proof length is used. -/
theorem internalSetTaitProvable_unaryGraphCall_intro {T Γ p t : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hΓ : IsInternalSetSequent Γ)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst t p))
        (insert (internalSetUnaryGraphCall t p) Γ)) := by
  have hD := (hp.mono_free (empty_subset (ω : V))).syntacticSubst ht
  have hId : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst t p) (insert (internalSetNeg (internalSetSyntacticSubst t p)) Γ)) :=
    internalSetTaitProvable_closed (p := internalSetSyntacticSubst t p)
      ((hΓ.insert hD.neg).insert hD) (by simp) (by simp)
  simpa only [insert_comm_native] using hId.unaryGraphCall_intro hp ht hRefl hSymm hRel

end LO.FirstOrder.SetTheory

