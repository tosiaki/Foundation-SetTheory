module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitEqualityCongruence

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem insert_comm_native (p q Γ : V) :
    insert p (insert q Γ) = insert q (insert p Γ) := by
  ext x
  simp [or_left_comm]

/-- Expand a proved implication into its two signed sequent entries by
actual native identity steps and cut. The antecedent guard is necessary
because NNF negation is totalized on malformed raw objects. -/
theorem InternalSetTaitProvable.imp_expand_context {T Γ p q : V}
    (h : InternalSetTaitProvable T (insert (internalSetImp p q) Γ))
    (hp : IsInternalSetOpenFormula p) :
    InternalSetTaitProvable T (insert (internalSetNeg p) (insert q Γ)) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hImp := h.sequent.2 (internalSetImp p q) (by simp)
  have hq := (isInternalSetFormula_or_iff.mp hImp).2
  let Δ : V := insert (internalSetNeg p) (insert q Γ)
  have hΔ : IsInternalSetSequent Δ := (hΓ.insert hq).insert hp.neg
  let Θ : V := insert (internalSetNeg (internalSetImp p q)) Δ
  have hΘ : IsInternalSetSequent Θ := hΔ.insert hImp.neg
  have hPos : InternalSetTaitProvable T (insert p Θ) :=
    internalSetTaitProvable_closed (p := p) (hΘ.insert hp) (by simp) (by simp [Θ,Δ])
  have hNeg : InternalSetTaitProvable T (insert (internalSetNeg q) Θ) :=
    internalSetTaitProvable_closed (p := q) (hΘ.insert hq.neg) (by simp [Θ,Δ]) (by simp)
  have hPrincipal : internalSetAnd p (internalSetNeg q) ∈ Θ := by
    rw [← internalSetNeg_imp hp]
    simp [Θ]
  have hNegImp : InternalSetTaitProvable T Θ := hPos.and_rule hNeg hΘ hPrincipal
  have hPosImp : InternalSetTaitProvable T (insert (internalSetImp p q) Δ) :=
    h.weaken (hΔ.insert hImp) (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))))
  exact hPosImp.cut hNegImp hΔ hImp

/-- Modus ponens retaining an arbitrary common native side context. -/
theorem InternalSetTaitProvable.modusPonens_context {T Γ p q : V}
    (hpq : InternalSetTaitProvable T (insert (internalSetImp p q) Γ))
    (h : InternalSetTaitProvable T (insert p Γ)) :
    InternalSetTaitProvable T (insert q Γ) := by
  have hp := h.sequent.2 p (by simp)
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hq := (isInternalSetFormula_or_iff.mp
    (hpq.sequent.2 (internalSetImp p q) (by simp))).2
  have hNeg := hpq.imp_expand_context hp
  have hPos : InternalSetTaitProvable T (insert p (insert q Γ)) :=
    h.weaken ((hΓ.insert hq).insert hp) (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))
  exact hPos.cut hNeg (hΓ.insert hq) hp

/-- Symmetry preserves every formula in the side context. -/
theorem InternalSetTaitProvable.eq_symm_context {T Γ t u : V}
    (h : InternalSetTaitProvable T (insert (internalSetRel (0 : V) t u) Γ))
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetRel (0 : V) u t) Γ) := by
  obtain ⟨_,_,ht,hu⟩ := isInternalSetFormula_rel_iff.mp
    (h.sequent.2 (internalSetRel (0 : V) t u) (by simp))
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hInst := internalSetTaitProvable_eq_symm_instance hAx ht hu
  have hForm := isInternalSetSequent_singleton_iff.mp hInst.sequent
  have hInstΓ : InternalSetTaitProvable T
      (insert (internalSetImp (internalSetRel (0 : V) t u) (internalSetRel (0 : V) u t)) Γ) :=
    hInst.weaken (hΓ.insert hForm) (by simp)
  exact hInstΓ.modusPonens_context h

/-- Positive atomic proof transport under two contextual equality guards. -/
theorem InternalSetTaitProvable.rel_congr_context (r : Language.Set.Rel 2)
    {T Γ t u v w : V}
    (h : InternalSetTaitProvable T (insert (internalSetRel (0 : V) t u) Γ))
    (h' : InternalSetTaitProvable T (insert (internalSetRel (0 : V) v w) Γ))
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetRel (SetSyntaxQuotation.setRelCode 2 r) t v))
        (insert (internalSetRel (SetSyntaxQuotation.setRelCode 2 r) u w) Γ)) := by
  obtain ⟨_,_,ht,hu⟩ := isInternalSetFormula_rel_iff.mp
    (h.sequent.2 (internalSetRel (0 : V) t u) (by simp))
  obtain ⟨_,_,hv,hw⟩ := isInternalSetFormula_rel_iff.mp
    (h'.sequent.2 (internalSetRel (0 : V) v w) (by simp))
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hTop : InternalSetTaitProvable T (insert (internalSetVerum : V) Γ) :=
    internalSetTaitProvable_verum
      (hΓ.insert (isInternalSetFormula_verum_iff.mpr zero_mem_ω)) (by simp)
  have hGuard := h.and_intro_context (h'.and_intro_context hTop)
  have hInst := internalSetTaitProvable_rel_congr_instance r hAx ht hu hv hw
  have hInstΓ := hInst.weaken (hΓ.insert
    (isInternalSetSequent_singleton_iff.mp hInst.sequent)) (by simp)
  have hImp := hInstΓ.modusPonens_context hGuard
  have hr : SetSyntaxQuotation.setRelCode (V := V) 2 r ∈ (2 : V) := by
    cases r <;> simp [SetSyntaxQuotation.setRelCode]
  exact hImp.imp_expand_context (isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,hr,ht,hv⟩)

/-- Negative atoms are transported by reversing the positive instance
using the fixed symmetry axiom. -/
theorem InternalSetTaitProvable.nrel_congr_context (r : Language.Set.Rel 2)
    {T Γ t u v w : V}
    (h : InternalSetTaitProvable T (insert (internalSetRel (0 : V) t u) Γ))
    (h' : InternalSetTaitProvable T (insert (internalSetRel (0 : V) v w) Γ))
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetNRel (SetSyntaxQuotation.setRelCode 2 r) t v))
        (insert (internalSetNRel (SetSyntaxQuotation.setRelCode 2 r) u w) Γ)) := by
  have hReverse := (h.eq_symm_context hSymm).rel_congr_context r
    (h'.eq_symm_context hSymm) hAx
  simpa only [internalSetNeg_rel,internalSetNeg_nrel,insert_comm_native] using hReverse

/-- Conjunction transport from signed transports of both children with
a shared context. Only the signed formulas occurring in the given
derivations need to be grammatical. -/
theorem InternalSetTaitProvable.and_congr_context {T Γ p p' q q' : V}
    (hP : InternalSetTaitProvable T (insert (internalSetNeg p) (insert p' Γ)))
    (hQ : InternalSetTaitProvable T (insert (internalSetNeg q) (insert q' Γ))) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetAnd p q)) (insert (internalSetAnd p' q') Γ)) := by
  have hnp := hP.sequent.2 (internalSetNeg p) (by simp)
  have hnq := hQ.sequent.2 (internalSetNeg q) (by simp)
  have hP' : InternalSetTaitProvable T
      (insert (internalSetOr (internalSetNeg p) (internalSetNeg q)) (insert p' Γ)) :=
    hP.or_intro_left_context hnq
  have hQ' : InternalSetTaitProvable T
      (insert (internalSetOr (internalSetNeg p) (internalSetNeg q)) (insert q' Γ)) :=
    hQ.or_intro_right_context hnp
  have hP'' : InternalSetTaitProvable T
      (insert p' (insert (internalSetNeg (internalSetAnd p q)) Γ)) := by
    simpa only [internalSetNeg_and,insert_comm_native] using hP'
  have hQ'' : InternalSetTaitProvable T
      (insert q' (insert (internalSetNeg (internalSetAnd p q)) Γ)) := by
    simpa only [internalSetNeg_and,insert_comm_native] using hQ'
  simpa only [insert_comm_native] using hP''.and_intro_context hQ''

/-- Disjunction transport in the same arbitrary native context. -/
theorem InternalSetTaitProvable.or_congr_context {T Γ p p' q q' : V}
    (hP : InternalSetTaitProvable T (insert (internalSetNeg p) (insert p' Γ)))
    (hQ : InternalSetTaitProvable T (insert (internalSetNeg q) (insert q' Γ))) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetOr p q)) (insert (internalSetOr p' q') Γ)) := by
  have hp' := hP.sequent.2 p' (by simp)
  have hq' := hQ.sequent.2 q' (by simp)
  have hP' : InternalSetTaitProvable T (insert p' (insert (internalSetNeg p) Γ)) := by
    simpa only [insert_comm_native] using hP
  have hQ' : InternalSetTaitProvable T (insert q' (insert (internalSetNeg q) Γ)) := by
    simpa only [insert_comm_native] using hQ
  have hP'' : InternalSetTaitProvable T
      (insert (internalSetNeg p) (insert (internalSetOr p' q') Γ)) := by
    simpa only [insert_comm_native] using hP'.or_intro_left_context hq'
  have hQ'' : InternalSetTaitProvable T
      (insert (internalSetNeg q) (insert (internalSetOr p' q') Γ)) := by
    simpa only [insert_comm_native] using hQ'.or_intro_right_context hp'
  simpa only [internalSetNeg_or] using hP''.and_intro_context hQ''

/-- Native relation-code version, covering both members of the internal
two-element relation language without assuming an external code decoder. -/
theorem InternalSetTaitProvable.rel_congr_context_native {T Γ r t u v w : V}
    (h : InternalSetTaitProvable T (insert (internalSetRel (0 : V) t u) Γ))
    (hr : r ∈ (2 : V))
    (h' : InternalSetTaitProvable T (insert (internalSetRel (0 : V) v w) Γ))
    (hAx : ∀ s : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt s) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetRel r t v)) (insert (internalSetRel r u w) Γ)) := by
  rcases (mem_two_iff r).mp hr with rfl | rfl
  · exact h.rel_congr_context Language.Set.Rel.eq h' (hAx Language.Set.Rel.eq)
  · exact h.rel_congr_context Language.Set.Rel.mem h' (hAx Language.Set.Rel.mem)

/-- Native negative relation-code transport with the same shared context. -/
theorem InternalSetTaitProvable.nrel_congr_context_native {T Γ r t u v w : V}
    (h : InternalSetTaitProvable T (insert (internalSetRel (0 : V) t u) Γ))
    (hr : r ∈ (2 : V))
    (h' : InternalSetTaitProvable T (insert (internalSetRel (0 : V) v w) Γ))
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hAx : ∀ s : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt s) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetNRel r t v)) (insert (internalSetNRel r u w) Γ)) := by
  rcases (mem_two_iff r).mp hr with rfl | rfl
  · exact h.nrel_congr_context Language.Set.Rel.eq h' hSymm (hAx Language.Set.Rel.eq)
  · exact h.nrel_congr_context Language.Set.Rel.mem h' hSymm (hAx Language.Set.Rel.mem)

end LO.FirstOrder.SetTheory

