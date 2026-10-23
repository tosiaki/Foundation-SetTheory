module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitNamedApplication

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fresh_term :
    IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩

/-- An actual name witness and actual signed instance proofs suffice
for named application. The body need not be universally true, and no
semantic denotation or uniqueness premise is used. The original side
context is shifted in its entirety when the name witness is opened. -/
theorem InternalSetTaitProvable.apply_of_exists_instances {T Γ a p : V}
    (hA : InternalSetTaitProvable T (insert (internalSetExs a) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hAP : ∀ t, IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T
        (insert (internalSetNeg (internalSetSyntacticSubst t a))
          ({internalSetSyntacticSubst t p} : V)))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetApply a p) Γ) := by
  let G : V := internalSetApply a p
  let t : V := internalSetFvar (0 : V)
  let Θ : V := insert G Γ
  let Δ : V := insert (internalSetNeg (internalSetSyntacticSubst t a))
    (internalSetShiftSequent Θ)
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro q hq; simp [hq])
  have hG : IsInternalSetSentence G := internalSetApply_sentence ha hp
  have hΘ : IsInternalSetSequent Θ := hΓ.insert (hG.mono_free (empty_subset _))
  have hAt := (ha.mono_free (empty_subset (ω : V))).syntacticSubst fresh_term
  have hPt := (hp.mono_free (empty_subset (ω : V))).syntacticSubst fresh_term
  have hΔ : IsInternalSetSequent Δ := hΘ.shift.insert hAt.neg
  have hApos : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Δ) :=
    internalSetTaitProvable_closed (p := internalSetSyntacticSubst t a)
      (hΔ.insert hAt) (by simp) (by simp [Δ])
  have hPpos : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Δ) :=
    (hAP t fresh_term).weaken (hΔ.insert hPt) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp [Δ]
      · simp [mem_singleton_iff.mp hq])
  have hGΔ : G ∈ Δ := by
    simp [Δ,Θ,internalSetShiftSequent_insert,internalSetSyntacticShift_eq_self_of_sentence hG]
  have hCase : InternalSetTaitProvable T Δ :=
    (InternalSetTaitProvable.apply_intro ha hp fresh_term hApos hPpos
      hRefl hSymm hRel).weaken hΔ (by
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact hGΔ
        · exact hq)
  have hExists := hA.weaken
    (hΘ.insert (isInternalSetFormula_exs_iff.mpr
      ⟨zero_mem_ω,by simpa only [num_succ_def,cast_zero_def] using ha.mono_free (empty_subset (ω : V))⟩))
    (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · simp [Θ,hq])
  apply hExists.exs_elim (ha.mono_free (empty_subset _)) hΘ
  rw [internalSetSyntacticFree_eq_subst_of_closed ha]
  exact hCase

/-- The singleton specialization is the terminal witness-introduction
step for fixed external formula proof compilation at a named value. -/
theorem internalSetTaitProvable_apply_of_exists_instances {T a p : V}
    (hA : InternalSetTaitProvable T ({internalSetExs a} : V))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hAP : ∀ t, IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T
        (insert (internalSetNeg (internalSetSyntacticSubst t a))
          ({internalSetSyntacticSubst t p} : V)))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T ({internalSetApply a p} : V) := by
  have hA' : InternalSetTaitProvable T (insert (internalSetExs a) (∅ : V)) := by
    simpa only [insert_empty_eq] using hA
  simpa only [insert_empty_eq] using hA'.apply_of_exists_instances ha hp hAP hRefl hSymm hRel

/-- Uniform signed refutations of the predicate at every name instance
refute application itself. There is no name-existence or name-uniqueness
hypothesis: the two negative instance guards already exclude a common
application witness. -/
theorem internalSetTaitProvable_not_apply_of_instances {T a p : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hAP : ∀ t, IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T
        (insert (internalSetNeg (internalSetSyntacticSubst t a))
          ({internalSetNeg (internalSetSyntacticSubst t p)} : V)))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetTaitProvable T ({internalSetNeg (internalSetApply a p)} : V) := by
  let G : V := internalSetApply a p
  let Γ : V := {internalSetNeg G}
  have hG : IsInternalSetSentence G := internalSetApply_sentence ha hp
  have hΓ : IsInternalSetSequent Γ :=
    isInternalSetSequent_singleton_iff.mpr ((hG.mono_free (empty_subset _)).neg)
  have hId : InternalSetTaitProvable T (insert G Γ) :=
    internalSetTaitProvable_closed (p := G)
      (hΓ.insert (hG.mono_free (empty_subset _))) (by simp) (by simp [Γ])
  apply hId.apply_elim ha hp hRefl
  have hAt := (ha.mono_free (empty_subset (ω : V))).syntacticSubst fresh_term
  have hPt := (hp.mono_free (empty_subset (ω : V))).syntacticSubst fresh_term
  exact (hAP _ fresh_term).weaken ((hΓ.shift.insert hPt.neg).insert hAt.neg) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · simp [mem_singleton_iff.mp hq])

end LO.FirstOrder.SetTheory
