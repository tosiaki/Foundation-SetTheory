module

public import Foundation.FirstOrder.SetTheory.InternalSetNamedApplicationUniqueness

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fresh_term : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩

/-- A single systematic existential-elimination construction for closed
consequences. The callback sees actual instances in a context containing
the shifted original context. -/
private theorem apply_to_sentence_context {T Γ a p r : V}
    (h : InternalSetTaitProvable T (insert (internalSetApply a p) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hr : IsInternalSetSentence r)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hBuild : ∀ Δ, IsInternalSetSequent Δ → internalSetShiftSequent Γ ⊆ Δ →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) a) Δ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) p) Δ) →
      InternalSetTaitProvable T (insert r Δ)) :
    InternalSetTaitProvable T (insert r Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro q hq; simp [hq])
  have hr' := hr.mono_free (empty_subset (ω : V))
  have hAform := (ha.mono_free (empty_subset (ω : V))).syntacticSubst fresh_term
  have hPform := (hp.mono_free (empty_subset (ω : V))).syntacticSubst fresh_term
  let Δ : V := insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) a))
    (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) p))
      (internalSetShiftSequent (insert r Γ)))
  have hΔ : IsInternalSetSequent Δ :=
    (((hΓ.insert hr').shift).insert hPform.neg).insert hAform.neg
  have hA : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) a) Δ) :=
    internalSetTaitProvable_closed (p := internalSetSyntacticSubst (internalSetFvar (0 : V)) a) (hΔ.insert hAform) (by simp) (by simp [Δ])
  have hP : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) p) Δ) :=
    internalSetTaitProvable_closed (p := internalSetSyntacticSubst (internalSetFvar (0 : V)) p) (hΔ.insert hPform) (by simp) (by simp [Δ])
  have hShift : internalSetShiftSequent Γ ⊆ Δ := by
    intro q hq
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr
      (internalSetShiftSequent_mono (by intro u hu; simp [hu]) q hq))))
  have hResult := hBuild Δ hΔ hShift hA hP
  have hrΔ : r ∈ Δ := by
    simp only [Δ,internalSetShiftSequent_insert,internalSetSyntacticShift_eq_self_of_sentence hr]
    simp
  have hCase : InternalSetTaitProvable T Δ :=
    hResult.weaken hΔ (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact hrΔ
      · exact hq)
  have hApp := internalSetApply_sentence ha hp
  have hInput := h.weaken ((hΓ.insert hr').insert (hApp.mono_free (empty_subset _))) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · simp [hq])
  exact hInput.apply_elim ha hp hRefl hCase

private theorem signed_of_context {T Γ p q : V}
    (hp : IsInternalSetOpenFormula p) (hq : IsInternalSetOpenFormula q)
    (hΓ : IsInternalSetSequent Γ)
    (hTransport : ∀ Δ, InternalSetTaitProvable T (insert p Δ) →
      InternalSetTaitProvable T (insert q Δ)) :
    InternalSetTaitProvable T (insert (internalSetNeg p) (insert q Γ)) := by
  let Δ : V := insert (internalSetNeg p) (insert q Γ)
  have hΔ : IsInternalSetSequent Δ := (hΓ.insert hq).insert hp.neg
  have hId : InternalSetTaitProvable T (insert p Δ) :=
    internalSetTaitProvable_closed (p := p) (hΔ.insert hp) (by simp) (by simp [Δ])
  exact (hTransport Δ hId).weaken hΔ (by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · simp
    · exact hu)

/-- Pointwise actual signed implication of native instances lifts to
named application, preserving any side context and without uniqueness. -/
theorem InternalSetTaitProvable.apply_congr_context {T Γ a p q : V}
    (h : InternalSetTaitProvable T (insert (internalSetApply a p) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hPQ : ∀ t, IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetNeg (internalSetSyntacticSubst t p))
        ({internalSetSyntacticSubst t q} : V)))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetApply a q) Γ) := by
  apply apply_to_sentence_context h ha hp (internalSetApply_sentence ha hq) hRefl
  intro Δ hΔ _hShift hA hP
  have hpF := (hp.mono_free (empty_subset _)).syntacticSubst fresh_term
  have hqF := (hq.mono_free (empty_subset _)).syntacticSubst fresh_term
  have hNeg : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) p))
        (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) q) Δ)) :=
    (hPQ _ fresh_term).weaken ((hΔ.insert hqF).insert hpF.neg) (by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · simp
      · simp [mem_singleton_iff.mp hu])
  have hP' := hP.weaken ((hΔ.insert hqF).insert hpF) (by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · simp
    · simp [hu])
  have hQ := hP'.cut hNeg (hΔ.insert hqF) hpF
  exact InternalSetTaitProvable.apply_intro ha hq fresh_term hA hQ hRefl hSymm hRel

/-- A shared witness for a conjunction gives both named applications;
no uniqueness or separate existence premise is required. -/
theorem InternalSetTaitProvable.apply_and_elim_context {T Γ a p q : V}
    (h : InternalSetTaitProvable T (insert (internalSetApply a (internalSetAnd p q)) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert
      (internalSetAnd (internalSetApply a p) (internalSetApply a q)) Γ) := by
  have hAnd := isInternalSetFormula_and_iff.mpr ⟨hp,hq⟩
  have hAp := internalSetApply_sentence ha hp
  have hAq := internalSetApply_sentence ha hq
  apply apply_to_sentence_context h ha hAnd
    (isInternalSetFormula_and_iff.mpr ⟨hAp,hAq⟩) hRefl
  intro Δ _hΔ _hShift hA hBoth
  have hBoth' : InternalSetTaitProvable T
      (insert (internalSetAnd
        (internalSetSyntacticSubst (internalSetFvar (0 : V)) p)
        (internalSetSyntacticSubst (internalSetFvar (0 : V)) q)) Δ) := by
    simpa only [internalSetSyntacticSubst,internalSetSubst,internalSetSubstAt_and zero_mem_ω] using hBoth
  have hP := InternalSetTaitProvable.apply_intro ha hp fresh_term hA
    hBoth'.and_elim_left_context hRefl hSymm hRel
  have hQ := InternalSetTaitProvable.apply_intro ha hq fresh_term hA
    hBoth'.and_elim_right_context hRefl hSymm hRel
  exact hP.and_intro_context hQ

/-- Uniqueness aligns the two application witnesses, allowing conjunction
introduction without any additional existence premise. -/
theorem InternalSetTaitProvable.apply_and_intro_context {T Γ a p q : V}
    (hUnique : InternalSetNameUnique T a)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hP : InternalSetTaitProvable T (insert (internalSetApply a p) Γ))
    (hQ : InternalSetTaitProvable T (insert (internalSetApply a q) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetApply a (internalSetAnd p q)) Γ) := by
  have hAnd := isInternalSetFormula_and_iff.mpr ⟨hp,hq⟩
  apply apply_to_sentence_context hP ha hp (internalSetApply_sentence ha hAnd) hRefl
  intro Δ hΔ hShift hA hPV
  have hQshift : InternalSetTaitProvable T (insert (internalSetApply a q) (internalSetShiftSequent Γ)) := by
    simpa only [internalSetShiftSequent_insert,
      internalSetSyntacticShift_eq_self_of_sentence (internalSetApply_sentence ha hq)] using hQ.shift
  have hQΔ := hQshift.weaken (hΔ.insert
    ((internalSetApply_sentence ha hq).mono_free (empty_subset _))) (by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · simp
      · exact mem_insert.mpr (.inr (hShift u hu)))
  have hQV := hUnique.apply_instance_context ha hq fresh_term hA hQΔ hRefl hSymm hRel
  have hBoth := hPV.and_intro_context hQV
  have hBoth' : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) (internalSetAnd p q)) Δ) := by
    simpa only [internalSetSyntacticSubst,internalSetSubst,internalSetSubstAt_and zero_mem_ω] using hBoth
  exact InternalSetTaitProvable.apply_intro ha hAnd fresh_term hA hBoth' hRefl hSymm hRel

private theorem or_cases_context {T Γ p q : V}
    (h : InternalSetTaitProvable T (insert (internalSetOr p q) Γ))
    (hP : InternalSetTaitProvable T (insert (internalSetNeg p) Γ))
    (hQ : InternalSetTaitProvable T (insert (internalSetNeg q) Γ)) :
    InternalSetTaitProvable T Γ := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro u hu; simp [hu])
  have hForm := h.sequent.2 (internalSetOr p q) (by simp)
  have hNeg : InternalSetTaitProvable T (insert (internalSetNeg (internalSetOr p q)) Γ) := by
    simpa only [internalSetNeg_or] using hP.and_intro_context hQ
  exact h.cut hNeg hΓ hForm

private theorem drop_present {T Γ p : V} (h : InternalSetTaitProvable T (insert p Γ))
    (hΓ : IsInternalSetSequent Γ) (hp : p ∈ Γ) : InternalSetTaitProvable T Γ :=
  h.weaken hΓ (by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact hp
    · exact hu)

/-- Disjunction of predicates distributes through named application.
Each disjunct supplies its own witness, so uniqueness is unnecessary. -/
theorem InternalSetTaitProvable.apply_or_elim_context {T Γ a p q : V}
    (h : InternalSetTaitProvable T (insert (internalSetApply a (internalSetOr p q)) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert
      (internalSetOr (internalSetApply a p) (internalSetApply a q)) Γ) := by
  have hOr := isInternalSetFormula_or_iff.mpr ⟨hp,hq⟩
  have hAp := (internalSetApply_sentence ha hp).mono_free (empty_subset (ω : V))
  have hAq := (internalSetApply_sentence ha hq).mono_free (empty_subset (ω : V))
  apply apply_to_sentence_context h ha hOr
    (isInternalSetFormula_or_iff.mpr
      ⟨internalSetApply_sentence ha hp,internalSetApply_sentence ha hq⟩) hRefl
  intro Δ hΔ _hShift hA hBoth
  let R : V := internalSetOr (internalSetApply a p) (internalSetApply a q)
  have hR : IsInternalSetOpenFormula R := isInternalSetFormula_or_iff.mpr ⟨hAp,hAq⟩
  have hAf := (ha.mono_free (empty_subset (ω : V))).syntacticSubst fresh_term
  have hPf := (hp.mono_free (empty_subset (ω : V))).syntacticSubst fresh_term
  have hQf := (hq.mono_free (empty_subset (ω : V))).syntacticSubst fresh_term
  have hBoth' : InternalSetTaitProvable T (insert
      (internalSetOr (internalSetSyntacticSubst (internalSetFvar (0 : V)) p)
        (internalSetSyntacticSubst (internalSetFvar (0 : V)) q)) (insert R Δ)) := by
    have hh := hBoth.weaken
      ((hΔ.insert hR).insert
        ((hOr.mono_free (empty_subset _)).syntacticSubst fresh_term)) (by
          intro u hu
          rcases mem_insert.mp hu with rfl | hu
          · simp
          · simp [hu])
    simpa only [internalSetSyntacticSubst,internalSetSubst,internalSetSubstAt_or zero_mem_ω] using hh
  have hLeft : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) p)) (insert R Δ)) := by
    let Θ : V := insert (internalSetNeg
      (internalSetSyntacticSubst (internalSetFvar (0 : V)) p)) (insert R Δ)
    have hΘ : IsInternalSetSequent Θ := (hΔ.insert hR).insert hPf.neg
    have hA' := hA.weaken (hΘ.insert hAf) (by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · simp
      · simp [Θ,hu])
    have hP' : InternalSetTaitProvable T
        (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) p) Θ) :=
      internalSetTaitProvable_closed
        (p := internalSetSyntacticSubst (internalSetFvar (0 : V)) p)
        (hΘ.insert hPf) (by simp) (by simp [Θ])
    have hApp := InternalSetTaitProvable.apply_intro ha hp fresh_term hA' hP' hRefl hSymm hRel
    exact drop_present (hApp.or_intro_left_context hAq) hΘ (by simp [R])
  have hRight : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) q)) (insert R Δ)) := by
    let Θ : V := insert (internalSetNeg
      (internalSetSyntacticSubst (internalSetFvar (0 : V)) q)) (insert R Δ)
    have hΘ : IsInternalSetSequent Θ := (hΔ.insert hR).insert hQf.neg
    have hA' := hA.weaken (hΘ.insert hAf) (by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · simp
      · simp [Θ,hu])
    have hQ' : InternalSetTaitProvable T
        (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) q) Θ) :=
      internalSetTaitProvable_closed
        (p := internalSetSyntacticSubst (internalSetFvar (0 : V)) q)
        (hΘ.insert hQf) (by simp) (by simp [Θ])
    have hApp := InternalSetTaitProvable.apply_intro ha hq fresh_term hA' hQ' hRefl hSymm hRel
    exact drop_present (hApp.or_intro_right_context hAp) hΘ (by simp [R])
  exact or_cases_context hBoth' hLeft hRight

/-- Either named application gives application of the disjunction,
again without any uniqueness or extra existence premise. -/
theorem InternalSetTaitProvable.apply_or_intro_context {T Γ a p q : V}
    (h : InternalSetTaitProvable T
      (insert (internalSetOr (internalSetApply a p) (internalSetApply a q)) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetApply a (internalSetOr p q)) Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro u hu; simp [hu])
  have hOr := isInternalSetFormula_or_iff.mpr ⟨hp,hq⟩
  have hAp := (internalSetApply_sentence ha hp).mono_free (empty_subset (ω : V))
  have hAq := (internalSetApply_sentence ha hq).mono_free (empty_subset (ω : V))
  have hR := (internalSetApply_sentence ha hOr).mono_free (empty_subset (ω : V))
  have hLeft : ∀ Δ, InternalSetTaitProvable T (insert (internalSetApply a p) Δ) →
      InternalSetTaitProvable T (insert (internalSetApply a (internalSetOr p q)) Δ) := by
    intro Δ hP
    apply hP.apply_congr_context ha hp hOr _ hRefl hSymm hRel
    intro t ht
    have hPf := (hp.mono_free (empty_subset _)).syntacticSubst ht
    have hQf := (hq.mono_free (empty_subset _)).syntacticSubst ht
    have hId : InternalSetTaitProvable T
        (insert (internalSetSyntacticSubst t p) ({internalSetNeg (internalSetSyntacticSubst t p)} : V)) :=
      internalSetTaitProvable_closed (p := internalSetSyntacticSubst t p)
        ((isInternalSetSequent_singleton_iff.mpr hPf.neg).insert hPf) (by simp) (by simp)
    have hh := hId.or_intro_left_context hQf
    have hEq : internalSetSyntacticSubst t (internalSetOr p q) =
        internalSetOr (internalSetSyntacticSubst t p) (internalSetSyntacticSubst t q) := by
      exact internalSetSubstAt_or zero_mem_ω
    rw [← hEq] at hh
    have hSwap : insert (internalSetSyntacticSubst t (internalSetOr p q))
        ({internalSetNeg (internalSetSyntacticSubst t p)} : V) =
        insert (internalSetNeg (internalSetSyntacticSubst t p))
          ({internalSetSyntacticSubst t (internalSetOr p q)} : V) := by
      ext u
      simp [or_comm]
    exact hSwap ▸ hh
  have hRight : ∀ Δ, InternalSetTaitProvable T (insert (internalSetApply a q) Δ) →
      InternalSetTaitProvable T (insert (internalSetApply a (internalSetOr p q)) Δ) := by
    intro Δ hQ
    apply hQ.apply_congr_context ha hq hOr _ hRefl hSymm hRel
    intro t ht
    have hPf := (hp.mono_free (empty_subset _)).syntacticSubst ht
    have hQf := (hq.mono_free (empty_subset _)).syntacticSubst ht
    have hId : InternalSetTaitProvable T
        (insert (internalSetSyntacticSubst t q) ({internalSetNeg (internalSetSyntacticSubst t q)} : V)) :=
      internalSetTaitProvable_closed (p := internalSetSyntacticSubst t q)
        ((isInternalSetSequent_singleton_iff.mpr hQf.neg).insert hQf) (by simp) (by simp)
    have hh := hId.or_intro_right_context hPf
    have hEq : internalSetSyntacticSubst t (internalSetOr p q) =
        internalSetOr (internalSetSyntacticSubst t p) (internalSetSyntacticSubst t q) := by
      exact internalSetSubstAt_or zero_mem_ω
    rw [← hEq] at hh
    have hSwap : insert (internalSetSyntacticSubst t (internalSetOr p q))
        ({internalSetNeg (internalSetSyntacticSubst t q)} : V) =
        insert (internalSetNeg (internalSetSyntacticSubst t q))
          ({internalSetSyntacticSubst t (internalSetOr p q)} : V) := by
      ext u
      simp [or_comm]
    exact hSwap ▸ hh
  have hCaseP := signed_of_context hAp hR hΓ hLeft
  have hCaseQ := signed_of_context hAq hR hΓ hRight
  have h' := h.weaken ((hΓ.insert hR).insert
    (isInternalSetFormula_or_iff.mpr ⟨hAp,hAq⟩)) (by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · simp
      · simp [hu])
  exact or_cases_context h' hCaseP hCaseQ

/-- Actual native signed forward and-application law in any side context. -/
theorem internalSetTaitProvable_apply_and_forward {T Γ a p q : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hΓ : IsInternalSetSequent Γ)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetApply a (internalSetAnd p q))) (insert (internalSetAnd (internalSetApply a p) (internalSetApply a q)) Γ)) := by
  have hPred := isInternalSetFormula_and_iff.mpr ⟨hp,hq⟩
  have hL := (internalSetApply_sentence ha hPred).mono_free (empty_subset (ω : V))
  have hR := (isInternalSetFormula_and_iff.mpr
    ⟨internalSetApply_sentence ha hp,internalSetApply_sentence ha hq⟩).mono_free (empty_subset (ω : V))
  apply signed_of_context hL hR hΓ
  intro Δ h
  exact h.apply_and_elim_context ha hp hq hRefl hSymm hRel

/-- Actual native signed backward and-application law in any side context. -/
theorem internalSetTaitProvable_apply_and_backward {T Γ a p q : V}
    (hUnique : InternalSetNameUnique T a)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hΓ : IsInternalSetSequent Γ)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetAnd (internalSetApply a p) (internalSetApply a q))) (insert (internalSetApply a (internalSetAnd p q)) Γ)) := by
  have hPred := isInternalSetFormula_and_iff.mpr ⟨hp,hq⟩
  have hL := (internalSetApply_sentence ha hPred).mono_free (empty_subset (ω : V))
  have hR := (isInternalSetFormula_and_iff.mpr
    ⟨internalSetApply_sentence ha hp,internalSetApply_sentence ha hq⟩).mono_free (empty_subset (ω : V))
  apply signed_of_context hR hL hΓ
  intro Δ h
  exact InternalSetTaitProvable.apply_and_intro_context hUnique ha hp hq
      h.and_elim_left_context h.and_elim_right_context hRefl hSymm hRel

/-- Actual native signed forward or-application law in any side context. -/
theorem internalSetTaitProvable_apply_or_forward {T Γ a p q : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hΓ : IsInternalSetSequent Γ)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetApply a (internalSetOr p q))) (insert (internalSetOr (internalSetApply a p) (internalSetApply a q)) Γ)) := by
  have hPred := isInternalSetFormula_or_iff.mpr ⟨hp,hq⟩
  have hL := (internalSetApply_sentence ha hPred).mono_free (empty_subset (ω : V))
  have hR := (isInternalSetFormula_or_iff.mpr
    ⟨internalSetApply_sentence ha hp,internalSetApply_sentence ha hq⟩).mono_free (empty_subset (ω : V))
  apply signed_of_context hL hR hΓ
  intro Δ h
  exact h.apply_or_elim_context ha hp hq hRefl hSymm hRel

/-- Actual native signed backward or-application law in any side context. -/
theorem internalSetTaitProvable_apply_or_backward {T Γ a p q : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hΓ : IsInternalSetSequent Γ)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetOr (internalSetApply a p) (internalSetApply a q))) (insert (internalSetApply a (internalSetOr p q)) Γ)) := by
  have hPred := isInternalSetFormula_or_iff.mpr ⟨hp,hq⟩
  have hL := (internalSetApply_sentence ha hPred).mono_free (empty_subset (ω : V))
  have hR := (isInternalSetFormula_or_iff.mpr
    ⟨internalSetApply_sentence ha hp,internalSetApply_sentence ha hq⟩).mono_free (empty_subset (ω : V))
  apply signed_of_context hR hL hΓ
  intro Δ h
  exact h.apply_or_intro_context ha hp hq hRefl hSymm hRel

private theorem equivalence_of_signed {T p q : V}
    (hp : IsInternalSetOpenFormula p) (hq : IsInternalSetOpenFormula q)
    (hPQ : InternalSetTaitProvable T (insert (internalSetNeg p) ({q} : V)))
    (hQP : InternalSetTaitProvable T (insert (internalSetNeg q) ({p} : V))) :
    InternalSetTaitProvable T
      ({internalSetAnd (internalSetImp p q) (internalSetImp q p)} : V) :=
  (InternalSetTaitProvable.imp_intro hp hPQ).and_intro
    (InternalSetTaitProvable.imp_intro hq hQP)

/-- Both and-application implications packaged as one actual native
derivation. Uniqueness aligns the conjunction witnesses. -/
theorem internalSetTaitProvable_apply_and_equivalence {T a p q : V}
    (hUnique : InternalSetNameUnique T a)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T ({internalSetAnd
      (internalSetImp (internalSetApply a (internalSetAnd p q)) (internalSetAnd (internalSetApply a p) (internalSetApply a q)))
      (internalSetImp (internalSetAnd (internalSetApply a p) (internalSetApply a q)) (internalSetApply a (internalSetAnd p q)))} : V) := by
  have hPred := isInternalSetFormula_and_iff.mpr ⟨hp,hq⟩
  have hL := (internalSetApply_sentence ha hPred).mono_free (empty_subset (ω : V))
  have hR := (isInternalSetFormula_and_iff.mpr
    ⟨internalSetApply_sentence ha hp,internalSetApply_sentence ha hq⟩).mono_free (empty_subset (ω : V))
  apply equivalence_of_signed hL hR
  · simpa only [insert_empty_eq] using internalSetTaitProvable_apply_and_forward
      ha hp hq (Γ := (∅ : V)) isInternalSetSequent_empty hRefl hSymm hRel
  · simpa only [insert_empty_eq] using internalSetTaitProvable_apply_and_backward
      hUnique ha hp hq (Γ := (∅ : V)) isInternalSetSequent_empty hRefl hSymm hRel

/-- Both or-application implications packaged as one actual native
derivation. No uniqueness premise is needed. -/
theorem internalSetTaitProvable_apply_or_equivalence {T a p q : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T ({internalSetAnd
      (internalSetImp (internalSetApply a (internalSetOr p q)) (internalSetOr (internalSetApply a p) (internalSetApply a q)))
      (internalSetImp (internalSetOr (internalSetApply a p) (internalSetApply a q)) (internalSetApply a (internalSetOr p q)))} : V) := by
  have hPred := isInternalSetFormula_or_iff.mpr ⟨hp,hq⟩
  have hL := (internalSetApply_sentence ha hPred).mono_free (empty_subset (ω : V))
  have hR := (isInternalSetFormula_or_iff.mpr
    ⟨internalSetApply_sentence ha hp,internalSetApply_sentence ha hq⟩).mono_free (empty_subset (ω : V))
  apply equivalence_of_signed hL hR
  · simpa only [insert_empty_eq] using internalSetTaitProvable_apply_or_forward
      ha hp hq (Γ := (∅ : V)) isInternalSetSequent_empty hRefl hSymm hRel
  · simpa only [insert_empty_eq] using internalSetTaitProvable_apply_or_backward
      ha hp hq (Γ := (∅ : V)) isInternalSetSequent_empty hRefl hSymm hRel

end LO.FirstOrder.SetTheory

