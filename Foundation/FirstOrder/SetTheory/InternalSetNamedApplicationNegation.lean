module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitNamedApplication
public import Foundation.FirstOrder.SetTheory.InternalSetNamedApplicationUniqueness

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Actual name existence gives the positive-positive application cases
sequent. This is the direction not-Apply(p) implies Apply(not-p), and
does not require name uniqueness. All original side formulas are retained. -/
theorem InternalSetTaitProvable.apply_cases {T Γ a p : V}
    (hA : InternalSetTaitProvable T (insert (internalSetExs a) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetApply a p) (insert (internalSetApply a (internalSetNeg p)) Γ)) := by
  let G : V := internalSetApply a p
  let H : V := internalSetApply a (internalSetNeg p)
  let Δ : V := insert G (insert H Γ)
  let t : V := internalSetFvar (0 : V)
  let A : V := internalSetSyntacticSubst t a
  let P : V := internalSetSyntacticSubst t p
  let Ξ : V := insert (internalSetNeg A) (internalSetShiftSequent Δ)
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro q hq; simp [hq])
  have hG : IsInternalSetSentence G := internalSetApply_sentence ha hp
  have hH : IsInternalSetSentence H := internalSetApply_sentence ha hp.neg
  have hΔ : IsInternalSetSequent Δ :=
    (hΓ.insert (hH.mono_free (empty_subset _))).insert (hG.mono_free (empty_subset _))
  have ht : IsInternalSetTerm (ω : V) (0 : V) t :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  have hAf : IsInternalSetOpenFormula A := (ha.mono_free (empty_subset _)).syntacticSubst ht
  have hPf : IsInternalSetOpenFormula P := (hp.mono_free (empty_subset _)).syntacticSubst ht
  have hΞ : IsInternalSetSequent Ξ := hΔ.shift.insert hAf.neg
  have hGmem : G ∈ internalSetShiftSequent Δ := by
    rw [← internalSetSyntacticShift_eq_self_of_sentence hG]
    exact mem_internalSetShiftSequent.mpr ⟨G,by simp [Δ],rfl⟩
  have hHmem : H ∈ internalSetShiftSequent Δ := by
    rw [← internalSetSyntacticShift_eq_self_of_sentence hH]
    exact mem_internalSetShiftSequent.mpr ⟨H,by simp [Δ],rfl⟩
  have hApos : InternalSetTaitProvable T (insert A Ξ) :=
    internalSetTaitProvable_closed (p := A) (hΞ.insert hAf) (by simp) (by simp [Ξ])
  have hNegP : InternalSetTaitProvable T (insert (internalSetNeg P) Ξ) := by
    let Θ : V := insert (internalSetNeg P) Ξ
    have hΘ : IsInternalSetSequent Θ := hΞ.insert hPf.neg
    have hAΘ : InternalSetTaitProvable T (insert A Θ) :=
      hApos.weaken (hΘ.insert hAf) (by
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · simp
        · simp [Θ,hq])
    have hPΘ : InternalSetTaitProvable T (insert P Θ) :=
      internalSetTaitProvable_closed (p := P) (hΘ.insert hPf) (by simp) (by simp [Θ])
    have hApply := InternalSetTaitProvable.apply_intro ha hp ht hAΘ hPΘ hRefl hSymm hRel
    apply hApply.weaken hΘ
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp only [Θ,Ξ,mem_insert]
      exact Or.inr (Or.inr hGmem)
    · exact hq
  have hPosP : InternalSetTaitProvable T (insert P Ξ) := by
    let Θ : V := insert P Ξ
    have hΘ : IsInternalSetSequent Θ := hΞ.insert hPf
    have hAΘ : InternalSetTaitProvable T (insert A Θ) :=
      hApos.weaken (hΘ.insert hAf) (by
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · simp
        · simp [Θ,hq])
    have hPΘ : InternalSetTaitProvable T
        (insert (internalSetSyntacticSubst t (internalSetNeg p)) Θ) := by
      rw [internalSetSyntacticSubst_neg t hp]
      exact internalSetTaitProvable_closed (p := P) (hΘ.insert hPf.neg)
        (by simp [Θ]) (mem_insert.mpr (.inl rfl))
    have hApply := InternalSetTaitProvable.apply_intro ha hp.neg ht hAΘ hPΘ hRefl hSymm hRel
    apply hApply.weaken hΘ
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp only [Θ,Ξ,mem_insert]
      exact Or.inr (Or.inr hHmem)
    · exact hq
  have hCase : InternalSetTaitProvable T Ξ := hPosP.cut hNegP hΞ hPf
  have hAΔ : InternalSetTaitProvable T (insert (internalSetExs a) Δ) :=
    hA.weaken (hΔ.insert (isInternalSetFormula_exs_iff.mpr ⟨zero_mem_ω,
      by simpa only [num_succ_def,cast_zero_def] using ha.mono_free (empty_subset (ω : V))⟩))
      (by intro q hq; rcases mem_insert.mp hq with rfl | hq
          · simp
          · simp [Δ,hq])
  apply hAΔ.exs_elim (ha.mono_free (empty_subset _)) hΔ
  rw [internalSetSyntacticFree_eq_subst_of_closed ha]
  exact hCase

/-- Cut the positive-positive cases sequent against an actual negative
application proof. Name existence, but not uniqueness, is needed here. -/
theorem InternalSetTaitProvable.apply_neg_of_not_apply {T Γ a p : V}
    (hA : InternalSetTaitProvable T (insert (internalSetExs a) Γ))
    (hNot : InternalSetTaitProvable T (insert (internalSetNeg (internalSetApply a p)) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetApply a (internalSetNeg p)) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro q hq; simp [hq])
  have hG := (internalSetApply_sentence ha hp).mono_free (empty_subset (ω : V))
  have hH := (internalSetApply_sentence ha hp.neg).mono_free (empty_subset (ω : V))
  have hNot' : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetApply a p))
        (insert (internalSetApply a (internalSetNeg p)) Γ)) :=
    hNot.weaken ((hΓ.insert hH).insert hG.neg) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · simp [hq])
  exact (hA.apply_cases ha hp hRefl hSymm hRel).cut hNot' (hΓ.insert hH) hG

/-- Uniqueness gives the opposite negation direction, without requiring
existence: two applications to complementary predicates cannot coexist. -/
theorem InternalSetTaitProvable.not_apply_of_apply_neg {T Γ a p : V}
    (hN : InternalSetTaitProvable T (insert (internalSetApply a (internalSetNeg p)) Γ))
    (hUnique : InternalSetNameUnique T a)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetApply a p)) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hN.sequent.subset (by intro q hq; simp [hq])
  have hG := (internalSetApply_sentence ha hp).mono_free (empty_subset (ω : V))
  have hH := (internalSetApply_sentence ha hp.neg).mono_free (empty_subset (ω : V))
  let Δ : V := insert (internalSetNeg (internalSetApply a p)) Γ
  have hΔ : IsInternalSetSequent Δ := hΓ.insert hG.neg
  have hN' : InternalSetTaitProvable T (insert (internalSetApply a (internalSetNeg p)) Δ) :=
    hN.weaken (hΔ.insert hH) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · simp [Δ,hq])
  have hIncomp := internalSetTaitProvable_apply_neg_incompatible
    hUnique ha hp hRefl hSymm hRel
  have hIncomp' : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetApply a (internalSetNeg p))) Δ) :=
    hIncomp.weaken (hΔ.insert hH.neg) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · simp [Δ,mem_singleton_iff.mp hq])
  exact hN'.cut hIncomp' hΔ hH

/-- Actual existence and uniqueness produce both implication proofs as
one native conjunction. This is syntax-level Boolean negation transport,
not an equality of raw formula codes or a semantic truth-reflection rule. -/
theorem internalSetTaitProvable_apply_negation_equivalence {T a p : V}
    (hExists : InternalSetTaitProvable T ({internalSetExs a} : V))
    (hUnique : InternalSetNameUnique T a)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T ({internalSetAnd
      (internalSetImp (internalSetApply a (internalSetNeg p)) (internalSetNeg (internalSetApply a p)))
      (internalSetImp (internalSetNeg (internalSetApply a p)) (internalSetApply a (internalSetNeg p)))} : V) := by
  have hG := (internalSetApply_sentence ha hp).mono_free (empty_subset (ω : V))
  have hH := (internalSetApply_sentence ha hp.neg).mono_free (empty_subset (ω : V))
  have hForward := InternalSetTaitProvable.imp_intro hH
    (internalSetTaitProvable_apply_neg_incompatible hUnique ha hp hRefl hSymm hRel)
  have hExists' : InternalSetTaitProvable T (insert (internalSetExs a) (∅ : V)) := by
    simpa only [insert_empty_eq] using hExists
  have hCases := hExists'.apply_cases ha hp hRefl hSymm hRel
  have hCases' : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetNeg (internalSetApply a p)))
        ({internalSetApply a (internalSetNeg p)} : V)) := by
    simpa only [internalSetNeg_neg hG,insert_empty_eq] using hCases
  exact hForward.and_intro (InternalSetTaitProvable.imp_intro hG.neg hCases')

end LO.FirstOrder.SetTheory
