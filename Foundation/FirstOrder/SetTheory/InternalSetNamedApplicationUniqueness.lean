module

public import Foundation.FirstOrder.SetTheory.InternalSetNameUniqueness
public import Foundation.FirstOrder.SetTheory.InternalSetTaitNamedApplication

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem identity_of_neg_mem {T Γ p : V} (hΓ : IsInternalSetSequent Γ)
    (hp : IsInternalSetOpenFormula p) (hn : internalSetNeg p ∈ Γ) :
    InternalSetTaitProvable T (insert p Γ) :=
  internalSetTaitProvable_closed (p := p) (hΓ.insert hp) (by simp) (by simp [hn])

/-- A unique native name lets an actual named-application proof be read
at any actual instance of that name. The fresh witness, the old witness
term and the entire context are transported by the native eigenvariable
rule. No existence or semantic denotation premise is required. -/
theorem InternalSetNameUnique.apply_instance_context {T Γ a p s : V}
    (hUnique : InternalSetNameUnique T a)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ))
    (hApply : InternalSetTaitProvable T (insert (internalSetApply a p) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetSyntacticSubst s p) Γ) := by
  let t : V := internalSetFvar (0 : V)
  let Δ : V := insert (internalSetSyntacticSubst s p) Γ
  let K : V := insert (internalSetNeg (internalSetSyntacticSubst t a))
    (insert (internalSetNeg (internalSetSyntacticSubst t p))
      (insert (internalSetSyntacticSubst (internalSetTermFreeShift s) p)
        (internalSetShiftSequent Γ)))
  have ha' := ha.mono_free (empty_subset (ω : V))
  have hp' := hp.mono_free (empty_subset (ω : V))
  have ht : IsInternalSetTerm (ω : V) (0 : V) t :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro q hq; simp [hq])
  have hPold := hp'.syntacticSubst hs
  have hAnew := ha'.syntacticSubst ht
  have hPnew := hp'.syntacticSubst ht
  have hAshiftForm := ha'.syntacticSubst hs.termFreeShift
  have hPshiftForm := hp'.syntacticSubst hs.termFreeShift
  have hΔ : IsInternalSetSequent Δ := hΓ.insert hPold
  have hK : IsInternalSetSequent K :=
    ((hΓ.shift.insert hPshiftForm).insert hPnew.neg).insert hAnew.neg
  have hApplyForm := hApply.sequent.2 (internalSetApply a p) (by simp)
  have hApply' : InternalSetTaitProvable T (insert (internalSetApply a p) Δ) :=
    hApply.weaken (hΔ.insert hApplyForm) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hq))))
  have hShiftΔ : internalSetShiftSequent Δ =
      insert (internalSetSyntacticSubst (internalSetTermFreeShift s) p)
        (internalSetShiftSequent Γ) := by
    rw [internalSetShiftSequent_insert,internalSetSyntacticShift_subst_of_closed hp hs]
  apply hApply'.apply_elim ha hp hRefl
  rw [hShiftΔ]
  change InternalSetTaitProvable T K
  have hFreshA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) K) :=
    identity_of_neg_mem hK hAnew (by simp [K])
  have hFreshP : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) K) :=
    identity_of_neg_mem hK hPnew (by simp [K])
  have hOldA := hA.shift
  rw [internalSetShiftSequent_insert,internalSetSyntacticShift_subst_of_closed ha hs] at hOldA
  have hOldA' : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (internalSetTermFreeShift s) a) K) :=
    hOldA.weaken (hK.insert hAshiftForm) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr
          (mem_insert.mpr (.inr hq))))))))
  have hTransport := hUnique.subst_apply_context hp' ht hs.termFreeShift
    hFreshA hOldA' hFreshP hRefl hSymm hRel
  apply hTransport.weaken hK
  intro q hq
  rcases mem_insert.mp hq with rfl | hq
  · simp [K]
  · exact hq

/-- Applications of a unique name to complementary native predicates
are incompatible. This is the negative-negative signed sequent; it does
not assert that either application exists or select a denoted witness. -/
theorem internalSetTaitProvable_apply_neg_incompatible {T a p : V}
    (hUnique : InternalSetNameUnique T a)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetApply a (internalSetNeg p)))
        ({internalSetNeg (internalSetApply a p)} : V)) := by
  let t : V := internalSetFvar (0 : V)
  let Γ : V := insert (internalSetNeg (internalSetApply a (internalSetNeg p)))
    ({internalSetNeg (internalSetApply a p)} : V)
  let K : V := insert (internalSetNeg (internalSetSyntacticSubst t a))
    (insert (internalSetNeg (internalSetSyntacticSubst t p)) Γ)
  have ht : IsInternalSetTerm (ω : V) (0 : V) t :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  have ha' := ha.mono_free (empty_subset (ω : V))
  have hp' := hp.mono_free (empty_subset (ω : V))
  have hApp := internalSetApply_sentence ha hp
  have hNApp := internalSetApply_sentence ha hp.neg
  have hApp' := hApp.mono_free (empty_subset (ω : V))
  have hNApp' := hNApp.mono_free (empty_subset (ω : V))
  have hΓ : IsInternalSetSequent Γ :=
    (isInternalSetSequent_singleton_iff.mpr hApp'.neg).insert hNApp'.neg
  have hK : IsInternalSetSequent K :=
    (hΓ.insert (hp'.syntacticSubst ht).neg).insert (ha'.syntacticSubst ht).neg
  have hShiftΓ : internalSetShiftSequent Γ = Γ := by
    apply internalSetShiftSequent_eq_self_of_sentences
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hNApp.neg
    · exact (mem_singleton_iff.mp hq) ▸ hApp.neg
  have hApply : InternalSetTaitProvable T (insert (internalSetApply a p) Γ) :=
    identity_of_neg_mem hΓ hApp' (by simp [Γ])
  apply hApply.apply_elim ha hp hRefl
  rw [hShiftΓ]
  change InternalSetTaitProvable T K
  have hFreshA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) K) :=
    identity_of_neg_mem hK (ha'.syntacticSubst ht) (by simp [K])
  have hOther : InternalSetTaitProvable T
      (insert (internalSetApply a (internalSetNeg p)) K) :=
    identity_of_neg_mem hK hNApp' (by simp [K,Γ])
  have hNotP := hUnique.apply_instance_context ha hp.neg ht hFreshA hOther hRefl hSymm hRel
  rw [internalSetSyntacticSubst_neg t hp'] at hNotP
  apply hNotP.weaken hK
  intro q hq
  rcases mem_insert.mp hq with rfl | hq
  · simp [K]
  · exact hq

end LO.FirstOrder.SetTheory
