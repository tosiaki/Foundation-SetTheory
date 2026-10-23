module

public import Foundation.FirstOrder.SetTheory.InternalSetInsertNameUniqueness

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fresh_term (n : ℕ) :
    IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (n : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,ofNat_mem_ω n⟩

/-- Eliminate an insertion name into an arbitrary open conclusion.
The callback receives actual child and insertion-graph proofs, together
with the inclusion of the twice-shifted old context. Both fresh witnesses
shift the entire old conclusion, not just selected parameters. -/
theorem InternalSetTaitProvable.insertName_elim_into {T Γ a b s R : V}
    (h : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst s (internalSetInsertName a b)) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hR : IsInternalSetOpenFormula R)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hBuild : ∀ Δ, IsInternalSetSequent Δ →
      internalSetShiftSequent (internalSetShiftSequent Γ) ⊆ Δ →
      InternalSetTaitProvable T
        (insert (internalSetSyntacticSubst (internalSetFvar (1 : V)) a) Δ) →
      InternalSetTaitProvable T
        (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) b) Δ) →
      InternalSetTaitProvable T (insert
        (internalSetInsertGraph (internalSetTermFreeShift (internalSetTermFreeShift s))
          (internalSetFvar (1 : V)) (internalSetFvar (0 : V))) Δ) →
      InternalSetTaitProvable T
        (insert (internalSetSyntacticShift (internalSetSyntacticShift R)) Δ)) :
    InternalSetTaitProvable T (insert R Γ) := by
  let Θ : V := insert R Γ
  let I : V := internalSetInsertGraph (internalSetTermFreeShift (internalSetTermFreeShift s))
    (internalSetFvar (1 : V)) (internalSetFvar (0 : V))
  let A : V := internalSetSyntacticSubst (internalSetFvar (1 : V)) a
  let B : V := internalSetSyntacticSubst (internalSetFvar (0 : V)) b
  let Δ : V := insert (internalSetNeg A) (insert (internalSetNeg B)
    (insert (internalSetNeg I) (internalSetShiftSequent (internalSetShiftSequent Θ))))
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro p hp; simp [hp])
  have hΘ : IsInternalSetSequent Θ := hΓ.insert hR
  have hA : IsInternalSetOpenFormula A :=
    (ha.mono_free (empty_subset _)).syntacticSubst (fresh_term 1)
  have hB : IsInternalSetOpenFormula B :=
    (hb.mono_free (empty_subset _)).syntacticSubst (fresh_term 0)
  have hI : IsInternalSetOpenFormula I :=
    internalSetInsertGraph_formula hs.termFreeShift.termFreeShift (fresh_term 1) (fresh_term 0)
  have hΔ : IsInternalSetSequent Δ :=
    ((hΘ.shift.shift.insert hI.neg).insert hB.neg).insert hA.neg
  have hInput := h.weaken
    (hΘ.insert (h.sequent.2 (internalSetSyntacticSubst s (internalSetInsertName a b)) (by simp)))
    (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simp
      · simp [Θ,hp])
  apply hInput.insertName_elim ha hb hs hRefl
  change InternalSetTaitProvable T Δ
  have hApos : InternalSetTaitProvable T (insert A Δ) :=
    internalSetTaitProvable_closed (p := A) (hΔ.insert hA) (by simp) (by simp [Δ])
  have hBpos : InternalSetTaitProvable T (insert B Δ) :=
    internalSetTaitProvable_closed (p := B) (hΔ.insert hB) (by simp) (by simp [Δ])
  have hIpos : InternalSetTaitProvable T (insert I Δ) :=
    internalSetTaitProvable_closed (p := I) (hΔ.insert hI) (by simp) (by simp [Δ])
  have hOld : internalSetShiftSequent (internalSetShiftSequent Γ) ⊆ Δ := by
    intro p hp
    have hIncl : Γ ⊆ Θ := by intro q hq; simp [Θ,hq]
    have hh := internalSetShiftSequent_mono (internalSetShiftSequent_mono hIncl) p hp
    simp [Δ,hh]
  have hOut := hBuild Δ hΔ hOld hApos hBpos hIpos
  have hRΔ : internalSetSyntacticShift (internalSetSyntacticShift R) ∈ Δ := by
    have hh : internalSetSyntacticShift (internalSetSyntacticShift R) ∈
        internalSetShiftSequent (internalSetShiftSequent Θ) :=
      mem_internalSetShiftSequent.mpr ⟨internalSetSyntacticShift R,
        mem_internalSetShiftSequent.mpr ⟨R,by simp [Θ],rfl⟩,rfl⟩
    simp [Δ,hh]
  exact hOut.weaken hΔ (by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hRΔ
    · exact hp)

end LO.FirstOrder.SetTheory
