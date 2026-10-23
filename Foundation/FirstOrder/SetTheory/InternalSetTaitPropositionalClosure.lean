module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitImplication

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Conjunction introduction with a shared arbitrary native context.
Proofs and formula codes need not be externally standard. -/
theorem InternalSetTaitProvable.and_intro_context {T Γ p q : V}
    (hp : InternalSetTaitProvable T (insert p Γ))
    (hq : InternalSetTaitProvable T (insert q Γ)) :
    InternalSetTaitProvable T (insert (internalSetAnd p q) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hp.sequent.subset (by intro x hx; simp [hx])
  have hP := hp.sequent.2 p (by simp)
  have hQ := hq.sequent.2 q (by simp)
  have hAnd := isInternalSetFormula_and_iff.mpr ⟨hP,hQ⟩
  have hTarget := hΓ.insert hAnd
  have hP' : InternalSetTaitProvable T (insert p (insert (internalSetAnd p q) Γ)) :=
    hp.weaken (hTarget.insert hP) (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))
  have hQ' : InternalSetTaitProvable T (insert q (insert (internalSetAnd p q) Γ)) :=
    hq.weaken (hTarget.insert hQ) (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))
  exact hP'.and_rule hQ' hTarget (by simp)

/-- Eliminate a conjunction by a native identity, disjunction step and
cut, retaining the entire original context. -/
theorem InternalSetTaitProvable.and_elim_left_context {T Γ p q : V}
    (h : InternalSetTaitProvable T (insert (internalSetAnd p q) Γ)) :
    InternalSetTaitProvable T (insert p Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hAnd := h.sequent.2 (internalSetAnd p q) (by simp)
  obtain ⟨hP,hQ⟩ := isInternalSetFormula_and_iff.mp hAnd
  let Δ : V := insert p Γ
  have hΔ : IsInternalSetSequent Δ := hΓ.insert hP
  have hTarget := hΔ.insert hAnd.neg
  have hIdentity : InternalSetTaitProvable T
      (insert (internalSetNeg p) (insert (internalSetNeg q)
        (insert (internalSetNeg (internalSetAnd p q)) Δ))) :=
    internalSetTaitProvable_closed (p := p)
      ((hTarget.insert hQ.neg).insert hP.neg) (by simp [Δ]) (by simp)
  have hNeg : InternalSetTaitProvable T (insert (internalSetNeg (internalSetAnd p q)) Δ) :=
    hIdentity.or_rule hTarget (by simp)
  apply InternalSetTaitProvable.cut (hn := hNeg) (hΓ := hΔ) (hOpen := hAnd)
  exact h.weaken (hΔ.insert hAnd) (by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))

theorem InternalSetTaitProvable.and_elim_right_context {T Γ p q : V}
    (h : InternalSetTaitProvable T (insert (internalSetAnd p q) Γ)) :
    InternalSetTaitProvable T (insert q Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hAnd := h.sequent.2 (internalSetAnd p q) (by simp)
  obtain ⟨hP,hQ⟩ := isInternalSetFormula_and_iff.mp hAnd
  let Δ : V := insert q Γ
  have hΔ : IsInternalSetSequent Δ := hΓ.insert hQ
  have hTarget := hΔ.insert hAnd.neg
  have hIdentity : InternalSetTaitProvable T
      (insert (internalSetNeg p) (insert (internalSetNeg q)
        (insert (internalSetNeg (internalSetAnd p q)) Δ))) :=
    internalSetTaitProvable_closed (p := q)
      ((hTarget.insert hQ.neg).insert hP.neg) (by simp [Δ]) (by simp)
  have hNeg : InternalSetTaitProvable T (insert (internalSetNeg (internalSetAnd p q)) Δ) :=
    hIdentity.or_rule hTarget (by simp)
  apply InternalSetTaitProvable.cut (hn := hNeg) (hΓ := hΔ) (hOpen := hAnd)
  exact h.weaken (hΔ.insert hAnd) (by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))

theorem InternalSetTaitProvable.or_intro_left_context {T Γ p q : V}
    (h : InternalSetTaitProvable T (insert p Γ)) (hq : IsInternalSetOpenFormula q) :
    InternalSetTaitProvable T (insert (internalSetOr p q) Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hp := h.sequent.2 p (by simp)
  have hTarget := hΓ.insert (isInternalSetFormula_or_iff.mpr ⟨hp,hq⟩)
  apply InternalSetTaitProvable.or_rule (p := p) (q := q) (hΓ := hTarget) (hpq := by simp)
  exact h.weaken ((hTarget.insert hq).insert hp) (by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))) )

theorem InternalSetTaitProvable.or_intro_right_context {T Γ p q : V}
    (h : InternalSetTaitProvable T (insert q Γ)) (hp : IsInternalSetOpenFormula p) :
    InternalSetTaitProvable T (insert (internalSetOr p q) Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hq := h.sequent.2 q (by simp)
  have hTarget := hΓ.insert (isInternalSetFormula_or_iff.mpr ⟨hp,hq⟩)
  apply InternalSetTaitProvable.or_rule (p := p) (q := q) (hΓ := hTarget) (hpq := by simp)
  exact h.weaken ((hTarget.insert hq).insert hp) (by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))) )

/-- This is sequent-level implication introduction, not a deduction
theorem changing the native axiom set. -/
theorem InternalSetTaitProvable.imp_intro_context {T Γ p q : V}
    (hp : IsInternalSetOpenFormula p)
    (h : InternalSetTaitProvable T (insert (internalSetNeg p) (insert q Γ))) :
    InternalSetTaitProvable T (insert (internalSetImp p q) Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hq := h.sequent.2 q (by simp)
  have hTarget := hΓ.insert (hp.imp hq)
  apply InternalSetTaitProvable.or_rule (p := internalSetNeg p) (q := q)
    (hΓ := hTarget) (hpq := by simp [internalSetImp])
  exact h.weaken ((hTarget.insert hq).insert hp.neg) (by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp
    · rcases mem_insert.mp hx with rfl | hx
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))) )

theorem InternalSetTaitProvable.and_intro {T p q : V}
    (hp : InternalSetTaitProvable T ({p} : V))
    (hq : InternalSetTaitProvable T ({q} : V)) :
    InternalSetTaitProvable T ({internalSetAnd p q} : V) := by
  have hp' : InternalSetTaitProvable T (insert p ∅) := by simpa only [insert_empty_eq] using hp
  have hq' : InternalSetTaitProvable T (insert q ∅) := by simpa only [insert_empty_eq] using hq
  simpa only [insert_empty_eq] using hp'.and_intro_context hq'

theorem InternalSetTaitProvable.and_elim_left {T p q : V}
    (h : InternalSetTaitProvable T ({internalSetAnd p q} : V)) :
    InternalSetTaitProvable T ({p} : V) := by
  have h' : InternalSetTaitProvable T (insert (internalSetAnd p q) ∅) := by
    simpa only [insert_empty_eq] using h
  simpa only [insert_empty_eq] using h'.and_elim_left_context

theorem InternalSetTaitProvable.and_elim_right {T p q : V}
    (h : InternalSetTaitProvable T ({internalSetAnd p q} : V)) :
    InternalSetTaitProvable T ({q} : V) := by
  have h' : InternalSetTaitProvable T (insert (internalSetAnd p q) ∅) := by
    simpa only [insert_empty_eq] using h
  simpa only [insert_empty_eq] using h'.and_elim_right_context

theorem InternalSetTaitProvable.or_intro_left {T p q : V}
    (h : InternalSetTaitProvable T ({p} : V)) (hq : IsInternalSetOpenFormula q) :
    InternalSetTaitProvable T ({internalSetOr p q} : V) := by
  have h' : InternalSetTaitProvable T (insert p ∅) := by simpa only [insert_empty_eq] using h
  simpa only [insert_empty_eq] using h'.or_intro_left_context hq

theorem InternalSetTaitProvable.or_intro_right {T p q : V}
    (h : InternalSetTaitProvable T ({q} : V)) (hp : IsInternalSetOpenFormula p) :
    InternalSetTaitProvable T ({internalSetOr p q} : V) := by
  have h' : InternalSetTaitProvable T (insert q ∅) := by simpa only [insert_empty_eq] using h
  simpa only [insert_empty_eq] using h'.or_intro_right_context hp

theorem InternalSetTaitProvable.imp_intro {T p q : V}
    (hp : IsInternalSetOpenFormula p)
    (h : InternalSetTaitProvable T (insert (internalSetNeg p) ({q} : V))) :
    InternalSetTaitProvable T ({internalSetImp p q} : V) := by
  have h' : InternalSetTaitProvable T (insert (internalSetNeg p) (insert q ∅)) := by
    simpa only [insert_empty_eq] using h
  simpa only [insert_empty_eq] using h'.imp_intro_context hp

theorem internalSetTaitProvable_imp_refl {T p : V} (hp : IsInternalSetOpenFormula p) :
    InternalSetTaitProvable T ({internalSetImp p p} : V) := by
  apply InternalSetTaitProvable.imp_intro hp
  exact internalSetTaitProvable_closed (p := p)
    ((isInternalSetSequent_singleton_iff.mpr hp).insert hp.neg) (by simp) (by simp)

end LO.FirstOrder.SetTheory
