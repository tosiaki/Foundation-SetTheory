module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitImplication
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionNegation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Shifting preserves inclusion of native sequent contexts. -/
theorem internalSetShiftSequent_mono {Γ Δ : V} (h : Γ ⊆ Δ) :
    internalSetShiftSequent Γ ⊆ internalSetShiftSequent Δ := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_internalSetShiftSequent.mp hq
  exact mem_internalSetShiftSequent.mpr ⟨p, h p hp, rfl⟩

/-- Universal introduction with a shared native context. Weakening adds
the principal formula only after shifting the original context. -/
theorem InternalSetTaitProvable.all_intro_context {T Γ p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T
      (insert (internalSetSyntacticFree p) (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T (insert (internalSetAll p) Γ) := by
  have hAll : IsInternalSetOpenFormula (internalSetAll p) :=
    isInternalSetFormula_all_iff.mpr ⟨zero_mem_ω, by simpa only [num_succ_def, cast_zero_def] using hp⟩
  have hTarget := hΓ.insert hAll
  apply InternalSetTaitProvable.all_rule (p := p) (hΓ := hTarget) (hp := by simp)
  apply h.weaken (hTarget.shift.insert hp.syntacticFree)
  intro q hq
  rcases mem_insert.mp hq with rfl | hq
  · simp
  · exact mem_insert.mpr (Or.inr
      (internalSetShiftSequent_mono (by intro r hr; exact mem_insert.mpr (Or.inr hr)) q hq))

/-- Existential introduction with a shared arbitrary native sequent. -/
theorem InternalSetTaitProvable.exs_intro_context {T Γ p t : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ)) :
    InternalSetTaitProvable T (insert (internalSetExs p) Γ) := by
  have hExs : IsInternalSetOpenFormula (internalSetExs p) :=
    isInternalSetFormula_exs_iff.mpr ⟨zero_mem_ω, by simpa only [num_succ_def, cast_zero_def] using hp⟩
  have hTarget := hΓ.insert hExs
  apply InternalSetTaitProvable.exs_rule (p := p) (hΓ := hTarget) (hp := by simp) (ht := ht)
  apply h.weaken (hTarget.insert (hp.syntacticSubst ht))
  intro q hq
  rcases mem_insert.mp hq with rfl | hq
  · simp
  · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr hq)))

/-- Universal introduction for an arbitrary native body. The premise uses
the checker's actual fresh-variable operation, not an external quotation. -/
theorem InternalSetTaitProvable.all_intro {T p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (h : InternalSetTaitProvable T ({internalSetSyntacticFree p} : V)) :
    InternalSetTaitProvable T ({internalSetAll p} : V) := by
  have hAll : IsInternalSetOpenFormula (internalSetAll p) :=
    isInternalSetFormula_all_iff.mpr ⟨zero_mem_ω, by simpa only [num_succ_def, cast_zero_def] using hp⟩
  have hΓ := isInternalSetSequent_singleton_iff.mpr hAll
  exact (h.weaken (hΓ.shift.insert hp.syntacticFree) (by simp)).all_rule hΓ (by simp)

/-- Existential introduction uses a valid native term and the literal
capture-avoiding substitution from the proof checker. -/
theorem InternalSetTaitProvable.exs_intro {T p t : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (h : InternalSetTaitProvable T ({internalSetSyntacticSubst t p} : V)) :
    InternalSetTaitProvable T ({internalSetExs p} : V) := by
  have hExs : IsInternalSetOpenFormula (internalSetExs p) :=
    isInternalSetFormula_exs_iff.mpr ⟨zero_mem_ω, by simpa only [num_succ_def, cast_zero_def] using hp⟩
  have hΓ := isInternalSetSequent_singleton_iff.mpr hExs
  exact (h.weaken (hΓ.insert (hp.syntacticSubst ht)) (by simp)).exs_rule hΓ (by simp) ht

/-- The native universal-instantiation sequent is derivable without any
theory axioms, including for internally nonstandard bodies and terms. -/
theorem internalSetTaitProvable_all_instance {T p t : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetAll p)) ({internalSetSyntacticSubst t p} : V)) := by
  have hAll : IsInternalSetOpenFormula (internalSetAll p) :=
    isInternalSetFormula_all_iff.mpr ⟨zero_mem_ω, by simpa only [num_succ_def, cast_zero_def] using hp⟩
  have hSub := hp.syntacticSubst ht
  let Γ : V := insert (internalSetNeg (internalSetAll p)) ({internalSetSyntacticSubst t p} : V)
  have hΓ : IsInternalSetSequent Γ :=
    (isInternalSetSequent_singleton_iff.mpr hSub).insert hAll.neg
  have hClosed : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst t (internalSetNeg p)) Γ) := by
    apply internalSetTaitProvable_closed (p := internalSetSyntacticSubst t p)
      (hΓ.insert (hp.neg.syntacticSubst ht))
    · simp [Γ]
    · rw [← internalSetSyntacticSubst_neg t hp]
      simp
  exact hClosed.exs_rule hΓ (by simp [Γ]) ht

/-- Universal elimination is a genuine cut with the native instantiation
sequent; it does not assume that the supplied proof has standard length. -/
theorem InternalSetTaitProvable.all_elim {T p t : V}
    (h : InternalSetTaitProvable T ({internalSetAll p} : V))
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetTaitProvable T ({internalSetSyntacticSubst t p} : V) := by
  have hAll : IsInternalSetOpenFormula (internalSetAll p) :=
    isInternalSetSequent_singleton_iff.mp h.sequent
  have hΓ := isInternalSetSequent_singleton_iff.mpr (hp.syntacticSubst ht)
  exact (h.weaken (hΓ.insert hAll) (by simp)).cut
    (internalSetTaitProvable_all_instance hp ht) hΓ hAll

/-- Universal elimination also retains any surrounding native context. -/
theorem InternalSetTaitProvable.all_elim_context {T Γ p t : V}
    (h : InternalSetTaitProvable T (insert (internalSetAll p) Γ))
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro q hq; simp [hq])
  have hAll := h.sequent.2 (internalSetAll p) (by simp)
  let Δ : V := insert (internalSetSyntacticSubst t p) Γ
  have hΔ : IsInternalSetSequent Δ := hΓ.insert (hp.syntacticSubst ht)
  have hPos : InternalSetTaitProvable T (insert (internalSetAll p) Δ) :=
    h.weaken (hΔ.insert hAll) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr hq))))
  have hNeg : InternalSetTaitProvable T (insert (internalSetNeg (internalSetAll p)) Δ) :=
    (internalSetTaitProvable_all_instance (T := T) hp ht).weaken (hΔ.insert hAll.neg) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (mem_singleton_iff.mp hq)))))
  exact hPos.cut hNeg hΔ hAll

/-- Existential elimination into any native sequent. The case proof is
checked in the actual shifted eigenvariable context. -/
theorem InternalSetTaitProvable.exs_elim {T p Γ : V}
    (h : InternalSetTaitProvable T (insert (internalSetExs p) Γ))
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hΓ : IsInternalSetSequent Γ)
    (hCase : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticFree p)) (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T Γ := by
  have hExs : IsInternalSetOpenFormula (internalSetExs p) :=
    isInternalSetFormula_exs_iff.mpr ⟨zero_mem_ω, by simpa only [num_succ_def, cast_zero_def] using hp⟩
  let Δ : V := insert (internalSetNeg (internalSetExs p)) Γ
  have hΔ : IsInternalSetSequent Δ := hΓ.insert hExs.neg
  have hShift : internalSetShiftSequent Γ ⊆ internalSetShiftSequent Δ := by
    exact internalSetShiftSequent_mono (by intro q hq; exact mem_insert.mpr (Or.inr hq))
  have hPrem : InternalSetTaitProvable T
      (insert (internalSetSyntacticFree (internalSetNeg p)) (internalSetShiftSequent Δ)) := by
    rw [internalSetSyntacticFree_neg hp]
    apply hCase.weaken (hΔ.shift.insert hp.syntacticFree.neg)
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · exact mem_insert.mpr (Or.inr (hShift q hq))
  have hNeg : InternalSetTaitProvable T Δ :=
    hPrem.all_rule hΔ (by simp [Δ])
  exact h.cut hNeg hΓ hExs

end LO.FirstOrder.SetTheory
