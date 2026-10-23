module

public import Foundation.FirstOrder.SetTheory.InternalSetNameUniqueness

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Actual signed positive atomic diagrams between two native unary names.
All native term labels are quantified, not just externally quoted labels. -/
def InternalSetNameRel (T r a b : V) : Prop :=
  ∀ s t, IsInternalSetTerm (ω : V) (0 : V) s →
    IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetNeg (internalSetSyntacticSubst s a))
        (insert (internalSetNeg (internalSetSyntacticSubst t b))
          ({internalSetRel r s t} : V)))

/-- The corresponding negative atom is native NRel, not a host negation
of the assertion that a positive proof exists. -/
def InternalSetNameNRel (T r a b : V) : Prop :=
  ∀ s t, IsInternalSetTerm (ω : V) (0 : V) s →
    IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetNeg (internalSetSyntacticSubst s a))
        (insert (internalSetNeg (internalSetSyntacticSubst t b))
          ({internalSetNRel r s t} : V)))

instance InternalSetNameRel.definable : ℒₛₑₜ-relation₄[V] InternalSetNameRel := by
  unfold InternalSetNameRel
  definability

instance InternalSetNameNRel.definable : ℒₛₑₜ-relation₄[V] InternalSetNameNRel := by
  unfold InternalSetNameNRel
  definability

/-- Add a common grammatical context to a two-guard signed derivation. -/
theorem InternalSetTaitProvable.signed_binary_context {T A B P Γ : V}
    (h : InternalSetTaitProvable T
      (insert (internalSetNeg A) (insert (internalSetNeg B) ({P} : V))))
    (hΓ : IsInternalSetSequent Γ) :
    InternalSetTaitProvable T
      (insert (internalSetNeg A) (insert (internalSetNeg B) (insert P Γ))) := by
  have hA := h.sequent.2 (internalSetNeg A) (by simp)
  have hB := h.sequent.2 (internalSetNeg B) (by simp)
  have hP := h.sequent.2 P (by simp)
  apply h.weaken (((hΓ.insert hP).insert hB).insert hA)
  intro q hq
  rcases mem_insert.mp hq with rfl | hq
  · simp
  rcases mem_insert.mp hq with rfl | hq
  · simp
  · simp [mem_singleton_iff.mp hq]

/-- Two actual positive guard proofs discharge a signed binary diagram
by two native cuts. No backwards grammar inference on raw guards is used. -/
theorem InternalSetTaitProvable.signed_binary_of_instances {T A B P Γ : V}
    (h : InternalSetTaitProvable T
      (insert (internalSetNeg A) (insert (internalSetNeg B) ({P} : V))))
    (hA : InternalSetTaitProvable T (insert A Γ))
    (hB : InternalSetTaitProvable T (insert B Γ)) :
    InternalSetTaitProvable T (insert P Γ) := by
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro q hq; simp [hq])
  have hAf := hA.sequent.2 A (by simp)
  have hBf := hB.sequent.2 B (by simp)
  have hPf := h.sequent.2 P (by simp)
  let Δ : V := insert (internalSetNeg B) (insert P Γ)
  have hΔ : IsInternalSetSequent Δ := (hΓ.insert hPf).insert hBf.neg
  have hA' := hA.weaken (hΔ.insert hAf) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · simp [Δ,hq])
  have hNotB : InternalSetTaitProvable T Δ :=
    hA'.cut (h.signed_binary_context hΓ) hΔ hAf
  have hB' := hB.weaken ((hΓ.insert hPf).insert hBf) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · simp [hq])
  exact hB'.cut hNotB (hΓ.insert hPf) hBf

theorem InternalSetNameRel.mono {T U r a b : V}
    (h : InternalSetNameRel T r a b) (hTU : T ⊆ U) : InternalSetNameRel U r a b := by
  intro s t hs ht
  exact (h s t hs ht).mono hTU

theorem InternalSetNameNRel.mono {T U r a b : V}
    (h : InternalSetNameNRel T r a b) (hTU : T ⊆ U) : InternalSetNameNRel U r a b := by
  intro s t hs ht
  exact (h s t hs ht).mono hTU

theorem InternalSetNameRel.context {T r a b s t Γ : V}
    (h : InternalSetNameRel T r a b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hΓ : IsInternalSetSequent Γ) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst s a))
        (insert (internalSetNeg (internalSetSyntacticSubst t b)) (insert (internalSetRel r s t) Γ))) :=
  (h s t hs ht).signed_binary_context hΓ

theorem InternalSetNameNRel.context {T r a b s t Γ : V}
    (h : InternalSetNameNRel T r a b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hΓ : IsInternalSetSequent Γ) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst s a))
        (insert (internalSetNeg (internalSetSyntacticSubst t b)) (insert (internalSetNRel r s t) Γ))) :=
  (h s t hs ht).signed_binary_context hΓ

theorem InternalSetNameRel.of_instances {T r a b s t Γ : V}
    (h : InternalSetNameRel T r a b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ))
    (hB : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ)) :
    InternalSetTaitProvable T (insert (internalSetRel r s t) Γ) :=
  (h s t hs ht).signed_binary_of_instances hA hB

theorem InternalSetNameNRel.of_instances {T r a b s t Γ : V}
    (h : InternalSetNameNRel T r a b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ))
    (hB : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ)) :
    InternalSetTaitProvable T (insert (internalSetNRel r s t) Γ) :=
  (h s t hs ht).signed_binary_of_instances hA hB

private theorem signed_binary_of_context_rule {T a b : V} (P : V → V → V)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hP : ∀ s t, IsInternalSetTerm (ω : V) (0 : V) s →
      IsInternalSetTerm (ω : V) (0 : V) t → IsInternalSetOpenFormula (P s t))
    (hRule : ∀ s t Γ, IsInternalSetTerm (ω : V) (0 : V) s →
      IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ) →
      InternalSetTaitProvable T (insert (P s t) Γ)) :
    ∀ s t, IsInternalSetTerm (ω : V) (0 : V) s →
      IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetNeg (internalSetSyntacticSubst s a))
        (insert (internalSetNeg (internalSetSyntacticSubst t b)) ({P s t} : V))) := by
  intro s t hs ht
  let Γ : V := insert (internalSetNeg (internalSetSyntacticSubst s a))
    (insert (internalSetNeg (internalSetSyntacticSubst t b)) ({P s t} : V))
  have hAf := (ha.mono_free (empty_subset (ω : V))).syntacticSubst hs
  have hBf := (hb.mono_free (empty_subset (ω : V))).syntacticSubst ht
  have hΓ : IsInternalSetSequent Γ :=
    ((isInternalSetSequent_singleton_iff.mpr (hP s t hs ht)).insert hBf.neg).insert hAf.neg
  have hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ) :=
    internalSetTaitProvable_closed (p := internalSetSyntacticSubst s a)
      (hΓ.insert hAf) (by simp) (by simp [Γ])
  have hB : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ) :=
    internalSetTaitProvable_closed (p := internalSetSyntacticSubst t b)
      (hΓ.insert hBf) (by simp) (by simp [Γ])
  exact (hRule s t Γ hs ht hA hB).weaken hΓ (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · exact hq)

/-- Build a signed positive diagram from an actual contextual proof rule.
The grammar hypotheses are essential: malformed name-instance premises
could otherwise make the contextual rule vacuous. -/
theorem InternalSetNameRel.of_context_rule {T r a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b) (hr : r ∈ (2 : V))
    (hRule : ∀ s t Γ, IsInternalSetTerm (ω : V) (0 : V) s →
      IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ) →
      InternalSetTaitProvable T (insert (internalSetRel r s t) Γ)) :
    InternalSetNameRel T r a b :=
  signed_binary_of_context_rule (fun s t ↦ internalSetRel r s t) ha hb
    (fun _ _ hs ht ↦ isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,hr,hs,ht⟩) hRule

theorem InternalSetNameNRel.of_context_rule {T r a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b) (hr : r ∈ (2 : V))
    (hRule : ∀ s t Γ, IsInternalSetTerm (ω : V) (0 : V) s →
      IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ) →
      InternalSetTaitProvable T (insert (internalSetNRel r s t) Γ)) :
    InternalSetNameNRel T r a b :=
  signed_binary_of_context_rule (fun s t ↦ internalSetNRel r s t) ha hb
    (fun _ _ hs ht ↦ isInternalSetFormula_nrel_iff.mpr ⟨zero_mem_ω,hr,hs,ht⟩) hRule

/-- Existing name uniqueness is exactly its positive equality diagram. -/
theorem InternalSetNameRel.of_unique {T a : V} (h : InternalSetNameUnique T a) :
    InternalSetNameRel T (0 : V) a a := h

/-- Equality diagrams reverse using the actual native symmetry axiom. -/
theorem InternalSetNameRel.eq_symm {T a b : V}
    (h : InternalSetNameRel T (0 : V) a b)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T) :
    InternalSetNameRel T (0 : V) b a := by
  apply InternalSetNameRel.of_context_rule hb ha (by simp)
  intro s t Γ hs ht hB hA
  exact (h.of_instances ht hs hA hB).eq_symm_context hSymm

/-- Negative equality diagrams reverse by identity, symmetry and cut;
this is not a host-level contraposition of provability. -/
theorem InternalSetNameNRel.eq_symm {T a b : V}
    (h : InternalSetNameNRel T (0 : V) a b)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T) :
    InternalSetNameNRel T (0 : V) b a := by
  apply InternalSetNameNRel.of_context_rule hb ha (by simp)
  intro s t Γ hs ht hB hA
  have hΓ : IsInternalSetSequent Γ := hB.sequent.subset (by intro q hq; simp [hq])
  have hEq : IsInternalSetOpenFormula (internalSetRel (0 : V) s t) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,by simp,hs,ht⟩
  have hEqRev : IsInternalSetOpenFormula (internalSetRel (0 : V) t s) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,by simp,ht,hs⟩
  let Δ : V := insert (internalSetNRel (0 : V) s t) Γ
  have hΔ : IsInternalSetSequent Δ := hΓ.insert
    (isInternalSetFormula_nrel_iff.mpr ⟨zero_mem_ω,by simp,hs,ht⟩)
  have hPos : InternalSetTaitProvable T (insert (internalSetRel (0 : V) s t) Δ) :=
    internalSetTaitProvable_closed (p := internalSetRel (0 : V) s t)
      (hΔ.insert hEq) (by simp) (by simp [Δ,internalSetNeg_rel])
  have hPosRev := hPos.eq_symm_context hSymm
  have hNeg := h.of_instances ht hs hA hB
  have hNeg' : InternalSetTaitProvable T (insert (internalSetNeg (internalSetRel (0 : V) t s)) Δ) := by
    rw [internalSetNeg_rel]
    exact hNeg.weaken (hΔ.insert
      (by simpa only [internalSetNeg_rel] using hEqRev.neg)) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · simp [Δ,hq])
  exact hPosRev.cut hNeg' hΔ hEqRev

end LO.FirstOrder.SetTheory
