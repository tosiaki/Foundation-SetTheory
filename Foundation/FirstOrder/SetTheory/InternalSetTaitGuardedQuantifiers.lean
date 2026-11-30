module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitClosedQuantifiers
public import Foundation.FirstOrder.SetTheory.OmegaClassIteration

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Package two entries of a one-sided sequent into one disjunction. -/
theorem InternalSetTaitProvable.or_pack_context {T Γ p q : V}
    (h : InternalSetTaitProvable T (insert p (insert q Γ))) :
    InternalSetTaitProvable T (insert (internalSetOr p q) Γ) := by
  have hΓ := h.sequent.subset (Δ := Γ) (by intro x hx; simp [hx])
  have hp := h.sequent.2 p (by simp)
  have hq := h.sequent.2 q (by simp)
  have hΔ := hΓ.insert (isInternalSetFormula_or_iff.mpr ⟨hp, hq⟩)
  apply InternalSetTaitProvable.or_rule (p := p) (q := q) (hΓ := hΔ) (hpq := by simp)
  apply h.weaken ((hΔ.insert hq).insert hp)
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · simp
  · rcases mem_insert.mp hx with rfl | hx
    · simp
    · simp [hx]

/-- Introduce a relativized universal quantifier. The eigenvariable zero
is guarded separately, while the whole old context shifts, including its
old free-variable guards. No closedness assumption on that context is needed. -/
theorem InternalSetTaitProvable.guarded_all_intro_context {T Γ G p : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) G))
        (insert (internalSetSyntacticFree p) (internalSetShiftSequent Γ)))) :
    InternalSetTaitProvable T (insert (internalSetAll (internalSetOr (internalSetNeg G) p)) Γ) := by
  have hG' := hG.mono_free (empty_subset (ω : V))
  apply InternalSetTaitProvable.all_intro_context
    (isInternalSetFormula_or_iff.mpr ⟨hG'.neg, hp⟩) hΓ
  have heq : internalSetSyntacticFree (internalSetOr (internalSetNeg G) p) =
      internalSetOr (internalSetSyntacticFree (internalSetNeg G)) (internalSetSyntacticFree p) :=
    internalSetSubstAt_or zero_mem_ω
  rw [heq, internalSetSyntacticFree_neg hG', internalSetSyntacticFree_eq_subst_of_closed hG]
  exact h.or_pack_context

/-- Introduce a relativized existential when the witness belongs to the
relativizing predicate under the current side assumptions. -/
theorem InternalSetTaitProvable.guarded_exs_intro_context {T Γ G p t : V}
    (hG : IsInternalSetFormula (ω : V) (1 : V) G)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hΓ : IsInternalSetSequent Γ)
    (hg : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t G) Γ))
    (h : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ)) :
    InternalSetTaitProvable T (insert (internalSetExs (internalSetAnd G p)) Γ) := by
  apply InternalSetTaitProvable.exs_intro_context (isInternalSetFormula_and_iff.mpr ⟨hG,hp⟩) ht hΓ
  have heq : internalSetSyntacticSubst t (internalSetAnd G p) =
      internalSetAnd (internalSetSyntacticSubst t G) (internalSetSyntacticSubst t p) :=
    internalSetSubstAt_and zero_mem_ω
  rw [heq]
  exact hg.and_intro_context h

/-- In particular, a negative side guard for the witness term supplies
the extra premise by the identity rule, not by assuming the guard is a theorem. -/
theorem InternalSetTaitProvable.guarded_exs_intro_of_guard_mem {T Γ G p t : V}
    (hG : IsInternalSetFormula (ω : V) (1 : V) G)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hΓ : IsInternalSetSequent Γ)
    (hg : internalSetNeg (internalSetSyntacticSubst t G) ∈ Γ)
    (h : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ)) :
    InternalSetTaitProvable T (insert (internalSetExs (internalSetAnd G p)) Γ) := by
  apply guarded_exs_intro_context hG hp ht hΓ ?_ h
  exact internalSetTaitProvable_closed (p := internalSetSyntacticSubst t G)
    (hΓ.insert (hG.syntacticSubst ht)) (by simp) (mem_insert.mpr (Or.inr hg))

/-- Discharge an unused fresh variable's domain assumption as soon as the
interpreted domain is provably nonempty. Iteration can clear a finite
initial segment of auxiliary guards from a translated refutation. -/
theorem InternalSetTaitProvable.discharge_fresh_guard {T Γ G : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hΓ : IsInternalSetSequent Γ) (hne : InternalSetTaitProvable T ({internalSetExs G} : V))
    (h : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) G))
        (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T Γ := by
  have hG' := hG.mono_free (empty_subset (ω : V))
  have hNeg : InternalSetTaitProvable T (insert (internalSetNeg (internalSetExs G)) Γ) := by
    rw [internalSetNeg_exs]
    apply InternalSetTaitProvable.all_intro_context hG'.neg hΓ
    rw [internalSetSyntacticFree_neg hG', internalSetSyntacticFree_eq_subst_of_closed hG]
    exact h
  have hExs := isInternalSetSequent_singleton_iff.mp hne.sequent
  exact (hne.weaken (hΓ.insert hExs) (by simp)).cut hNeg hΓ hExs

/-- A fresh domain assumption at zero, with all previous free names shifted. -/
noncomputable def internalSetFreshGuard (G Γ : V) : V :=
  insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) G))
    (internalSetShiftSequent Γ)

instance internalSetFreshGuard.definable : ℒₛₑₜ-function₂[V] internalSetFreshGuard := by
  unfold internalSetFreshGuard
  definability

/-- The graph of contexts with successively more domain assumptions. Its
domain is the native ω, not the metatheory's natural numbers. -/
noncomputable def internalSetGuardContexts (G Γ : V) : V :=
  omegaClassIteration (internalSetFreshGuard G) (by definability) Γ

theorem internalSetGuardContexts_spec (G Γ : V) :
    IsOmegaClassIteration (internalSetFreshGuard G) Γ (internalSetGuardContexts G Γ) :=
  omegaClassIteration_spec _ _ _

/-- Discharge every auxiliary guard in a native finite context, even if
its length is nonstandard. In particular this works with Γ the empty sequent. -/
theorem InternalSetTaitProvable.discharge_guard_contexts {T Γ G n : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hΓ : IsInternalSetSequent Γ) (hne : InternalSetTaitProvable T ({internalSetExs G} : V))
    (hn : n ∈ (ω : V)) (h : InternalSetTaitProvable T ((internalSetGuardContexts G Γ) ‘ n)) :
    InternalSetTaitProvable T Γ := by
  let D := internalSetGuardContexts G Γ
  have hD := internalSetGuardContexts_spec G Γ
  have h0 : D ‘ (0 : V) = Γ := hD.2.2.1
  have hs (k : V) (hk : k ∈ (ω : V)) : D ‘ (succ k) = internalSetFreshGuard G (D ‘ k) :=
    hD.2.2.2 k hk
  have ht : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  have hall : ∀ k ∈ (ω : V), IsInternalSetSequent (D ‘ k) ∧
      (InternalSetTaitProvable T (D ‘ k) → InternalSetTaitProvable T Γ) := by
    apply naturalNumber_induction (P := fun k ↦ IsInternalSetSequent (D ‘ k) ∧
      (InternalSetTaitProvable T (D ‘ k) → InternalSetTaitProvable T Γ)) (by definability)
    · rw [h0]
      exact ⟨hΓ, id⟩
    · intro k hk ih
      rw [hs k hk]
      refine ⟨ih.1.shift.insert ((hG.mono_free (empty_subset _)).syntacticSubst ht).neg, ?_⟩
      exact fun h' ↦ ih.2 (discharge_fresh_guard hG ih.1 hne h')
  exact (hall n hn).2 h

end LO.FirstOrder.SetTheory
