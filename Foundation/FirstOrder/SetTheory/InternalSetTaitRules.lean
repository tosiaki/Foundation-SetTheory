module

public import Foundation.FirstOrder.SetTheory.InternalSetSequentQuantifiers
public import Foundation.FirstOrder.SetTheory.InternalSetProofSequences

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Native finite-set sequent rules corresponding to the ten constructors
of external Derivation2. Equality belongs to the explicit theory T.
The old sentence-only modus-ponens calculus is not used here. -/
def IsInternalSetTaitRule (T H Γ : V) : Prop :=
  IsInternalSetSequent Γ ∧ (
    (∃ p ∈ Γ, internalSetNeg p ∈ Γ) ∨
    (∃ p ∈ Γ, p ∈ T) ∨
    (internalSetVerum : V) ∈ Γ ∨
    (∃ p q, internalSetAnd p q ∈ Γ ∧ insert p Γ ∈ H ∧ insert q Γ ∈ H) ∨
    (∃ p q, internalSetOr p q ∈ Γ ∧ insert p (insert q Γ) ∈ H) ∨
    (∃ p, internalSetAll p ∈ Γ ∧
      insert (internalSetSyntacticFree p) (internalSetShiftSequent Γ) ∈ H) ∨
    (∃ p t, internalSetExs p ∈ Γ ∧ IsInternalSetTerm (ω : V) (0 : V) t ∧
      insert (internalSetSyntacticSubst t p) Γ ∈ H) ∨
    (∃ Δ ∈ H, Δ ⊆ Γ) ∨
    (∃ Δ ∈ H, IsInternalSetSequent Δ ∧ Γ = internalSetShiftSequent Δ) ∨
    (∃ p, IsInternalSetOpenFormula p ∧ insert p Γ ∈ H ∧
      insert (internalSetNeg p) Γ ∈ H))

instance IsInternalSetTaitRule.definable :
    ℒₛₑₜ-relation₃[V] IsInternalSetTaitRule := by
  unfold IsInternalSetTaitRule
  apply Language.Definable.and
  · definability
  · apply Language.Definable.or
    · definability
    · apply Language.Definable.or
      · definability
      · apply Language.Definable.or
        · definability
        · apply Language.Definable.or
          · definability
          · apply Language.Definable.or
            · definability
            · apply Language.Definable.or
              · definability
              · apply Language.Definable.or
                · definability
                · apply Language.Definable.or
                  · definability
                  · apply Language.Definable.or
                    · definability
                    · definability

theorem IsInternalSetTaitRule.sequent {T H Γ : V}
    (h : IsInternalSetTaitRule T H Γ) : IsInternalSetSequent Γ := h.1

/-- Every rule is sound for all native assignments and codes, including
internally finite nonstandard sequents. -/
theorem IsInternalSetTaitRule.sound {A T H Γ : V}
    (h : IsInternalSetTaitRule T H Γ) (hT : InternalSetOpenModelsTheory A T)
    (hH : ∀ Δ ∈ H, InternalSetSequentValid A Δ) :
    InternalSetSequentValid A Γ := by
  obtain ⟨hΓ, h⟩ := h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · obtain ⟨p, hp, hn⟩ := h
    exact InternalSetSequentValid.closed (hΓ.2 p hp) hp hn
  · obtain ⟨p, hpΓ, hpT⟩ := h
    exact InternalSetSequentValid.axiom hT hpT hpΓ
  · exact InternalSetSequentValid.verum h
  · obtain ⟨p, q, hpq, hpH, hqH⟩ := h
    have hForm := isInternalSetFormula_and_iff.mp (hΓ.2 _ hpq)
    exact InternalSetSequentValid.and_rule hForm.1 hForm.2 hpq (hH _ hpH) (hH _ hqH)
  · obtain ⟨p, q, hpq, hpqH⟩ := h
    have hForm := isInternalSetFormula_or_iff.mp (hΓ.2 _ hpq)
    exact InternalSetSequentValid.or_rule hForm.1 hForm.2 hpq (hH _ hpqH)
  · obtain ⟨p, hpΓ, hpH⟩ := h
    have hForm := (isInternalSetFormula_all_iff.mp (hΓ.2 _ hpΓ)).2
    exact InternalSetSequentValid.all_rule hΓ hForm hpΓ (hH _ hpH)
  · obtain ⟨p, t, hpΓ, ht, hpH⟩ := h
    have hForm := (isInternalSetFormula_exs_iff.mp (hΓ.2 _ hpΓ)).2
    exact InternalSetSequentValid.exs_rule hForm ht hpΓ (hH _ hpH)
  · obtain ⟨Δ, hΔ, hΔΓ⟩ := h
    exact (hH _ hΔ).mono hΔΓ
  · obtain ⟨Δ, hΔH, hΔ, rfl⟩ := h
    exact (hH _ hΔH).shift hΔ
  · obtain ⟨p, hp, hpH, hnH⟩ := h
    exact InternalSetSequentValid.cut hp (hH _ hpH) (hH _ hnH)

end LO.FirstOrder.SetTheory

