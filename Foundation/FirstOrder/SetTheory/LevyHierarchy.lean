module

public import Foundation.FirstOrder.SetTheory.MembershipBoundedRewriting
public import Foundation.Syntax.Predicate.Quantifier

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Strict alternating normal forms for the Levy hierarchy. Each positive
stage has exactly one unrestricted quantifier over the opposite preceding
stage. Finite blocks and closure properties are not constructors of this
predicate: they require normalization in the underlying set theory. -/
inductive IsLevyNormal : Polarity → ℕ → {n : ℕ} → Semiformula ℒₛₑₜ ξ n → Prop
  | bounded (Γ : Polarity) {φ : Semiformula ℒₛₑₜ ξ n} :
      IsMembershipBounded φ → IsLevyNormal Γ 0 φ
  | sigma {s n} {φ : Semiformula ℒₛₑₜ ξ (n + 1)} :
      IsLevyNormal 𝚷 s φ → IsLevyNormal 𝚺 (s + 1) (∃⁰ φ)
  | pi {s n} {φ : Semiformula ℒₛₑₜ ξ (n + 1)} :
      IsLevyNormal 𝚺 s φ → IsLevyNormal 𝚷 (s + 1) (∀⁰ φ)

namespace IsLevyNormal

theorem zero_iff {Γ : Polarity} {φ : Semiformula ℒₛₑₜ ξ n} :
    IsLevyNormal Γ 0 φ ↔ IsMembershipBounded φ := by
  constructor
  · intro h
    cases h with
    | bounded _ h => exact h
  · exact .bounded Γ

theorem neg {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsLevyNormal Γ s φ) : IsLevyNormal Γ.alt s (∼ φ) := by
  induction hφ with
  | bounded Γ hφ => exact .bounded Γ.alt hφ.neg
  | sigma _ ih => exact .pi ih
  | pi _ ih => exact .sigma ih

theorem neg_iff {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ n} :
    IsLevyNormal Γ s (∼ φ) ↔ IsLevyNormal Γ.alt s φ := by
  constructor
  · intro h
    simpa using h.neg
  · intro h
    simpa using h.neg

/-- Every term rewriting preserves the strict normal form and its level. -/
theorem rew {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsLevyNormal Γ s φ) (σ : Rew ℒₛₑₜ ξ n ζ m) :
    IsLevyNormal Γ s (σ ▹ φ) := by
  induction hφ generalizing m with
  | bounded Γ hφ => exact .bounded Γ (hφ.rew σ)
  | sigma _ ih => simpa using (ih σ.q).sigma
  | pi _ ih => simpa using (ih σ.q).pi

theorem subst {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsLevyNormal Γ s φ) (v : Fin n → Semiterm ℒₛₑₜ ξ m) :
    IsLevyNormal Γ s (φ.subst v) := hφ.rew (Rew.subst v)

theorem bShift {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsLevyNormal Γ s φ) : IsLevyNormal Γ s (Rew.bShift ▹ φ) :=
  hφ.rew Rew.bShift

end IsLevyNormal

end LO.FirstOrder.SetTheory
