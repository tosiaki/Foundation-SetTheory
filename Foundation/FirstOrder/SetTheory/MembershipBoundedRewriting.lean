module

public import Foundation.FirstOrder.SetTheory.MembershipBounded

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Substituting terms preserves the literal membership bounds. In
particular, this does not unfold or certify arbitrary definable graphs. -/
@[simp] theorem rew_membershipBall
    (σ : Rew ℒₛₑₜ ξ n ζ m) (t : Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    σ ▹ membershipBall t φ = membershipBall (σ t) (σ.q ▹ φ) := by
  simp [membershipBall]

@[simp] theorem rew_membershipBex
    (σ : Rew ℒₛₑₜ ξ n ζ m) (t : Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    σ ▹ membershipBex t φ = membershipBex (σ t) (σ.q ▹ φ) := by
  simp [membershipBex]

/-- The membership-bounded fragment is closed under every ordinary
term rewriting, including changes of free-variable type and binder
depth. The proof follows syntax, not semantic absoluteness. -/
theorem IsMembershipBounded.rew {φ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsMembershipBounded φ) (σ : Rew ℒₛₑₜ ξ n ζ m) :
    IsMembershipBounded (σ ▹ φ) := by
  induction hφ generalizing m with
  | verum => exact .verum
  | falsum => exact .falsum
  | rel r v => exact .rel r (σ ∘ v)
  | nrel r v => exact .nrel r (σ ∘ v)
  | and _ _ ihφ ihψ => exact .and (ihφ σ) (ihψ σ)
  | or _ _ ihφ ihψ => exact .or (ihφ σ) (ihψ σ)
  | ball t _ ih =>
    rw [rew_membershipBall]
    exact .ball (σ t) (ih σ.q)
  | bex t _ ih =>
    rw [rew_membershipBex]
    exact .bex (σ t) (ih σ.q)

theorem IsMembershipBounded.subst {φ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsMembershipBounded φ) (v : Fin n → Semiterm ℒₛₑₜ ξ m) :
    IsMembershipBounded (φ.subst v) :=
  hφ.rew (Rew.subst v)

theorem IsMembershipBounded.bShift {φ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (Rew.bShift ▹ φ) :=
  hφ.rew Rew.bShift

/-- Closed bounded templates can be applied to arbitrary set-language
terms without inserting unbounded graph-call quantifiers. -/
theorem IsMembershipBounded.apply {φ : Semisentence ℒₛₑₜ k}
    (hφ : IsMembershipBounded φ) (v : Fin k → Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded ((Rew.bind v Empty.elim) ▹ φ) :=
  hφ.rew (Rew.bind v Empty.elim)

end LO.FirstOrder.SetTheory
