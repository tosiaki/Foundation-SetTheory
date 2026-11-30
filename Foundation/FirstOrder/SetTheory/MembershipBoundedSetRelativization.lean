module

public import Foundation.FirstOrder.SetTheory.MembershipBounded
public import Foundation.FirstOrder.SetTheory.SetModelSemantics

@[expose] public section
namespace LO.FirstOrder.Semiformula

/-- Relativizing every quantifier to the distinguished carrier parameter
produces literal membership-bounded syntax. The original formula need
not be bounded, and no set-theoretic axioms are required. -/
theorem relativizeToSet_membershipBounded {ξ : Type*} {n : ℕ}
    (φ : Semiformula ℒₛₑₜ ξ n) :
    SetTheory.IsMembershipBounded φ.relativizeToSet := by
  induction φ with
  | verum => exact .verum
  | falsum => exact .falsum
  | rel r v => exact .rel r _
  | nrel r v => exact .nrel r _
  | and φ ψ ihφ ihψ => exact .and ihφ ihψ
  | or φ ψ ihφ ihψ => exact .or ihφ ihψ
  | all φ ih =>
    change SetTheory.IsMembershipBounded (SetTheory.membershipBall (&none) φ.relativizeToSet)
    exact .ball (&none) ih
  | exs φ ih =>
    change SetTheory.IsMembershipBounded (SetTheory.membershipBex (&none) φ.relativizeToSet)
    exact .bex (&none) ih

end LO.FirstOrder.Semiformula
