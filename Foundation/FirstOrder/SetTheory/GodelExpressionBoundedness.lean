module

public import Foundation.FirstOrder.SetTheory.GodelExpression
public import Foundation.FirstOrder.SetTheory.GodelProductOperationPresentations
public import Foundation.FirstOrder.SetTheory.GodelPermutationOperationPresentations

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V]

/-- Unary application is a finite-family composition, not an existential
graph call. The input arity and free parameter type are arbitrary. -/
noncomputable def MembershipBoundedFunctionCertificate.compUnary {ξ : Type*} {k : ℕ}
    {F : V → V} {G : (Fin k → V) → V}
    (C : MembershipBoundedFunctionCertificate ξ (fun v : Fin 1 → V ↦ F (v 0)))
    (D : MembershipBoundedFunctionCertificate ξ G) :
    MembershipBoundedFunctionCertificate ξ (fun v ↦ F (G v)) :=
  (C.comp (G := fun _ : Fin 1 ↦ G) (fun _ ↦ D)).congr (fun _ ↦ rfl)

noncomputable def MembershipBoundedFunctionCertificate.compBinary {ξ : Type*} {k : ℕ}
    {F : V → V → V} {G H : (Fin k → V) → V}
    (C : MembershipBoundedFunctionCertificate ξ (fun v : Fin 2 → V ↦ F (v 0) (v 1)))
    (D : MembershipBoundedFunctionCertificate ξ G)
    (E : MembershipBoundedFunctionCertificate ξ H) :
    MembershipBoundedFunctionCertificate ξ (fun v ↦ F (G v) (H v)) :=
  (C.comp (G := Fin.cases G (fun _ : Fin 1 ↦ H))
    (Fin.cases D (fun _ ↦ E))).congr (fun _ ↦ rfl)

variable [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Every genuine finite composition of the ten operations can be
substituted into arbitrary membership-bounded formulas without leaving
the fragment. All primitive certificates are supplied by their actual
bounded membership and element-enumeration formulas. No intermediate
set value is quantified unboundedly. -/
noncomputable def GodelExpr.certificate {k : ℕ} (ξ : Type*)
    (E : GodelExpr (Fin k)) :
    MembershipBoundedFunctionCertificate (V := V) ξ (fun v ↦ E.eval v) := by
  induction E with
  | var i => exact MembershipBoundedFunctionCertificate.projection ξ i
  | doubleton E F hE hF =>
    exact (godelDoubletonPresentation (V := V) ξ).certificate.compBinary hE hF
  | prod E F hE hF =>
    exact (godelProdPresentation (V := V) ξ).certificate.compBinary hE hF
  | membershipRestriction E F hE hF =>
    exact (godelMembershipRestrictionPresentation (V := V) ξ).certificate.compBinary hE hF
  | diff E F hE hF =>
    exact (godelDiffPresentation (V := V) ξ).certificate.compBinary hE hF
  | inter E F hE hF =>
    exact (godelInterPresentation (V := V) ξ).certificate.compBinary hE hF
  | sUnion E hE =>
    exact (godelSUnionPresentation (V := V) ξ).certificate.compUnary hE
  | domain E hE =>
    exact (godelDomainPresentation (V := V) ξ).certificate.compUnary hE
  | inverse E hE =>
    exact (godelInversePresentation (V := V) ξ).certificate.compUnary hE
  | tripleCycle E hE =>
    exact (godelTripleCyclePresentation (V := V) ξ).certificate.compUnary hE
  | tripleSwap E hE =>
    exact (godelTripleSwapPresentation (V := V) ξ).certificate.compUnary hE

theorem GodelExpr.exists_membershipBounded_substitution {ξ : Type*} {k n : ℕ}
    (E : GodelExpr (Fin k)) (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) (hφ : IsMembershipBounded φ) :
    ∃ ψ : Semiformula ℒₛₑₜ ξ n, IsMembershipBounded ψ ∧
      ∀ (e : Fin n → V) (ε : ξ → V), Semiformula.Evalm V e ε ψ ↔
        Semiformula.Evalm V (E.eval (fun i ↦ (t i).valm V e ε) :> e) ε φ :=
  ⟨(E.certificate ξ).transform t φ,(E.certificate ξ).bounded t φ hφ,
    (E.certificate ξ).eval t φ hφ⟩

theorem GodelExpr.exists_membershipBounded_graph {ξ : Type*} {k n : ℕ}
    (E : GodelExpr (Fin k)) (z : Semiterm ℒₛₑₜ ξ n)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    ∃ ψ : Semiformula ℒₛₑₜ ξ n, IsMembershipBounded ψ ∧
      ∀ (e : Fin n → V) (ε : ξ → V), Semiformula.Evalm V e ε ψ ↔
        z.valm V e ε = E.eval (fun i ↦ (t i).valm V e ε) :=
  ⟨(E.certificate ξ).graph z t,(E.certificate ξ).graph_membershipBounded z t,
    (E.certificate ξ).eval_graph z t⟩

end LO.FirstOrder.SetTheory
