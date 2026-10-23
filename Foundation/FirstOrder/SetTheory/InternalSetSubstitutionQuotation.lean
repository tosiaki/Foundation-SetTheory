module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionSupportQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- On quotations of external formulas, native substitution agrees
literally with external rewriting. The induction here concerns external
syntax only: the native operation and its semantic law already cover
all native codes by internal recursion and induction.

The native target context need not equal the external target arity:
only the supplied maps' typing and pointwise quotation compatibility
are used. The binder depth is any internal natural number. -/
theorem internalSetSubstAt_quoteFormula {ξ ζ : Type*}
    (sourceCode : ξ → V) (targetCode : ζ → V) {X Y m b f k : V} {n l : ℕ}
    (R : Rew ℒₛₑₜ ξ n ζ l) (hk : k ∈ (ω : V))
    (hm : internalSetSubstContextAt Y m b f k ∈ (ω : V))
    (hR : IsInternalSetRewQuotation X Y (internalSetSubstContextAt Y m b f k)
      sourceCode targetCode R (internalSetSubstBoundAt Y m b f k)
        (internalSetSubstFreeAt Y m b f k))
    (φ : Semiformula ℒₛₑₜ ξ n) :
    internalSetSubstAt Y m b f k
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode sourceCode φ) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode targetCode (R ▹ φ) := by
  classical
  exact internalSetSubstAt_quoteFormula_on sourceCode targetCode R hk hm
    (hR.toOn φ.freeVariables) φ (fun _ hx ↦ hx)

/-- The usual depth-zero quotation bridge, with explicit native maps
rather than an implicit graph for an arbitrary external free-variable map. -/
theorem internalSetSubst_quoteFormula {ξ ζ : Type*}
    (sourceCode : ξ → V) (targetCode : ζ → V) {X Y m b f : V} {n l : ℕ}
    (R : Rew ℒₛₑₜ ξ n ζ l) (hm : m ∈ (ω : V))
    (hR : IsInternalSetRewQuotation X Y m sourceCode targetCode R b f)
    (φ : Semiformula ℒₛₑₜ ξ n) :
    internalSetSubst Y m b f
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode sourceCode φ) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode targetCode (R ▹ φ) := by
  classical
  exact internalSetSubst_quoteFormula_on sourceCode targetCode R hm
    (hR.toOn φ.freeVariables) φ (fun _ hx ↦ hx)

end LO.FirstOrder.SetTheory

