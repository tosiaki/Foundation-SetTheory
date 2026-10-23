module

public import Foundation.FirstOrder.SetTheory.InternalSetTermShift
public import Foundation.Syntax.Predicate.Rew

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Native simultaneous term substitution agrees with any external
rewriting whose bound and free actions are realized by the supplied
native map values. No injectivity, map typing, or choice of encodings
is needed for this pointwise compatibility statement. -/
theorem internalSetTermSubst_quoteTerm {ξ ζ : Type*}
    (sourceCode : ξ → V) (targetCode : ζ → V) {n m : ℕ}
    (R : Rew ℒₛₑₜ ξ n ζ m) {b f : V}
    (hB : ∀ i : Fin n, b ‘ ((i : ℕ) : V) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (R (.bvar i)))
    (hF : ∀ x : ξ, f ‘ (sourceCode x) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (R (.fvar x)))
    (t : Semiterm ℒₛₑₜ ξ n) :
    internalSetTermSubst b f
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode sourceCode t) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (R t) := by
  cases t with
  | bvar i =>
    simpa only [quoteSetTerm_bvar, internalSetTermSubst_bvar] using hB i
  | fvar x =>
    simpa only [quoteSetTerm_fvar, internalSetTermSubst_fvar] using hF x
  | func g _ => exact Empty.elim g

/-- Quotation commutes with the bound-variable shift used beneath a
binder. This is independent of membership assumptions on free-name codes. -/
theorem internalSetTermShift_quoteTerm {ξ : Type*} (freeCode : ξ → V)
    {n : ℕ} (t : Semiterm ℒₛₑₜ ξ n) :
    internalSetTermShift
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode t) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode (Rew.bShift t) := by
  cases t with
  | bvar i =>
    simp only [quoteSetTerm_bvar, internalSetTermShift_bvar, Rew.bShift_bvar]
    rfl
  | fvar x =>
    simp only [quoteSetTerm_fvar, internalSetTermShift_fvar, Rew.bShift_fvar]
  | func g _ => exact Empty.elim g

/-- The explicit bound/free-map specialization of rewriting compatibility.
In the pure membership language these maps return variables, not closed
terms naming arbitrary native sets. -/
theorem internalSetTermSubst_quoteTerm_bind {ξ ζ : Type*}
    (sourceCode : ξ → V) (targetCode : ζ → V) {n m : ℕ}
    (B : Fin n → Semiterm ℒₛₑₜ ζ m) (F : ξ → Semiterm ℒₛₑₜ ζ m) {b f : V}
    (hB : ∀ i : Fin n, b ‘ ((i : ℕ) : V) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (B i))
    (hF : ∀ x : ξ, f ‘ (sourceCode x) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (F x))
    (t : Semiterm ℒₛₑₜ ξ n) :
    internalSetTermSubst b f
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode sourceCode t) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode
        (Rew.bind B F t) :=
  internalSetTermSubst_quoteTerm sourceCode targetCode (Rew.bind B F) hB hF t

end LO.FirstOrder.SetTheory

