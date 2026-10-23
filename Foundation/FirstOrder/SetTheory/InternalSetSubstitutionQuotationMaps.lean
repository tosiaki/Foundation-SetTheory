module

public import Foundation.FirstOrder.SetTheory.InternalAssignmentQuotation
public import Foundation.FirstOrder.SetTheory.InternalSetTermSubstitutionQuotation
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionIteration

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- External quotation compatibility for a pair of native term-valued
substitution maps. The native target context `M` need not be the quotation
of the external target length: only the actual native map typing matters.
This is an external compatibility certificate, not a native coding of all
external rewritings or free-name functions. -/
structure IsInternalSetRewQuotation {ξ ζ : Type*} (X Y M : V)
    (sourceCode : ξ → V) (targetCode : ζ → V) {n l : ℕ}
    (R : Rew ℒₛₑₜ ξ n ζ l) (b f : V) : Prop where
  sourceNames : ∀ x, sourceCode x ∈ X
  bound : b ∈ internalSetTerms Y M ^ (n : V)
  free : f ∈ internalSetTerms Y M ^ X
  bound_value : ∀ i : Fin n, b ‘ ((i : ℕ) : V) =
    SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (R (.bvar i))
  free_value : ∀ x : ξ, f ‘ (sourceCode x) =
    SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (R (.fvar x))

namespace IsInternalSetRewQuotation
variable {ξ ζ : Type*} {X Y M b f : V}
    {sourceCode : ξ → V} {targetCode : ζ → V} {n l : ℕ}
    {R : Rew ℒₛₑₜ ξ n ζ l}

theorem term (hR : IsInternalSetRewQuotation X Y M sourceCode targetCode R b f)
    (t : Semiterm ℒₛₑₜ ξ n) :
    internalSetTermSubst b f
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode sourceCode t) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (R t) :=
  internalSetTermSubst_quoteTerm sourceCode targetCode R hR.bound_value hR.free_value t

/-- The two native binder-lift operations realize the existing external
quantifier lift. No representative choice or free-code injectivity is used. -/
theorem q (hR : IsInternalSetRewQuotation X Y M sourceCode targetCode R b f)
    (hM : M ∈ (ω : V)) :
    IsInternalSetRewQuotation X Y (succ M) sourceCode targetCode R.q
      (internalSetBoundLift Y M b) (internalSetShiftMap Y M f) := by
  refine ⟨hR.sourceNames,
    internalSetBoundLift_mem_function (ofNat_mem_ω n) hM hR.bound,
    internalSetShiftMap_mem_function hR.free, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.val_zero, cast_zero_def]
      rw [internalSetBoundLift_zero (ofNat_mem_ω n) hM hR.bound]
      simp only [Rew.q_bvar_zero, quoteSetTerm_bvar, Fin.val_zero, cast_zero_def]
    · change (internalSetBoundLift Y M b) ‘ (succ ((j : ℕ) : V)) = _
      rw [internalSetBoundLift_succ (i := ((j : ℕ) : V)) (ofNat_mem_ω n) hM hR.bound
        (by simpa only [SetSyntaxQuotation.natCode] using
          ((SetSyntaxQuotation.natCode_mem_iff (j : ℕ) n).mpr j.isLt)),
        hR.bound_value, internalSetTermShift_quoteTerm]
      simp only [Rew.q_bvar_succ]
  · intro x
    rw [internalSetShiftMap_value hR.free (hR.sourceNames x), hR.free_value,
      internalSetTermShift_quoteTerm]
    simp only [Rew.q_fvar]

variable [V ⊧ₘ* 𝗭𝗙]

/-- An initial compatibility certificate is exactly the zero-depth
certificate of native substitution iteration. In particular this applies
to the usual native context `M = (l : V)`. -/
theorem at_zero (hR : IsInternalSetRewQuotation X Y M sourceCode targetCode R b f) :
    IsInternalSetRewQuotation X Y (internalSetSubstContextAt Y M b f 0)
      sourceCode targetCode R (internalSetSubstBoundAt Y M b f 0)
      (internalSetSubstFreeAt Y M b f 0) := by
  simpa only [internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero] using hR

/-- One native iteration step preserves quotation compatibility beneath a
quantifier. The external target length is deliberately not identified with
the native target context. -/
theorem at_succ {m b₀ f₀ k : V}
    (hR : IsInternalSetRewQuotation X Y (internalSetSubstContextAt Y m b₀ f₀ k)
      sourceCode targetCode R (internalSetSubstBoundAt Y m b₀ f₀ k)
      (internalSetSubstFreeAt Y m b₀ f₀ k))
    (hk : k ∈ (ω : V)) (hM : internalSetSubstContextAt Y m b₀ f₀ k ∈ (ω : V)) :
    IsInternalSetRewQuotation X Y (internalSetSubstContextAt Y m b₀ f₀ (succ k))
      sourceCode targetCode R.q (internalSetSubstBoundAt Y m b₀ f₀ (succ k))
      (internalSetSubstFreeAt Y m b₀ f₀ (succ k)) := by
  rw [internalSetSubstContextAt_succ Y m b₀ f₀ hk,
    internalSetSubstBoundAt_succ Y m b₀ f₀ hk, internalSetSubstFreeAt_succ Y m b₀ f₀ hk]
  exact hR.q hM

end IsInternalSetRewQuotation
end LO.FirstOrder.SetTheory
