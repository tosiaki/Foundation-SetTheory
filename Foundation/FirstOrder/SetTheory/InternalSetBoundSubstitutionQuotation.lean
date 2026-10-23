module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionQuotation
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionQuotationMaps
public import Foundation.FirstOrder.SetTheory.InternalAssignmentQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A finite external tuple of replacement terms has a canonical native
graph. Only this finite tuple is quoted; no native graph for an arbitrary
external infinite map is presumed. -/
noncomputable def quoteInternalBoundSubstitution {ζ : Type*}
    (targetCode : ζ → V) (Y : V) {n l : ℕ}
    (u : Fin n → Semiterm ℒₛₑₜ ζ l) : V :=
  quoteInternalAssignment (internalSetTerms Y (l : V))
    (fun i ↦ SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (u i))

/-- The canonical graph has exactly the native quoted source context as
domain, even when the source tuple is empty. -/
theorem quoteInternalBoundSubstitution_mem_function {ζ : Type*}
    (targetCode : ζ → V) {Y : V} (hNames : ∀ x, targetCode x ∈ Y)
    {n l : ℕ} (u : Fin n → Semiterm ℒₛₑₜ ζ l) :
    quoteInternalBoundSubstitution targetCode Y u ∈ internalSetTerms Y (l : V) ^ (n : V) := by
  exact (quoteInternalAssignment_valid _
    (fun i ↦ mem_internalSetTerms.mpr
      (IsInternalSetTerm.quoteTerm targetCode hNames (u i)))).2

theorem quoteInternalBoundSubstitution_value {ζ : Type*}
    (targetCode : ζ → V) {Y : V} (hNames : ∀ x, targetCode x ∈ Y)
    {n l : ℕ} (u : Fin n → Semiterm ℒₛₑₜ ζ l) (i : Fin n) :
    (quoteInternalBoundSubstitution targetCode Y u) ‘ ((i : ℕ) : V) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (u i) :=
  quoteInternalAssignment_value _
    (fun j ↦ mem_internalSetTerms.mpr
      (IsInternalSetTerm.quoteTerm targetCode hNames (u j))) i

/-- Semisentence rewriting by a finite bound tuple has an explicit native
representation. The source has no free names, so its free map is empty. -/
theorem quoteInternalBoundSubstitution_certificate_embSubsts {ζ : Type*}
    (targetCode : ζ → V) {Y : V} (hNames : ∀ x, targetCode x ∈ Y)
    {n l : ℕ} (u : Fin n → Semiterm ℒₛₑₜ ζ l) :
    IsInternalSetRewQuotation (∅ : V) Y (l : V) (Empty.elim : Empty → V) targetCode
      (Rew.embSubsts u) (quoteInternalBoundSubstitution targetCode Y u) (∅ : V) := by
  refine ⟨?_, quoteInternalBoundSubstitution_mem_function targetCode hNames u,
    (IsInternalAssignment.empty (internalSetTerms Y (l : V))).2, ?_, ?_⟩
  · intro x
    exact Empty.elim x
  · intro i
    simpa only [Rew.embSubsts_bvar] using
      quoteInternalBoundSubstitution_value targetCode hNames u i
  · intro x
    exact Empty.elim x

variable [V ⊧ₘ* 𝗭𝗙]

/-- Actual native capture-avoiding substitution commutes with rewriting
an external semisentence by any finite tuple of replacement terms. The
replacement terms may have free names in the explicitly supplied Y. -/
theorem internalSetSubst_quoteSetSemisentence_embSubsts {ζ : Type*}
    (targetCode : ζ → V) {Y : V} (hNames : ∀ x, targetCode x ∈ Y)
    {n l : ℕ} (u : Fin n → Semiterm ℒₛₑₜ ζ l) (φ : Semisentence ℒₛₑₜ n) :
    internalSetSubst Y (l : V) (quoteInternalBoundSubstitution targetCode Y u) (∅ : V)
      (SetSyntaxQuotation.quoteSetSemisentence (V := V) φ) =
        SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
          SetSyntaxQuotation.setRelCode targetCode (Rew.embSubsts u ▹ φ) := by
  simpa only [SetSyntaxQuotation.quoteSetSemisentence] using
    internalSetSubst_quoteFormula (Empty.elim : Empty → V) targetCode (Rew.embSubsts u)
      (ofNat_mem_ω l) (quoteInternalBoundSubstitution_certificate_embSubsts targetCode hNames u) φ

end LO.FirstOrder.SetTheory
