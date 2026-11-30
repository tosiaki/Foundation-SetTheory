module

public import Foundation.FirstOrder.SetTheory.InternalSetAxiomSchemaQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

open SetSyntaxQuotation
open InternalSetFormulaTemplate

/-- A fixed tuple of bound indices does not depend on the chosen coding of
free names. Neither injectivity nor external standardness of c is needed. -/
theorem internalSetBoundRename_quoteFormulaWithNames {ξ : Type*} {n m : ℕ}
    (σ : Fin n → Fin m) (c : ξ → V) (hc : ∀ i, c i ∈ (ω : V)) (φ : Semiformula ℒₛₑₜ ξ n) :
    internalSetBoundRename σ (quoteFormula setFuncCode setRelCode c φ) =
      quoteFormula setFuncCode setRelCode c
        (Rew.subst (fun i ↦ (.bvar (σ i) : Semiterm ℒₛₑₜ ξ m)) ▹ φ) := by
  let R := Rew.subst (fun i ↦ (.bvar (σ i) : Semiterm ℒₛₑₜ ξ m))
  have hR : IsInternalSetRewQuotation (ω : V) (ω : V) (m : V) c c R
      (internalSetBoundRenamingMap σ) internalSetFreeIdentityMap := by
    refine ⟨hc,internalSetBoundRenamingMap_mem_function σ,
      internalSetFreeIdentityMap_mem_function_context (ofNat_mem_ω m),?_,?_⟩
    · intro i
      simpa only [R,Rew.subst_bvar,quoteSetTerm_bvar] using internalSetBoundRenamingMap_value (V := V) σ i
    · intro i
      change (internalSetFreeIdentityMap : V) ‘ (c i) = _
      rw [internalSetFreeIdentityMap_value (hc i)]
      rfl
  exact internalSetSubst_quoteFormula c c R (ofNat_mem_ω m) hR φ

/-- Constructing the native matrix commutes with arbitrary reindexing of
the free variables in an external template operand. The resulting code can
use nonstandard native natural names or identify several distinct names. -/
theorem InternalSetFormulaTemplate.quoteFormulaWithNames {n m} (a : InternalSetFormulaTemplate n m)
    (c : ℕ → V) (hc : ∀ i, c i ∈ (ω : V)) (φ : SyntacticSemiformula ℒₛₑₜ n) :
    a.nativeValue (SetSyntaxQuotation.quoteFormula setFuncCode setRelCode c φ) =
      SetSyntaxQuotation.quoteFormula setFuncCode setRelCode c (a.instantiate φ) := by
  induction a with
  | rel r i j => simp [nativeValue,instantiate,internalSetRel,internalSetBvar]
  | hole σ => exact internalSetBoundRename_quoteFormulaWithNames σ c hc φ
  | neg a ih => simp only [nativeValue,instantiate,ih,internalSetNeg_quoteFormula]
  | and a b ih jh => simp only [nativeValue,instantiate,quoteSetFormula_and,ih,jh]
  | or a b ih jh => simp only [nativeValue,instantiate,quoteSetFormula_or,ih,jh]
  | all a ih => simp only [nativeValue,instantiate,quoteSetFormula_all,ih]
  | exs a ih => simp only [nativeValue,instantiate,quoteSetFormula_exs,ih]

theorem internalSetSeparationMatrix_quoteFormulaWithNames
    (c : ℕ → V) (hc : ∀ i, c i ∈ (ω : V)) (φ : SyntacticSemiformula ℒₛₑₜ 1) :
    internalSetSeparationMatrix (quoteFormula setFuncCode setRelCode c φ) =
      quoteFormula setFuncCode setRelCode c (separationTemplate.instantiate φ) :=
  separationTemplate.quoteFormulaWithNames c hc φ

theorem internalSetReplacementMatrix_quoteFormulaWithNames
    (c : ℕ → V) (hc : ∀ i, c i ∈ (ω : V)) (φ : SyntacticSemiformula ℒₛₑₜ 2) :
    internalSetReplacementMatrix (quoteFormula setFuncCode setRelCode c φ) =
      quoteFormula setFuncCode setRelCode c (replacementTemplate.instantiate φ) :=
  replacementTemplate.quoteFormulaWithNames c hc φ

end LO.FirstOrder.SetTheory
