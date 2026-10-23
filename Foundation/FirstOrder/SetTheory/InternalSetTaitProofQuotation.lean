module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitDerivationTraces
public import Foundation.FirstOrder.SetTheory.InternalSetTaitTraceQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every external finite sequent derivation yields an actual native
finite proof graph. Axiom-code membership is explicit: no particular
native theory is silently identified with an external one.

The constructed witness has a standard finite length. This does not
decode arbitrary native proofs or assume that all internal naturals are
externally standard. -/
theorem exists_internalSetTaitDerivation_of_derivation2
    {S : Schema ℒₛₑₜ} {T : V} {Γ : Finset (SyntacticFormula ℒₛₑₜ)}
    (hCodes : ∀ φ ∈ S,
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (SetSyntaxQuotation.natCode (V := V)) φ ∈ T)
    (d : Derivation2 S Γ) :
    ∃ e : V, IsInternalSetTaitDerivation T e ∧
      quoteInternalSetSequent Γ ∈ range e ∧ ∃ n : ℕ, domain e = (n : V) := by
  obtain ⟨l, hl, hΓ⟩ := d.exists_internalSetTaitTrace hCodes
  refine ⟨quoteInternalSetTaitTrace l, hl.derivation, ?_, ?_⟩
  · rw [quoteInternalSetTaitTrace_range]
    exact mem_internalSetTaitTraceLabels.mpr hΓ
  · exact ⟨l.length, quoteInternalSetTaitTrace_domain l⟩

/-- Whole-proof quotation, rather than merely quotation of individual
rule instances. This is a semantic coding bridge under hCodes, not the
formalized derivability condition D1 for a completed provability formula. -/
theorem internalSetTaitProvable_of_derivation2
    {S : Schema ℒₛₑₜ} {T : V} {Γ : Finset (SyntacticFormula ℒₛₑₜ)}
    (hCodes : ∀ φ ∈ S,
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (SetSyntaxQuotation.natCode (V := V)) φ ∈ T)
    (d : Derivation2 S Γ) :
    InternalSetTaitProvable T (quoteInternalSetSequent Γ) := by
  obtain ⟨e, he, hΓ, _⟩ := exists_internalSetTaitDerivation_of_derivation2 hCodes d
  exact ⟨e, he, hΓ⟩

end LO.FirstOrder.SetTheory

