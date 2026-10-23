module

public import Foundation.FirstOrder.SetTheory.InternalSetSyntacticDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetNegationDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetProofDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetTaitProofs

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! Fixed formulas for the actual ten-rule native Tait calculus. The
native axiom set T remains an explicit argument throughout. Neither a
native ZF schema recognizer nor a particular Con(ZF) is implicit here. -/

def IsInternalSetTaitRule.dfn : Semisentence ℒₛₑₜ 3 := f“T H Γ.
  !IsInternalSetSequent.dfn Γ ∧ (
    (∃ p ∈ Γ, !internalSetNeg.dfn p ∈ Γ) ∨
    (∃ p ∈ Γ, p ∈ T) ∨
    (!internalSetVerum.dfn) ∈ Γ ∨
    (∃ p q, !internalSetAnd.dfn p q ∈ Γ ∧ !insert.dfn p Γ ∈ H ∧ !insert.dfn q Γ ∈ H) ∨
    (∃ p q, !internalSetOr.dfn p q ∈ Γ ∧ !insert.dfn p (!insert.dfn q Γ) ∈ H) ∨
    (∃ p, !internalSetAll.dfn p ∈ Γ ∧
      !insert.dfn (!internalSetSyntacticFree.dfn p) (!internalSetShiftSequent.dfn Γ) ∈ H) ∨
    (∃ p t, !internalSetExs.dfn p ∈ Γ ∧
      !IsInternalSetTerm.dfn (!isω) (!((SetCodeExpr.nat 0).name)) t ∧
      !insert.dfn (!internalSetSyntacticSubst.dfn t p) Γ ∈ H) ∨
    (∃ Δ ∈ H, Δ ⊆ Γ) ∨
    (∃ Δ ∈ H, !IsInternalSetSequent.dfn Δ ∧ Γ = !internalSetShiftSequent.dfn Δ) ∨
    (∃ p, !IsInternalSetOpenFormula.dfn p ∧ !insert.dfn p Γ ∈ H ∧
      !insert.dfn (!internalSetNeg.dfn p) Γ ∈ H))”

def IsInternalSetTaitDerivation.dfn : Semisentence ℒₛₑₜ 2 := f“T d.
  !IsFunction.dfn d ∧ (!domain.dfn d) ∈ !isω ∧
    ∀ i ∈ !domain.dfn d,
      !IsInternalSetTaitRule.dfn T (!internalSetProofPrefix.dfn d i) (!value.dfn d i)”

def InternalSetTaitProvable.dfn : Semisentence ℒₛₑₜ 2 := f“T Γ.
  ∃ d, !IsInternalSetTaitDerivation.dfn T d ∧ Γ ∈ !range.dfn d”

/-- Consistency excludes a native proof of the empty sequent, not a
single sentence called falsum, matching the concrete native definition. -/
def InternalSetTaitConsistent.dfn : Semisentence ℒₛₑₜ 1 := f“T.
  ¬ !InternalSetTaitProvable.dfn T (!(SetCodeExpr.empty.name))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

instance IsInternalSetTaitRule.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetTaitRule via IsInternalSetTaitRule.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetTaitRule.dfn, IsInternalSetTaitRule]⟩

instance IsInternalSetTaitDerivation.defined :
    ℒₛₑₜ-relation[V] IsInternalSetTaitDerivation via IsInternalSetTaitDerivation.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetTaitDerivation.dfn, IsInternalSetTaitDerivation]⟩

instance InternalSetTaitProvable.defined :
    ℒₛₑₜ-relation[V] InternalSetTaitProvable via InternalSetTaitProvable.dfn :=
  ⟨fun v ↦ by simp [InternalSetTaitProvable.dfn, InternalSetTaitProvable]⟩

instance InternalSetTaitConsistent.defined :
    ℒₛₑₜ-predicate[V] InternalSetTaitConsistent via InternalSetTaitConsistent.dfn :=
  ⟨fun v ↦ by simp [InternalSetTaitConsistent.dfn, InternalSetTaitConsistent, SetCodeExpr.value]⟩

end LO.FirstOrder.SetTheory
