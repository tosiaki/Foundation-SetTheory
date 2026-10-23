module

public import Foundation.FirstOrder.SetTheory.InternalSetFormulaDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetProofSequences

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! Fixed parameter-free formulas for the existing generic native proof
format. The axiom set T and rule set R are explicit formula arguments.
These formulas do not identify either set with ZF axioms or a complete
logical calculus, and are not presented as an arithmetized Con(ZF). -/

/-- Output-first graph of the set of labels strictly before index i. -/
def internalSetProofPrefix.dfn : Semisentence ℒₛₑₜ 3 := f“p d i.
  p = !range.dfn (!restrict.dfn d i)”

def IsInternalSetRuleStep.dfn : Semisentence ℒₛₑₜ 4 := f“T R d i.
  !IsInternalSetSentence.dfn (!value.dfn d i) ∧
    ((!value.dfn d i) ∈ T ∨
      !kpair.dfn (!internalSetProofPrefix.dfn d i) (!value.dfn d i) ∈ R)”

def IsInternalSetRuleDerivation.dfn : Semisentence ℒₛₑₜ 3 := f“T R d.
  !IsFunction.dfn d ∧ (!domain.dfn d) ∈ !isω ∧
    ∀ i ∈ !domain.dfn d, !IsInternalSetRuleStep.dfn T R d i”

def InternalSetRuleProvable.dfn : Semisentence ℒₛₑₜ 3 := f“T R p.
  ∃ d, !IsInternalSetRuleDerivation.dfn T R d ∧ p ∈ !range.dfn d”

/-- Consistency for precisely the supplied axiom and rule sets. -/
def InternalSetRuleConsistent.dfn : Semisentence ℒₛₑₜ 2 := f“T R.
  ¬ !InternalSetRuleProvable.dfn T R (!internalSetFalsum.dfn)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

instance internalSetProofPrefix.defined :
    ℒₛₑₜ-function₂[V] internalSetProofPrefix via internalSetProofPrefix.dfn :=
  ⟨fun v ↦ by simp [internalSetProofPrefix.dfn, internalSetProofPrefix]⟩

variable [V ⊧ₘ* 𝗭𝗙]

instance IsInternalSetRuleStep.defined :
    ℒₛₑₜ-relation₄[V] IsInternalSetRuleStep via IsInternalSetRuleStep.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetRuleStep.dfn, IsInternalSetRuleStep]⟩

instance IsInternalSetRuleDerivation.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetRuleDerivation via IsInternalSetRuleDerivation.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetRuleDerivation.dfn, IsInternalSetRuleDerivation]⟩

instance InternalSetRuleProvable.defined :
    ℒₛₑₜ-relation₃[V] InternalSetRuleProvable via InternalSetRuleProvable.dfn :=
  ⟨fun v ↦ by simp [InternalSetRuleProvable.dfn, InternalSetRuleProvable]⟩

instance InternalSetRuleConsistent.defined :
    ℒₛₑₜ-relation[V] InternalSetRuleConsistent via InternalSetRuleConsistent.dfn :=
  ⟨fun v ↦ by simp [InternalSetRuleConsistent.dfn, InternalSetRuleConsistent]⟩

end LO.FirstOrder.SetTheory
