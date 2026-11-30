module

public import Foundation.FirstOrder.SetTheory.InternalSetFormulaRelativization
public import Foundation.FirstOrder.SetTheory.InternalSetNegationDefinitions

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The graph of the single relativization step. The fallback returns the
input (also on malformed codes), exactly as the total native operation does. -/
def internalSetRelativizeStep.dfn : Semisentence ℒₛₑₜ 4 := f“y G p h.
  ∃ t a z4 z5 z6 z7,
    !kpair.π₁.dfn t p ∧ !kpair.π₂.dfn a p ∧
    !((SetCodeExpr.nat 4).name) z4 ∧ !((SetCodeExpr.nat 5).name) z5 ∧
    !((SetCodeExpr.nat 6).name) z6 ∧ !((SetCodeExpr.nat 7).name) z7 ∧ (
      (t = z4 ∧ !internalSetAnd.dfn y
        (!value.dfn h (!kpair.π₁.dfn a)) (!value.dfn h (!kpair.π₂.dfn a))) ∨
      (t = z5 ∧ !internalSetOr.dfn y
        (!value.dfn h (!kpair.π₁.dfn a)) (!value.dfn h (!kpair.π₂.dfn a))) ∨
      (t = z6 ∧ !internalSetAll.dfn y (!internalSetOr.dfn (!internalSetNeg.dfn G) (!value.dfn h a))) ∨
      (t = z7 ∧ !internalSetExs.dfn y (!internalSetAnd.dfn G (!value.dfn h a))) ∨
      (t ≠ z4 ∧ t ≠ z5 ∧ t ≠ z6 ∧ t ≠ z7 ∧ y = p))”

/-- One parameter-free set-language formula defines the translation in
every ZF model. The guard and the formula being translated are inputs. -/
def internalSetRelativize.dfn : Semisentence ℒₛₑₜ 3 :=
  rankRecursion.parameterDfn internalSetRelativizeStep.dfn

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

instance internalSetRelativizeStep.defined :
    ℒₛₑₜ-function₃[V] internalSetRelativizeStep via internalSetRelativizeStep.dfn := by
  refine ⟨fun v ↦ ?_⟩
  classical
  simp [internalSetRelativizeStep.dfn]
  unfold internalSetRelativizeStep
  split_ifs <;> simp_all

instance internalSetRelativize.defined :
    ℒₛₑₜ-function₂[V] internalSetRelativize via internalSetRelativize.dfn := by
  unfold internalSetRelativize internalSetRelativize.dfn
  infer_instance

end LO.FirstOrder.SetTheory
