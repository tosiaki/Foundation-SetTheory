module

public import Foundation.FirstOrder.SetTheory.InternalSetNegation
public import Foundation.FirstOrder.SetTheory.InternalSetSyntaxDefinitions
public import Foundation.FirstOrder.SetTheory.RankRecursionDefinitions

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A fixed parameter-free graph for the total native negation step.
The atom branches preserve arbitrary payloads, and the final branch is
the actual empty-set default outside all eight recognized projection tags.
Thus the formula also describes malformed native inputs exactly. -/
def internalSetNegStep.dfn : Semisentence ℒₛₑₜ 3 := f“y p h.
  ∃ t a z0 z1 z2 z3 z4 z5 z6 z7,
    !kpair.π₁.dfn t p ∧ !kpair.π₂.dfn a p ∧
    !((SetCodeExpr.nat 0).name) z0 ∧ !((SetCodeExpr.nat 1).name) z1 ∧
    !((SetCodeExpr.nat 2).name) z2 ∧ !((SetCodeExpr.nat 3).name) z3 ∧
    !((SetCodeExpr.nat 4).name) z4 ∧ !((SetCodeExpr.nat 5).name) z5 ∧
    !((SetCodeExpr.nat 6).name) z6 ∧ !((SetCodeExpr.nat 7).name) z7 ∧ (
      (t = z0 ∧ !kpair.dfn y z1 a) ∨
      (t = z1 ∧ !kpair.dfn y z0 a) ∨
      (t = z2 ∧ !internalSetFalsum.dfn y) ∨
      (t = z3 ∧ !internalSetVerum.dfn y) ∨
      (t = z4 ∧ !internalSetOr.dfn y
        (!value.dfn h (!kpair.π₁.dfn a)) (!value.dfn h (!kpair.π₂.dfn a))) ∨
      (t = z5 ∧ !internalSetAnd.dfn y
        (!value.dfn h (!kpair.π₁.dfn a)) (!value.dfn h (!kpair.π₂.dfn a))) ∨
      (t = z6 ∧ !internalSetExs.dfn y (!value.dfn h a)) ∨
      (t = z7 ∧ !internalSetAll.dfn y (!value.dfn h a)) ∨
      (t ≠ z0 ∧ t ≠ z1 ∧ t ≠ z2 ∧ t ≠ z3 ∧
        t ≠ z4 ∧ t ≠ z5 ∧ t ≠ z6 ∧ t ≠ z7 ∧ !isEmpty y))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

instance internalSetNegStep.defined :
    ℒₛₑₜ-function₂[V] internalSetNegStep via internalSetNegStep.dfn := by
  refine ⟨fun v ↦ ?_⟩
  classical
  simp [internalSetNegStep.dfn]
  unfold internalSetNegStep
  split_ifs <;> simp_all

/-- The same formula defines native negation in every ambient ZF model;
it is obtained from the exact internal rank-recursion certificate. -/
def internalSetNeg.dfn : Semisentence ℒₛₑₜ 2 :=
  rankRecursion.dfn internalSetNegStep.dfn

variable [V ⊧ₘ* 𝗭𝗙]

instance internalSetNeg.defined :
    ℒₛₑₜ-function₁[V] internalSetNeg via internalSetNeg.dfn := by
  unfold internalSetNeg internalSetNeg.dfn
  infer_instance

end LO.FirstOrder.SetTheory
