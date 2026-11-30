module

public import Foundation.FirstOrder.SetTheory.InternalGodelLocalEvaluation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Literal binary syntax constructor with a native set-valued opcode.
Opcode validity is deliberately left to the expression checker. -/
def boundedGodelNativeBinaryConstructor (c o a b : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedPairComponents c (boundedNumeralGraph 1 #0 ⋏
    boundedPairComponents #1 (.rel Language.Set.Rel.eq ![#0,boundedLiftTerm 4 o] ⋏
      boundedKPairGraph #1 (boundedLiftTerm 4 a) (boundedLiftTerm 4 b)))

/-- Literal unary syntax constructor with a native set-valued opcode.
Opcode validity is deliberately left to the expression checker. -/
def boundedGodelNativeUnaryConstructor (c o a : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedPairComponents c (boundedNumeralGraph 2 #0 ⋏
    boundedPairComponents #1 (.rel Language.Set.Rel.eq ![#0,boundedLiftTerm 4 o] ⋏
      .rel Language.Set.Rel.eq ![#1,boundedLiftTerm 4 a]))

theorem boundedGodelNativeBinaryConstructor_membershipBounded
    (c o a b : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelNativeBinaryConstructor c o a b) :=
  boundedPairComponents_membershipBounded c
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedPairComponents_membershipBounded #1
        (.and (.rel _ _) (boundedKPairGraph_membershipBounded _ _ _))))

theorem boundedGodelNativeUnaryConstructor_membershipBounded
    (c o a : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelNativeUnaryConstructor c o a) :=
  boundedPairComponents_membershipBounded c
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedPairComponents_membershipBounded #1
        (.and (.rel _ _) (.rel _ _))))

section ConstructorSemantics
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedGodelNativeBinaryConstructor
    (c o a b : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelNativeBinaryConstructor c o a b) ↔
      c.valm V e ε = internalGodelBinary (o.valm V e ε) (a.valm V e ε) (b.valm V e ε) := by
  have hLift (x y z w : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 4 t).valm V (x :> y :> z :> w :> e) ε = t.valm V e ε :=
    eval_boundedLiftTerm 4 ![x,y,z,w] e ε t
  simp only [boundedGodelNativeBinaryConstructor,eval_boundedPairComponents,
    LogicalConnective.HomClass.map_and,eval_boundedNumeralGraph_iff,
    Semiformula.eval_rel₂,eval_boundedKPairGraph_iff,Semiterm.val_bvar,
    Matrix.cons_val_zero,hLift]
  simp [internalGodelBinary,standardStructure]

theorem eval_boundedGodelNativeUnaryConstructor
    (c o a : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelNativeUnaryConstructor c o a) ↔
      c.valm V e ε = internalGodelUnary (o.valm V e ε) (a.valm V e ε) := by
  have hLift (x y z w : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 4 t).valm V (x :> y :> z :> w :> e) ε = t.valm V e ε :=
    eval_boundedLiftTerm 4 ![x,y,z,w] e ε t
  simp only [boundedGodelNativeUnaryConstructor,eval_boundedPairComponents,
    LogicalConnective.HomClass.map_and,eval_boundedNumeralGraph_iff,
    Semiformula.eval_rel₂,Semiterm.val_bvar,Matrix.cons_val_zero,hLift]
  simp [internalGodelUnary,standardStructure]

end ConstructorSemantics

end LO.FirstOrder.SetTheory
