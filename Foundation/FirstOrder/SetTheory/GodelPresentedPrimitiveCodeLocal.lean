module

public import Foundation.FirstOrder.SetTheory.GodelPresentedRoundComparison
public import Foundation.FirstOrder.SetTheory.GodelPresentedRoundLocal
public import Foundation.FirstOrder.SetTheory.LocalBoundedWitnessBlock
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Slots k,P,H,E,p,l,a,b,t; certify a primitive result in the
full-output fiber of the target p. Depth tests use only H. -/
def godelPresentedPrimitiveFiberFormula : Semisentence ℒₛₑₜ 9 :=
  godelRoundPresentationFormula.subst ![#6,#1,#0,#2] ⋏
    (godelRoundPresentationFormula.subst ![#7,#1,#0,#2] ⋏
      (godelPresentationPrimitiveOperationFormula.subst ![#5,#6,#7,#8] ⋏
        boundedPairMemGraph #3 #8 #4))

/-- Slots T,E,O,l,a,b,l',a',b'. This is a bounded comparison of
the two real argument values and the original operation labels. -/
def godelPresentedPrimitiveLtFormula : Semisentence ℒₛₑₜ 9 :=
  boundedPairMemGraph #0 #4 #7 ⋎
    (boundedPairMemGraph #1 #4 #7 ⋏
      (boundedPairMemGraph #0 #5 #8 ⋎
        (boundedPairMemGraph #1 #5 #8 ⋏ boundedPairMemGraph #2 #3 #6)))

theorem godelPresentedPrimitiveLtFormula_membershipBounded :
    IsMembershipBounded godelPresentedPrimitiveLtFormula :=
  .or (boundedPairMemGraph_membershipBounded _ _ _)
    (.and (boundedPairMemGraph_membershipBounded _ _ _)
      (.or (boundedPairMemGraph_membershipBounded _ _ _)
        (.and (boundedPairMemGraph_membershipBounded _ _ _)
          (boundedPairMemGraph_membershipBounded _ _ _))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem evalInSet_localSubst_to {M : V} {n m : ℕ}
    (φ : Semisentence ℒₛₑₜ m) (σ : Fin m → Semiterm ℒₛₑₜ Empty n)
    (e : Fin n → V) (he : ∀ i, e i ∈ M) (u : Fin m → V)
    (hU : ∀ i, (σ i).valm V e Empty.elim = u i) :
    evalInSet M e Empty.elim (φ.subst σ) ↔ evalInSet M u Empty.elim φ := by
  have h := evalInSet_closed_subst M φ σ e he
  rw [funext hU] at h
  exact h

theorem evalInSet_godelPresentedPrimitiveLtFormula_iff
    {A M T : V} (hM : IsTransitive M) (c d : Fin 4 → V)
    (he : ∀ i, (![T,internalGodelIndependentEqualityQueries A,godelOrderingLabelOrder,
        c 0,c 1,c 2,d 0,d 1,d 2] : Fin 9 → V) i ∈ M) :
    evalInSet M ![T,internalGodelIndependentEqualityQueries A,godelOrderingLabelOrder,
        c 0,c 1,c 2,d 0,d 1,d 2] Empty.elim godelPresentedPrimitiveLtFormula ↔
      godelPresentedPrimitiveCodeLt A T c d := by
  rw [godelPresentedPrimitiveLtFormula_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim he (fun i ↦ nomatch i)]
  simp only [godelPresentedPrimitiveLtFormula,godelPresentedPrimitiveCodeLt,
    LogicalConnective.HomClass.map_or,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.or_eq,LogicalConnective.Prop.and_eq,
    eval_boundedPairMemGraph_iff,Semiterm.val_bvar]
  rfl

/-- Literal semantics of the primitive fiber test, including the
original common-context constructors and both bounded-depth arguments. -/
theorem evalInSet_godelPresentedPrimitiveFiberFormula_iff
    {A M H k p : V} (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (hH : ∀ n c : V, IsInternalGodelExpression n c → ∀ d : V,
      (⟨d,c⟩ₖ : V) ∈ H ↔ d = internalGodelExpressionDepth c)
    (c : Fin 4 → V)
    (he : ∀ i, (![k,internalGodelPresentationPool A,H,internalGodelIndependentEqualityQueries A,
      p,c 0,c 1,c 2,c 3] : Fin 9 → V) i ∈ M) :
    evalInSet M ![k,internalGodelPresentationPool A,H,internalGodelIndependentEqualityQueries A,
      p,c 0,c 1,c 2,c 3] Empty.elim godelPresentedPrimitiveFiberFormula ↔
      IsGodelPresentedPrimitiveCode A k c ∧
        (⟨c 3,p⟩ₖ : V) ∈ internalGodelIndependentEqualityQueries A := by
  let P := internalGodelPresentationPool A
  let E := internalGodelIndependentEqualityQueries A
  let e : Fin 9 → V := ![k,P,H,E,p,c 0,c 1,c 2,c 3]
  have hl := evalInSet_localSubst_to godelRoundPresentationFormula ![#6,#1,#0,#2] e he
    ![c 1,P,k,H] (by intro i; fin_cases i <;> rfl)
  have hr := evalInSet_localSubst_to godelRoundPresentationFormula ![#7,#1,#0,#2] e he
    ![c 2,P,k,H] (by intro i; fin_cases i <;> rfl)
  have hOp := evalInSet_localSubst_to godelPresentationPrimitiveOperationFormula ![#5,#6,#7,#8] e he
    ![c 0,c 1,c 2,c 3] (by intro i; fin_cases i <;> rfl)
  have hLeft : evalInSet M ![c 1,P,k,H] Empty.elim godelRoundPresentationFormula ↔
      IsGodelRoundPresentation A k (c 1) := by
    apply evalInSet_godelRoundPresentationFormula_iff hM _ ?_ rfl hH
    intro i
    fin_cases i
    · exact he 6
    · exact he 1
    · exact he 0
    · exact he 2
  have hRight : evalInSet M ![c 2,P,k,H] Empty.elim godelRoundPresentationFormula ↔
      IsGodelRoundPresentation A k (c 2) := by
    apply evalInSet_godelRoundPresentationFormula_iff hM _ ?_ rfl hH
    intro i
    fin_cases i
    · exact he 7
    · exact he 1
    · exact he 0
    · exact he 2
  have hOperation : evalInSet M ![c 0,c 1,c 2,c 3] Empty.elim godelPresentationPrimitiveOperationFormula ↔
      IsGodelPresentationPrimitiveOperation (c 0) (c 1) (c 2) (c 3) := by
    exact evalInSet_godelPresentationPrimitiveOperationFormula hM hHF
      (he 5) (he 6) (he 7) (he 8)
  have hEq : evalInSet M e Empty.elim (boundedPairMemGraph #3 #8 #4) ↔
      (⟨c 3,p⟩ₖ : V) ∈ E :=
    ((boundedPairMemGraph_membershipBounded (#3 : Semiterm ℒₛₑₜ Empty 9) #8 #4).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦ nomatch i)).trans
      (eval_boundedPairMemGraph_iff e Empty.elim _ _ _)
  change evalInSet M e Empty.elim godelPresentedPrimitiveFiberFormula ↔ _
  rw [godelPresentedPrimitiveFiberFormula]
  simp only [evalInSet_and_iff,hl,hr,hOp,hLeft,hRight,hOperation,hEq,IsGodelPresentedPrimitiveCode]
  exact ⟨fun ⟨hA,hB,hC,hD⟩ ↦ ⟨⟨hA,hB,hC⟩,hD⟩,
    fun ⟨⟨hA,hB,hC⟩,hD⟩ ↦ ⟨hA,hB,hC,hD⟩⟩

/-- Every valid primitive-code candidate is in any one support set
covering the presentation pool and the finite label domain. This is
used for bounded search over competing codes, with no output values. -/
theorem IsGodelPresentedPrimitiveCode.coords_mem_of_cover {A k W : V} {c : Fin 4 → V}
    (hc : IsGodelPresentedPrimitiveCode A k c)
    (hP : internalGodelPresentationPool A ⊆ W) (hL : (godelOrderingLabelDomain : V) ⊆ W) :
    ∀ i, c i ∈ W := by
  intro i
  fin_cases i
  · exact hL _ hc.label_mem
  · exact hP _ hc.1.1
  · exact hP _ hc.2.1.1
  · exact hP _ hc.result_mem_pool_and_value.1

end LO.FirstOrder.SetTheory
