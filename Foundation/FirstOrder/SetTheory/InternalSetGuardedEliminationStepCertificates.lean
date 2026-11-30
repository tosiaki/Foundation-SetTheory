module

public import Foundation.FirstOrder.SetTheory.InternalSetAtomicEnumerationCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetGuardedEliminationLocal
public import Foundation.FirstOrder.SetTheory.InternalSetSubstStepBounded
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory
open scoped Classical

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The unchanged guarded step with its current context and argument map
supplied explicitly. Only the actual requested body is read under a binder;
the original guard is retained literally. All raw inputs are totalized. -/
noncomputable def internalSetGuardedEliminationCurrentStep (E : V → V → V → V → V)
    (s X N b p H d : V) : V :=
  if kpair.π₁ p = (0 : V) then
    internalSetEnumeratorAtom E s X N
      (kpair.π₁ (kpair.π₂ (kpair.π₂ p)))
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))) b else
  if kpair.π₁ p = (1 : V) then
    internalSetEnumeratorNAtom E s X N
      (kpair.π₁ (kpair.π₂ (kpair.π₂ p)))
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))) b else
  if kpair.π₁ p = (2 : V) then internalSetVerum else
  if kpair.π₁ p = (3 : V) then internalSetFalsum else
  if kpair.π₁ p = (4 : V) then
    internalSetAnd ((H ‘ (kpair.π₁ (kpair.π₂ p))) ‘ d)
      ((H ‘ (kpair.π₂ (kpair.π₂ p))) ‘ d) else
  if kpair.π₁ p = (5 : V) then
    internalSetOr ((H ‘ (kpair.π₁ (kpair.π₂ p))) ‘ d)
      ((H ‘ (kpair.π₂ (kpair.π₂ p))) ‘ d) else
  if kpair.π₁ p = (6 : V) then
    let guard := kpair.π₁ (kpair.π₂ (kpair.π₂ p))
    let body := (H ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))) ‘ (succ d)
    if kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ guard)))) = internalSetFvar s then
      internalSetEnumeratorBall E X N b body
    else internalSetAll (internalSetOr guard body) else
  if kpair.π₁ p = (7 : V) then
    let guard := kpair.π₁ (kpair.π₂ (kpair.π₂ p))
    let body := (H ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))) ‘ (succ d)
    if kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ guard)))) = internalSetFvar s then
      E X N b body
    else internalSetExs (internalSetAnd guard body) else ∅

/-- No approximation or re-encoding of the old compiler step is involved. -/
theorem internalSetGuardedEliminationCurrentStep_eq_stepAt
    (E : V → V → V → V → V) (q p H d : V) :
    internalSetGuardedEliminationCurrentStep E (kpair.π₁ q) (kpair.π₁ (kpair.π₂ q))
      (internalSetGuardedEliminationContextAt q d) (internalSetGuardedEliminationTermsAt q d)
      p H d = internalSetGuardedEliminationStepAt E q p H d := rfl

def boundedInternalSetGuardedAtomStep (ψ : Semisentence ℒₛₑₜ 9) : Semisentence ℒₛₑₜ 9 :=
  membershipBex #8 (membershipBex #9 (membershipBex #10 (membershipBex #11
    (membershipBex #12 (membershipBex #13
      (boundedPi2Graph #5 #11 ⋏ boundedPi1Graph #4 #5 ⋏
        boundedPi2Graph #3 #5 ⋏ boundedPi1Graph #2 #3 ⋏
        boundedPi2Graph #1 #3 ⋏ boundedPi1Graph #0 #1 ⋏
        ψ.subst ![#6,#7,#8,#9,#4,#2,#0,#10,#14]))))))

theorem boundedInternalSetGuardedAtomStep_membershipBounded {ψ : Semisentence ℒₛₑₜ 9}
    (hψ : IsMembershipBounded ψ) : IsMembershipBounded (boundedInternalSetGuardedAtomStep ψ) :=
  .bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12 (.bex #13
    (.and (boundedPi2Graph_membershipBounded _ _) (.and (boundedPi1Graph_membershipBounded _ _)
      (.and (boundedPi2Graph_membershipBounded _ _) (.and (boundedPi1Graph_membershipBounded _ _)
        (.and (boundedPi2Graph_membershipBounded _ _) (.and (boundedPi1Graph_membershipBounded _ _)
          (hψ.subst _))))))))))))

def boundedInternalSetGuardedBinderStep (all : Bool) (φ : Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 9 :=
  membershipBex #8 (membershipBex #9 (membershipBex #10 (membershipBex #11
    (membershipBex #12 (membershipBex #13 (membershipBex #14 (membershipBex #15
      (membershipBex #16 (membershipBex #17
        (boundedPi2Graph #9 #15 ⋏ boundedPi1Graph #8 #9 ⋏
          boundedPi2Graph #7 #9 ⋏ boundedInsertGraph #6 #17 #17 ⋏
          boundedNestedValue.subst ![#5,#16,#7,#6] ⋏
          boundedPi2Graph #4 #8 ⋏ boundedPi2Graph #3 #4 ⋏
          boundedPi2Graph #2 #3 ⋏ boundedPi2Graph #1 #2 ⋏ boundedPi1Graph #0 #1 ⋏
          boundedSetSyntaxProductionCase (boundedTaggedKPairGraph 1 #0 #11)
            ((if all then boundedInternalSetEnumeratorBallWitness φ else φ).subst
              ![#10,#12,#13,#14,#5,#18])
            (membershipBex #18
              (boundedInternalSetBinaryGraph (if all then 5 else 4) #0 #9 #6 ⋏
                boundedTaggedKPairGraph (if all then 6 else 7) #11 #0))))))))))))

theorem boundedInternalSetGuardedBinderStep_membershipBounded (all : Bool) {φ : Semisentence ℒₛₑₜ 6}
    (hφ : IsMembershipBounded φ) : IsMembershipBounded (boundedInternalSetGuardedBinderStep all φ) := by
  unfold boundedInternalSetGuardedBinderStep
  refine .bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12 (.bex #13
    (.bex #14 (.bex #15 (.bex #16 (.bex #17 ?_)))))))))
  refine .and (boundedPi2Graph_membershipBounded _ _) (.and (boundedPi1Graph_membershipBounded _ _)
    (.and (boundedPi2Graph_membershipBounded _ _) (.and (boundedInsertGraph_membershipBounded _ _ _)
      (.and (boundedNestedValue_membershipBounded.subst _) (.and (boundedPi2Graph_membershipBounded _ _)
        (.and (boundedPi2Graph_membershipBounded _ _) (.and (boundedPi2Graph_membershipBounded _ _)
          (.and (boundedPi2Graph_membershipBounded _ _) (.and (boundedPi1Graph_membershipBounded _ _) ?_)))))))))
  refine boundedSetSyntaxProductionCase_membershipBounded (boundedTaggedKPairGraph_membershipBounded _ _ _) ?_
    (.bex #18 (.and (boundedInternalSetBinaryGraph_membershipBounded _ _ _ _)
      (boundedTaggedKPairGraph_membershipBounded _ _ _)))
  cases all
  · exact hφ.subst _
  · exact (boundedInternalSetEnumeratorBallWitness_membershipBounded hφ).subst _

/-- Literal guarded current-state output production.
Arguments y,s,X,N,b,p,H,d,C. Only named final lookup values are bounded;
neither the history nor any whole omega-indexed table is put into C. -/
def boundedInternalSetGuardedEliminationCurrentStepWitness (φ : Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 9 :=
  membershipBex #8 (membershipBex #9
    (boundedPi1Graph #1 #7 ⋏ boundedPi2Graph #0 #7 ⋏
      boundedSetSyntaxProductionCase (boundedNumeralGraph 0 #1)
        ((boundedInternalSetGuardedAtomStep (boundedInternalSetEnumeratorAtomWitness φ)).subst
          ![#2,#3,#4,#5,#6,#0,#8,#9,#10])
        (boundedSetSyntaxProductionCase (boundedNumeralGraph 1 #1)
          ((boundedInternalSetGuardedAtomStep (boundedInternalSetEnumeratorNAtomWitness φ)).subst
            ![#2,#3,#4,#5,#6,#0,#8,#9,#10])
          (boundedSetSyntaxProductionCase (boundedNumeralGraph 2 #1)
            (boundedInternalSetVerumGraph #2)
            (boundedSetSyntaxProductionCase (boundedNumeralGraph 3 #1)
              (boundedInternalSetFalsumGraph #2)
              (boundedSetSyntaxProductionCase (boundedNumeralGraph 4 #1)
                ((boundedInternalSetSubstBinaryStep 4).subst ![#2,#0,#8,#9,#10])
                (boundedSetSyntaxProductionCase (boundedNumeralGraph 5 #1)
                  ((boundedInternalSetSubstBinaryStep 5).subst ![#2,#0,#8,#9,#10])
                  (boundedSetSyntaxProductionCase (boundedNumeralGraph 6 #1)
                    ((boundedInternalSetGuardedBinderStep true φ).subst ![#2,#3,#4,#5,#6,#0,#8,#9,#10])
                    (boundedSetSyntaxProductionCase (boundedNumeralGraph 7 #1)
                      ((boundedInternalSetGuardedBinderStep false φ).subst ![#2,#3,#4,#5,#6,#0,#8,#9,#10])
                      (boundedNumeralGraph 0 #2))))))))))

theorem boundedInternalSetGuardedEliminationCurrentStepWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetGuardedEliminationCurrentStepWitness φ) := by
  unfold boundedInternalSetGuardedEliminationCurrentStepWitness
  refine .bex #8 (.bex #9 (.and (boundedPi1Graph_membershipBounded _ _)
    (.and (boundedPi2Graph_membershipBounded _ _) ?_)))
  refine boundedSetSyntaxProductionCase_membershipBounded (boundedNumeralGraph_membershipBounded _ _)
    ((boundedInternalSetGuardedAtomStep_membershipBounded (boundedInternalSetEnumeratorAtomWitness_membershipBounded hφ)).subst _) ?_
  refine boundedSetSyntaxProductionCase_membershipBounded (boundedNumeralGraph_membershipBounded _ _)
    ((boundedInternalSetGuardedAtomStep_membershipBounded (boundedInternalSetEnumeratorNAtomWitness_membershipBounded hφ)).subst _) ?_
  refine boundedSetSyntaxProductionCase_membershipBounded (boundedNumeralGraph_membershipBounded _ _)
    (boundedInternalSetVerumGraph_membershipBounded _) ?_
  refine boundedSetSyntaxProductionCase_membershipBounded (boundedNumeralGraph_membershipBounded _ _)
    (boundedInternalSetFalsumGraph_membershipBounded _) ?_
  refine boundedSetSyntaxProductionCase_membershipBounded (boundedNumeralGraph_membershipBounded _ _)
    ((boundedInternalSetSubstBinaryStep_membershipBounded 4).subst _) ?_
  refine boundedSetSyntaxProductionCase_membershipBounded (boundedNumeralGraph_membershipBounded _ _)
    ((boundedInternalSetSubstBinaryStep_membershipBounded 5).subst _) ?_
  exact boundedSetSyntaxProductionCase_membershipBounded (boundedNumeralGraph_membershipBounded _ _)
    ((boundedInternalSetGuardedBinderStep_membershipBounded true hφ).subst _)
    (boundedSetSyntaxProductionCase_membershipBounded (boundedNumeralGraph_membershipBounded _ _)
      ((boundedInternalSetGuardedBinderStep_membershipBounded false hφ).subst _) (boundedNumeralGraph_membershipBounded _ _))

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem leaf_eval {m j : ℕ} (ψ : Semisentence ℒₛₑₜ m)
    (σ : Fin m → Fin j) (e : Fin j → V) :
    V ⊧/e (ψ.subst (fun i ↦ #(σ i))) ↔ V ⊧/(fun i ↦ e (σ i)) ψ := by
  rw [Semiformula.eval_substs]
  rfl

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem atom_eval (ψ : Semisentence ℒₛₑₜ 9) (y s X N b a H d C : V) :
    V ⊧/![y,s,X,N,b,a,H,d,C] (boundedInternalSetGuardedAtomStep ψ) ↔
      ∃ q ∈ C, ∃ r ∈ C, ∃ v ∈ C, ∃ z ∈ C, ∃ w ∈ C, ∃ u ∈ C,
        q = kpair.π₂ a ∧ r = kpair.π₁ q ∧ v = kpair.π₂ q ∧
          z = kpair.π₁ v ∧ w = kpair.π₂ v ∧ u = kpair.π₁ w ∧
          V ⊧/![y,s,X,N,r,z,u,b,C] ψ := by
  have hLeaf (ρ : Fin 15 → V) :
      V ⊧/ρ (ψ.subst ![#6,#7,#8,#9,#4,#2,#0,#10,#14]) ↔
        V ⊧/![ρ 6,ρ 7,ρ 8,ρ 9,ρ 4,ρ 2,ρ 0,ρ 10,ρ 14] ψ := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#6,#7,#8,#9,#4,#2,#0,#10,#14] i :
        Semiterm ℒₛₑₜ Empty 15).valm V ρ Empty.elim) =
        ![ρ 6,ρ 7,ρ 8,ρ 9,ρ 4,ρ 2,ρ 0,ρ 10,ρ 14] := by
      funext i; fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetGuardedAtomStep,eval_membershipBex,Semiterm.val_bvar,Matrix.cons_val,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    eval_boundedPi1Graph_iff,eval_boundedPi2Graph_iff,hLeaf]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem binder_eval (all : Bool) (φ : Semisentence ℒₛₑₜ 6)
    (y s X N b a H d C : V) :
    V ⊧/![y,s,X,N,b,a,H,d,C] (boundedInternalSetGuardedBinderStep all φ) ↔
      ∃ v ∈ C, ∃ g ∈ C, ∃ q ∈ C, ∃ l ∈ C, ∃ w ∈ C,
        ∃ g₁ ∈ C, ∃ g₂ ∈ C, ∃ g₃ ∈ C, ∃ g₄ ∈ C, ∃ u ∈ C,
          v = kpair.π₂ a ∧ g = kpair.π₁ v ∧ q = kpair.π₂ v ∧ l = succ d ∧
          w = (H ‘ q) ‘ l ∧ g₁ = kpair.π₂ g ∧ g₂ = kpair.π₂ g₁ ∧
          g₃ = kpair.π₂ g₂ ∧ g₄ = kpair.π₂ g₃ ∧ u = kpair.π₁ g₄ ∧
          (if u = internalSetFvar s then
            V ⊧/![y,X,N,b,w,C] (if all then boundedInternalSetEnumeratorBallWitness φ else φ)
          else ∃ j ∈ C, j = (if all then internalSetOr g w else internalSetAnd g w) ∧
            y = (if all then internalSetAll j else internalSetExs j)) := by
  have hCall (ρ : Fin 19 → V) :
      V ⊧/ρ ((if all then boundedInternalSetEnumeratorBallWitness φ else φ).subst
        ![#10,#12,#13,#14,#5,#18]) ↔
      V ⊧/![ρ 10,ρ 12,ρ 13,ρ 14,ρ 5,ρ 18]
        (if all then boundedInternalSetEnumeratorBallWitness φ else φ) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#10,#12,#13,#14,#5,#18] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) =
        ![ρ 10,ρ 12,ρ 13,ρ 14,ρ 5,ρ 18] := by
      funext i; fin_cases i <;> rfl
    rw [hEnv]
  have hLookup (ρ : Fin 19 → V) :
      V ⊧/ρ (boundedNestedValue.subst ![#5,#16,#7,#6]) ↔
        ρ 5 = ((ρ 16) ‘ (ρ 7)) ‘ (ρ 6) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#5,#16,#7,#6] i : Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) =
        ![ρ 5,ρ 16,ρ 7,ρ 6] := by
      funext i; fin_cases i <;> rfl
    rw [hEnv,eval_boundedNestedValue_iff]
    rfl
  simp only [boundedInternalSetGuardedBinderStep,eval_membershipBex,Semiterm.val_bvar,Matrix.cons_val,
      LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
      eval_boundedPi1Graph_iff,eval_boundedPi2Graph_iff,eval_boundedInsertGraph_iff,
      eval_boundedSetSyntaxProductionCase_if,eval_boundedTaggedKPairGraph_iff,
      eval_boundedInternalSetBinaryGraph_iff,hCall,hLookup,internalSetFvar,cast_one_def,SetTheory.succ,internalSetOr,internalSetAnd,
      internalSetAll,internalSetExs]
  cases all <;> rfl


attribute [local irreducible] boundedInternalSetGuardedAtomStep boundedInternalSetGuardedBinderStep

private def currentBranch (φ : Semisentence ℒₛₑₜ 6) (y s X N b p H d C : V) : Prop :=
  if kpair.π₁ p = (0 : V) then
    V ⊧/![y,s,X,N,b,kpair.π₂ p,H,d,C] (boundedInternalSetGuardedAtomStep (boundedInternalSetEnumeratorAtomWitness φ)) else
  if kpair.π₁ p = (1 : V) then
    V ⊧/![y,s,X,N,b,kpair.π₂ p,H,d,C] (boundedInternalSetGuardedAtomStep (boundedInternalSetEnumeratorNAtomWitness φ)) else
  if kpair.π₁ p = (2 : V) then y = internalSetVerum else
  if kpair.π₁ p = (3 : V) then y = internalSetFalsum else
  if kpair.π₁ p = (4 : V) then
    V ⊧/![y,kpair.π₂ p,H,d,C] (boundedInternalSetSubstBinaryStep 4) else
  if kpair.π₁ p = (5 : V) then
    V ⊧/![y,kpair.π₂ p,H,d,C] (boundedInternalSetSubstBinaryStep 5) else
  if kpair.π₁ p = (6 : V) then
    V ⊧/![y,s,X,N,b,kpair.π₂ p,H,d,C] (boundedInternalSetGuardedBinderStep true φ) else
  if kpair.π₁ p = (7 : V) then
    V ⊧/![y,s,X,N,b,kpair.π₂ p,H,d,C] (boundedInternalSetGuardedBinderStep false φ) else y = ∅

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem step_eval (φ : Semisentence ℒₛₑₜ 6) (y s X N b p H d C : V) :
    V ⊧/![y,s,X,N,b,p,H,d,C] (boundedInternalSetGuardedEliminationCurrentStepWitness φ) ↔
      kpair.π₁ p ∈ C ∧ kpair.π₂ p ∈ C ∧ currentBranch φ y s X N b p H d C := by
  have hNine (ψ : Semisentence ℒₛₑₜ 9) (ρ : Fin 11 → V) :
      V ⊧/ρ (ψ.subst ![#2,#3,#4,#5,#6,#0,#8,#9,#10]) ↔
        V ⊧/![ρ 2,ρ 3,ρ 4,ρ 5,ρ 6,ρ 0,ρ 8,ρ 9,ρ 10] ψ := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#2,#3,#4,#5,#6,#0,#8,#9,#10] i :
        Semiterm ℒₛₑₜ Empty 11).valm V ρ Empty.elim) =
        ![ρ 2,ρ 3,ρ 4,ρ 5,ρ 6,ρ 0,ρ 8,ρ 9,ρ 10] := by
      funext i; fin_cases i <;> rfl
    rw [hEnv]
  have hFive (ψ : Semisentence ℒₛₑₜ 5) (ρ : Fin 11 → V) :
      V ⊧/ρ (ψ.subst ![#2,#0,#8,#9,#10]) ↔ V ⊧/![ρ 2,ρ 0,ρ 8,ρ 9,ρ 10] ψ := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#2,#0,#8,#9,#10] i :
        Semiterm ℒₛₑₜ Empty 11).valm V ρ Empty.elim) = ![ρ 2,ρ 0,ρ 8,ρ 9,ρ 10] := by
      funext i; fin_cases i <;> rfl
    rw [hEnv]
  have hData : V ⊧/![y,s,X,N,b,p,H,d,C] (boundedInternalSetGuardedEliminationCurrentStepWitness φ) ↔
      ∃ tag ∈ C, ∃ a ∈ C, tag = kpair.π₁ p ∧ a = kpair.π₂ p ∧
        (if tag = (0 : V) then V ⊧/![y,s,X,N,b,a,H,d,C]
          (boundedInternalSetGuardedAtomStep (boundedInternalSetEnumeratorAtomWitness φ)) else
        if tag = (1 : V) then V ⊧/![y,s,X,N,b,a,H,d,C]
          (boundedInternalSetGuardedAtomStep (boundedInternalSetEnumeratorNAtomWitness φ)) else
        if tag = (2 : V) then y = internalSetVerum else
        if tag = (3 : V) then y = internalSetFalsum else
        if tag = (4 : V) then V ⊧/![y,a,H,d,C] (boundedInternalSetSubstBinaryStep 4) else
        if tag = (5 : V) then V ⊧/![y,a,H,d,C] (boundedInternalSetSubstBinaryStep 5) else
        if tag = (6 : V) then V ⊧/![y,s,X,N,b,a,H,d,C] (boundedInternalSetGuardedBinderStep true φ) else
        if tag = (7 : V) then V ⊧/![y,s,X,N,b,a,H,d,C] (boundedInternalSetGuardedBinderStep false φ) else y = ∅) := by
    simp only [boundedInternalSetGuardedEliminationCurrentStepWitness,eval_membershipBex,
      Semiterm.val_bvar,Matrix.cons_val,LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
      eval_boundedPi1Graph_iff,eval_boundedPi2Graph_iff,eval_boundedSetSyntaxProductionCase_if,
      eval_boundedNumeralGraph_iff,eval_boundedInternalSetVerumGraph_iff,
      eval_boundedInternalSetFalsumGraph_iff,hNine,hFive,cast_zero_def,zero_def]
    rfl
  rw [hData]
  constructor
  · rintro ⟨_,ht,_,ha,rfl,rfl,h⟩
    exact ⟨ht,ha,h⟩
  · rintro ⟨ht,ha,h⟩
    exact ⟨_,ht,_,ha,rfl,rfl,h⟩

attribute [local irreducible] boundedInternalSetGuardedEliminationCurrentStepWitness

variable {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem atom_sound {ψ : Semisentence ℒₛₑₜ 9}
    {y s X N b a H d C : V}
    (h : V ⊧/![y,s,X,N,b,a,H,d,C] (boundedInternalSetGuardedAtomStep ψ)) :
    V ⊧/![y,s,X,N,kpair.π₁ (kpair.π₂ a),kpair.π₁ (kpair.π₂ (kpair.π₂ a)),
      kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ a))),b,C] ψ := by
  obtain ⟨q,_hq,r,_hr,v,_hv,z,_hz,w,_hw,u,_hu,rfl,rfl,rfl,rfl,rfl,rfl,hCall⟩ :=
    (atom_eval ψ y s X N b a H d C).mp h
  exact hCall

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem atom_mono {ψ : Semisentence ℒₛₑₜ 9} {y s X N b a H d C D : V}
    (hCD : C ⊆ D)
    (hψ : ∀ r z u, (V ⊧/![y,s,X,N,r,z,u,b,C] ψ) → V ⊧/![y,s,X,N,r,z,u,b,D] ψ)
    (h : V ⊧/![y,s,X,N,b,a,H,d,C] (boundedInternalSetGuardedAtomStep ψ)) :
    V ⊧/![y,s,X,N,b,a,H,d,D] (boundedInternalSetGuardedAtomStep ψ) := by
  obtain ⟨q,hq,r,hr,v,hv,z,hz,w,hw,u,hu,hQ,hR,hV,hZ,hW,hU,hCall⟩ :=
    (atom_eval ψ y s X N b a H d C).mp h
  exact (atom_eval ψ y s X N b a H d D).mpr
    ⟨q,hCD _ hq,r,hCD _ hr,v,hCD _ hv,z,hCD _ hz,w,hCD _ hw,u,hCD _ hu,
      hQ,hR,hV,hZ,hW,hU,hψ r z u hCall⟩

private noncomputable def binderResult (all : Bool) (E : V → V → V → V → V)
    (s X N b a H d : V) : V :=
  let g := kpair.π₁ (kpair.π₂ a)
  let w := (H ‘ (kpair.π₂ (kpair.π₂ a))) ‘ (succ d)
  if kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ g)))) = internalSetFvar s then
    if all then internalSetEnumeratorBall E X N b w else E X N b w
  else if all then internalSetAll (internalSetOr g w) else internalSetExs (internalSetAnd g w)

private theorem binder_sound (hP : IsInternalSetEnumeratorProduction k E φ)
    (all : Bool) {y s X N b a H d C : V}
    (h : V ⊧/![y,s,X,N,b,a,H,d,C] (boundedInternalSetGuardedBinderStep all φ)) :
    y = binderResult all E s X N b a H d := by
  obtain ⟨v,_hv,g,_hg,q,_hq,l,_hl,w,_hw,g₁,_h₁,g₂,_h₂,g₃,_h₃,g₄,_h₄,u,_hu,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hCall⟩ := (binder_eval all φ y s X N b a H d C).mp h
  unfold binderResult
  by_cases hHole : kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂
      (kpair.π₁ (kpair.π₂ a)))))) = internalSetFvar s
  · simp only [if_pos hHole] at hCall ⊢
    cases all
    · exact hP.sound hCall
    · exact boundedInternalSetEnumeratorBallWitness_sound hP hCall
  · simp only [if_neg hHole] at hCall ⊢
    obtain ⟨j,_hj,rfl,hy⟩ := hCall
    cases all <;> exact hy

private theorem binder_mono (hP : IsInternalSetEnumeratorProduction k E φ)
    (all : Bool) {y s X N b a H d C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y,s,X,N,b,a,H,d,C] (boundedInternalSetGuardedBinderStep all φ)) :
    V ⊧/![y,s,X,N,b,a,H,d,D] (boundedInternalSetGuardedBinderStep all φ) := by
  obtain ⟨v,hv,g,hg,q,hq,l,hl,w,hw,g₁,h₁,g₂,h₂,g₃,h₃,g₄,h₄,u,hu,
    hV,hG,hQ,hL,hW,h₁',h₂',h₃',h₄',hU,hCall⟩ := (binder_eval all φ y s X N b a H d C).mp h
  apply (binder_eval all φ y s X N b a H d D).mpr
  refine ⟨v,hCD _ hv,g,hCD _ hg,q,hCD _ hq,l,hCD _ hl,w,hCD _ hw,
    g₁,hCD _ h₁,g₂,hCD _ h₂,g₃,hCD _ h₃,g₄,hCD _ h₄,u,hCD _ hu,
    hV,hG,hQ,hL,hW,h₁',h₂',h₃',h₄',hU,?_⟩
  by_cases hHole : u = internalSetFvar s
  · simp only [if_pos hHole] at hCall ⊢
    cases all
    · exact hP.mono hCD hCall
    · exact boundedInternalSetEnumeratorBallWitness_mono_support hP hCD hCall
  · simp only [if_neg hHole] at hCall ⊢
    obtain ⟨j,hj,hJ,hy⟩ := hCall
    exact ⟨j,hCD _ hj,hJ,hy⟩

/-- Every accepted raw row gives the exact current-state step.
No grammar, HF, source-marker or history-function premise is hidden. -/
theorem boundedInternalSetGuardedEliminationCurrentStepWitness_sound
    (hP : IsInternalSetEnumeratorProduction k E φ) {y s X N b p H d C : V}
    (h : V ⊧/![y,s,X,N,b,p,H,d,C] (boundedInternalSetGuardedEliminationCurrentStepWitness φ)) :
    y = internalSetGuardedEliminationCurrentStep E s X N b p H d := by
  have hData := ((step_eval φ y s X N b p H d C).mp h).2.2
  unfold currentBranch at hData
  unfold internalSetGuardedEliminationCurrentStep
  split_ifs at hData ⊢ with h0 h1 h2 h3 h4 h5 h6 h7
  · exact boundedInternalSetEnumeratorAtomWitness_sound hP (atom_sound hData)
  · exact boundedInternalSetEnumeratorNAtomWitness_sound hP (atom_sound hData)
  · exact hData
  · exact hData
  · exact ((eval_boundedInternalSetSubstBinaryStep_iff 4 _).mp hData).2.2.2.2
  · exact ((eval_boundedInternalSetSubstBinaryStep_iff 5 _).mp hData).2.2.2.2
  · exact binder_sound hP true hData
  · exact binder_sound hP false hData
  · exact hData

private theorem branch_mono
    (hP : IsInternalSetEnumeratorProduction k E φ) {y s X N b p H d C D : V}
    (hCD : C ⊆ D)
    (hData : currentBranch φ y s X N b p H d C) :
    currentBranch φ y s X N b p H d D := by
  unfold currentBranch at hData ⊢
  split_ifs at hData ⊢ with h0 h1 h2 h3 h4 h5 h6 h7
  · exact atom_mono hCD (fun r z u ↦ boundedInternalSetEnumeratorAtomWitness_mono_support hP hCD) hData
  · exact atom_mono hCD (fun r z u ↦ boundedInternalSetEnumeratorNAtomWitness_mono_support hP hCD) hData
  · exact hData
  · exact hData
  · obtain ⟨hl,hr,hv,hw,hy⟩ := (eval_boundedInternalSetSubstBinaryStep_iff 4 _).mp hData
    exact (eval_boundedInternalSetSubstBinaryStep_iff 4 _).mpr
      ⟨hCD _ hl,hCD _ hr,hCD _ hv,hCD _ hw,hy⟩
  · obtain ⟨hl,hr,hv,hw,hy⟩ := (eval_boundedInternalSetSubstBinaryStep_iff 5 _).mp hData
    exact (eval_boundedInternalSetSubstBinaryStep_iff 5 _).mpr
      ⟨hCD _ hl,hCD _ hr,hCD _ hv,hCD _ hw,hy⟩
  · exact binder_mono hP true hCD hData
  · exact binder_mono hP false hCD hData
  · exact hData



/-- All local certificates survive arbitrary enlargement of the outer
support. No transitivity condition is placed on that outer support. -/
theorem boundedInternalSetGuardedEliminationCurrentStepWitness_mono_support
    (hP : IsInternalSetEnumeratorProduction k E φ) {y s X N b p H d C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![y,s,X,N,b,p,H,d,C] (boundedInternalSetGuardedEliminationCurrentStepWitness φ)) :
    V ⊧/![y,s,X,N,b,p,H,d,D] (boundedInternalSetGuardedEliminationCurrentStepWitness φ) := by
  obtain ⟨ht,ha,hData⟩ := (step_eval φ y s X N b p H d C).mp h
  exact (step_eval φ y s X N b p H d D).mpr
    ⟨hCD _ ht,hCD _ ha,branch_mono hP hCD hData⟩

private theorem finite_hf {m : ℕ} (a : Fin m → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

private theorem binary_hf (tag : ℕ) {a b : V}
    (ha : a ∈ cumulativeHierarchy (ω : V)) (hb : b ∈ cumulativeHierarchy (ω : V)) :
    (⟨(tag : V),⟨a,b⟩ₖ⟩ₖ : V) ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω tag))
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy ha hb)

private theorem unary_hf (tag : ℕ) {a : V} (ha : a ∈ cumulativeHierarchy (ω : V)) :
    (⟨(tag : V),a⟩ₖ : V) ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω tag)) ha

private theorem atom_complete {ψ : Semisentence ℒₛₑₜ 9}
    {y s X N b a H d C : V} (ha : a ∈ cumulativeHierarchy (ω : V))
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hMono : ∀ D, C ⊆ D →
      (V ⊧/![y,s,X,N,kpair.π₁ (kpair.π₂ a),kpair.π₁ (kpair.π₂ (kpair.π₂ a)),
        kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ a))),b,D] ψ)) :
    ∃ D ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y,s,X,N,b,a,H,d,D] (boundedInternalSetGuardedAtomStep ψ) := by
  let q := kpair.π₂ a
  let r := kpair.π₁ q
  let v := kpair.π₂ q
  let z := kpair.π₁ v
  let w := kpair.π₂ v
  let u := kpair.π₁ w
  have hq := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha
  have hr := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hq
  have hv := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hq
  have hz := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hv
  have hw := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hv
  have hu := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hw
  let a₀ : Fin 6 → V := ![q,r,v,z,w,u]
  let D := C ∪ quoteInternalFiniteSet a₀ Finset.univ
  have hCD : C ⊆ D := fun _ hx ↦ mem_union_iff.mpr (.inl hx)
  have hMem (i : Fin 6) : a₀ i ∈ D :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  have hFinite : quoteInternalFiniteSet a₀ Finset.univ ∈ cumulativeHierarchy (ω : V) :=
    finite_hf a₀ (by
      simp only [a₀,Fin.forall_fin_succ]
      exact ⟨hq,hr,hv,hz,hw,hu,fun i ↦ Fin.elim0 i⟩)
  refine ⟨D,isLimitOrdinal_omega.union_mem_cumulativeHierarchy hC hFinite,?_⟩
  exact (atom_eval ψ y s X N b a H d D).mpr
    ⟨q,hMem 0,r,hMem 1,v,hMem 2,z,hMem 3,w,hMem 4,u,hMem 5,
      rfl,rfl,rfl,rfl,rfl,rfl,hMono D hCD⟩

private theorem binder_complete (hP : IsInternalSetEnumeratorProduction k E φ) (all : Bool)
    {s X N b a H d : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ internalSetTerms X N ^ k) (ha : a ∈ cumulativeHierarchy (ω : V))
    (hd : d ∈ (ω : V))
    (hw : ((H ‘ (kpair.π₂ (kpair.π₂ a))) ‘ (succ d)) ∈ cumulativeHierarchy (ω : V))
    (hBody : IsInternalSetFormula X (succ N) ((H ‘ (kpair.π₂ (kpair.π₂ a))) ‘ (succ d))) :
    binderResult all E s X N b a H d ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![binderResult all E s X N b a H d,s,X,N,b,a,H,d,C]
          (boundedInternalSetGuardedBinderStep all φ) := by
  let v := kpair.π₂ a
  let g := kpair.π₁ v
  let q := kpair.π₂ v
  let w := (H ‘ q) ‘ (succ d)
  let g₁ := kpair.π₂ g
  let g₂ := kpair.π₂ g₁
  let g₃ := kpair.π₂ g₂
  let g₄ := kpair.π₂ g₃
  let u := kpair.π₁ g₄
  have hUeq : u = kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂
      (kpair.π₁ (kpair.π₂ a)))))) := rfl
  let j := if all then internalSetOr g w else internalSetAnd g w
  have hv := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha
  have hg := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hv
  have hq := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hv
  have h₁ := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hg
  have h₂ := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy h₁
  have h₃ := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy h₂
  have h₄ := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy h₃
  have hu := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy h₄
  have hj : j ∈ cumulativeHierarchy (ω : V) := by
    cases all
    · exact binary_hf 4 hg hw
    · exact binary_hf 5 hg hw
  have hResult : binderResult all E s X N b a H d ∈ cumulativeHierarchy (ω : V) ∧
      ∃ A ∈ cumulativeHierarchy (ω : V),
        if u = internalSetFvar s then
          V ⊧/![binderResult all E s X N b a H d,X,N,b,w,A]
            (if all then boundedInternalSetEnumeratorBallWitness φ else φ)
        else True := by
    by_cases hHole : u = internalSetFvar s
    · cases all
      · simpa only [binderResult,← hUeq,if_pos hHole,Bool.false_eq_true,ite_false]
          using hP.complete hX hb hBody
      · simpa only [binderResult,← hUeq,if_pos hHole,ite_true]
          using internalSetEnumeratorBall_complete hP hX hb hBody
    · refine ⟨?_,∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,by simp only [if_neg hHole]⟩
      cases all
      · exact (show internalSetExs (internalSetAnd g w) ∈ cumulativeHierarchy (ω : V) from
          unary_hf 7 hj) |> fun h ↦ by simpa only [binderResult,← hUeq,if_neg hHole,ite_false,Bool.false_eq_true] using h
      · exact (show internalSetAll (internalSetOr g w) ∈ cumulativeHierarchy (ω : V) from
          unary_hf 6 hj) |> fun h ↦ by simpa only [binderResult,← hUeq,if_neg hHole,ite_true] using h
  obtain ⟨hOut,A,hA,hCall⟩ := hResult
  let a₀ : Fin 11 → V := ![v,g,q,succ d,w,g₁,g₂,g₃,g₄,u,j]
  let C := A ∪ quoteInternalFiniteSet a₀ Finset.univ
  have hAC : A ⊆ C := fun _ hx ↦ mem_union_iff.mpr (.inl hx)
  have hMem (i : Fin 11) : a₀ i ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  have hFinite : quoteInternalFiniteSet a₀ Finset.univ ∈ cumulativeHierarchy (ω : V) :=
    finite_hf a₀ (by
      simp only [a₀,Fin.forall_fin_succ]
      exact ⟨hv,hg,hq,mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hd),
        hw,h₁,h₂,h₃,h₄,hu,hj,fun i ↦ Fin.elim0 i⟩)
  refine ⟨hOut,C,isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA hFinite,?_⟩
  apply (binder_eval all φ _ s X N b a H d C).mpr
  refine ⟨v,hMem 0,g,hMem 1,q,hMem 2,succ d,hMem 3,w,hMem 4,
    g₁,hMem 5,g₂,hMem 6,g₃,hMem 7,g₄,hMem 8,u,hMem 9,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  by_cases hHole : u = internalSetFvar s
  · simp only [if_pos hHole] at hCall ⊢
    cases all
    · exact hP.mono hAC hCall
    · exact boundedInternalSetEnumeratorBallWitness_mono_support hP hAC hCall
  · simp only [if_neg hHole]
    refine ⟨j,hMem 10,rfl,?_⟩
    cases all <;> simp only [binderResult,← hUeq,if_neg hHole,ite_true,ite_false,Bool.false_eq_true]
    <;> rfl



private theorem complete_top (hP : IsInternalSetEnumeratorProduction k E φ)
    {y s X N b p H d C : V} (hp : p ∈ cumulativeHierarchy (ω : V))
    (hy : y ∈ cumulativeHierarchy (ω : V)) (hC : C ∈ cumulativeHierarchy (ω : V))
    (hBranch : currentBranch φ y s X N b p H d C) :
    y ∈ cumulativeHierarchy (ω : V) ∧ ∃ D ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y,s,X,N,b,p,H,d,D] (boundedInternalSetGuardedEliminationCurrentStepWitness φ) := by
  let a : Fin 2 → V := ![kpair.π₁ p,kpair.π₂ p]
  let D := C ∪ quoteInternalFiniteSet a Finset.univ
  have hCD : C ⊆ D := fun _ hx ↦ mem_union_iff.mpr (.inl hx)
  have hMem (i : Fin 2) : a i ∈ D :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  have hFinite : quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
    finite_hf a (by
      simp only [a,Fin.forall_fin_succ]
      exact ⟨IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hp,
        IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hp,fun i ↦ Fin.elim0 i⟩)
  exact ⟨hy,D,isLimitOrdinal_omega.union_mem_cumulativeHierarchy hC hFinite,
    (step_eval φ y s X N b p H d D).mpr ⟨hMem 0,hMem 1,branch_mono hP hCD hBranch⟩⟩

/-- Guarded actual-HF completeness uses the source code and actual read
values explicitly. Only a binder read needs output grammar, to invoke the
given enumerator. The full history, marker, and seed need not be HF. -/
theorem internalSetGuardedEliminationCurrentStep_complete_of_reads
    (hP : IsInternalSetEnumeratorProduction k E φ) {s X N b p H d : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula (insert s X) N p)
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hb : b ∈ internalSetTerms X N ^ k) (hbHF : b ∈ cumulativeHierarchy (ω : V))
    (hReadHF : ∀ q l, internalSetGuardedEliminationRead q l p d →
      (H ‘ q) ‘ l ∈ cumulativeHierarchy (ω : V))
    (hBody : (kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V)) →
      IsInternalSetFormula X (succ N)
        ((H ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))) ‘ (succ d))) :
    internalSetGuardedEliminationCurrentStep E s X N b p H d ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetGuardedEliminationCurrentStep E s X N b p H d,s,X,N,b,p,H,d,C]
          (boundedInternalSetGuardedEliminationCurrentStepWitness φ) := by
  rcases hp.cases with h | h | h | h | h | h | h | h
  · obtain ⟨r,z,u,rfl,_hr,hz,hu⟩ := h
    have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hpHF
    have hrHF : r ∈ cumulativeHierarchy (ω : V) := by
      simpa only [internalSetRel,kpair.π₁_kpair,kpair.π₂_kpair] using
        IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy
          (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha)
    obtain ⟨hy,C,hC,hCall⟩ := internalSetEnumeratorAtom_complete_of_mapHF hP hX hrHF hz hu hb hbHF
    obtain ⟨D,hD,hLeaf⟩ := atom_complete ha hC (fun D hCD ↦ by
      simpa only [internalSetRel,kpair.π₁_kpair,kpair.π₂_kpair] using
        boundedInternalSetEnumeratorAtomWitness_mono_support hP hCD hCall)
    have hBranch : currentBranch φ (internalSetEnumeratorAtom E s X N r z u b)
        s X N b (internalSetRel r z u) H d D := by
      simpa [currentBranch,internalSetRel] using hLeaf
    simpa [internalSetGuardedEliminationCurrentStep,internalSetRel] using
      complete_top hP hpHF hy hD hBranch
  · obtain ⟨r,z,u,rfl,_hr,hz,hu⟩ := h
    have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hpHF
    have hrHF : r ∈ cumulativeHierarchy (ω : V) := by
      simpa only [internalSetNRel,kpair.π₁_kpair,kpair.π₂_kpair] using
        IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy
          (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha)
    obtain ⟨hy,C,hC,hCall⟩ := internalSetEnumeratorNAtom_complete_of_mapHF hP hX hrHF hz hu hb hbHF
    obtain ⟨D,hD,hLeaf⟩ := atom_complete ha hC (fun D hCD ↦ by
      simpa only [internalSetNRel,kpair.π₁_kpair,kpair.π₂_kpair] using
        boundedInternalSetEnumeratorNAtomWitness_mono_support hP hCD hCall)
    have hBranch : currentBranch φ (internalSetEnumeratorNAtom E s X N r z u b)
        s X N b (internalSetNRel r z u) H d D := by
      simpa [currentBranch,internalSetNRel] using hLeaf
    simpa [internalSetGuardedEliminationCurrentStep,internalSetNRel] using
      complete_top hP hpHF hy hD hBranch
  · subst p
    have hBranch : currentBranch φ internalSetVerum s X N b internalSetVerum H d ∅ := by
      simp [currentBranch,internalSetVerum]
    simpa [internalSetGuardedEliminationCurrentStep,internalSetVerum] using
      complete_top hP hpHF internalSetVerum_mem_cumulativeHierarchy_omega
        isLimitOrdinal_omega.empty_mem_cumulativeHierarchy hBranch
  · subst p
    have hBranch : currentBranch φ internalSetFalsum s X N b internalSetFalsum H d ∅ := by
      simp [currentBranch,internalSetFalsum]
    simpa [internalSetGuardedEliminationCurrentStep,internalSetFalsum] using
      complete_top hP hpHF internalSetFalsum_mem_cumulativeHierarchy_omega
        isLimitOrdinal_omega.empty_mem_cumulativeHierarchy hBranch
  · obtain ⟨a,c,rfl,_ha,_hc⟩ := h
    have hLeft := hReadHF a d (by simp [internalSetGuardedEliminationRead,internalSetAnd])
    have hRight := hReadHF c d (by simp [internalSetGuardedEliminationRead,internalSetAnd])
    have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hpHF
    have hA := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ha
    have hB := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha
    simp only [internalSetAnd,kpair.π₁_kpair,kpair.π₂_kpair] at hA hB
    let v : Fin 4 → V := ![a,c,(H ‘ a) ‘ d,(H ‘ c) ‘ d]
    let C := quoteInternalFiniteSet v Finset.univ
    have hMem (i : Fin 4) : v i ∈ C :=
      mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
    have hC : C ∈ cumulativeHierarchy (ω : V) := finite_hf v (by
      simp only [v,Fin.forall_fin_succ]
      exact ⟨hA,hB,hLeft,hRight,fun i ↦ Fin.elim0 i⟩)
    have hLeaf : V ⊧/![internalSetAnd ((H ‘ a) ‘ d) ((H ‘ c) ‘ d),⟨a,c⟩ₖ,H,d,C]
        (boundedInternalSetSubstBinaryStep 4) :=
      (eval_boundedInternalSetSubstBinaryStep_iff 4 _).mpr
        ⟨by simpa using hMem 0,by simpa using hMem 1,by simpa using hMem 2,
          by simpa using hMem 3,by simp [internalSetAnd]⟩
    have hBranch : currentBranch φ (internalSetAnd ((H ‘ a) ‘ d) ((H ‘ c) ‘ d))
        s X N b (internalSetAnd a c) H d C := by
      simpa [currentBranch,internalSetAnd] using hLeaf
    simpa [internalSetGuardedEliminationCurrentStep,internalSetAnd] using
      complete_top hP hpHF (binary_hf 4 hLeft hRight) hC hBranch
  · obtain ⟨a,c,rfl,_ha,_hc⟩ := h
    have hLeft := hReadHF a d (by simp [internalSetGuardedEliminationRead,internalSetOr])
    have hRight := hReadHF c d (by simp [internalSetGuardedEliminationRead,internalSetOr])
    have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hpHF
    have hA := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ha
    have hB := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha
    simp only [internalSetOr,kpair.π₁_kpair,kpair.π₂_kpair] at hA hB
    let v : Fin 4 → V := ![a,c,(H ‘ a) ‘ d,(H ‘ c) ‘ d]
    let C := quoteInternalFiniteSet v Finset.univ
    have hMem (i : Fin 4) : v i ∈ C :=
      mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
    have hC : C ∈ cumulativeHierarchy (ω : V) := finite_hf v (by
      simp only [v,Fin.forall_fin_succ]
      exact ⟨hA,hB,hLeft,hRight,fun i ↦ Fin.elim0 i⟩)
    have hLeaf : V ⊧/![internalSetOr ((H ‘ a) ‘ d) ((H ‘ c) ‘ d),⟨a,c⟩ₖ,H,d,C]
        (boundedInternalSetSubstBinaryStep 5) :=
      (eval_boundedInternalSetSubstBinaryStep_iff 5 _).mpr
        ⟨by simpa using hMem 0,by simpa using hMem 1,by simpa using hMem 2,
          by simpa using hMem 3,by simp [internalSetOr]⟩
    have hBranch : currentBranch φ (internalSetOr ((H ‘ a) ‘ d) ((H ‘ c) ‘ d))
        s X N b (internalSetOr a c) H d C := by
      simpa [currentBranch,internalSetOr] using hLeaf
    simpa [internalSetGuardedEliminationCurrentStep,internalSetOr] using
      complete_top hP hpHF (binary_hf 5 hLeft hRight) hC hBranch
  · obtain ⟨u,a,rfl,_hu,_ha⟩ := h
    have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hpHF
    have hw := hReadHF a (succ d) (by
      simp [internalSetGuardedEliminationRead,internalSetMembershipBall,internalSetAll,internalSetOr])
    have hBody' := hBody (by simp [internalSetMembershipBall,internalSetAll])
    obtain ⟨hy,C,hC,hLeaf⟩ := binder_complete hP true hX hb ha hd
      (by simpa [internalSetMembershipBall,internalSetAll,internalSetOr] using hw) hBody'
    have hBranch : currentBranch φ
        (binderResult true E s X N b (kpair.π₂ (internalSetMembershipBall u a)) H d)
        s X N b (internalSetMembershipBall u a) H d C := by
      simpa [currentBranch,internalSetMembershipBall,internalSetAll] using hLeaf
    simpa [internalSetGuardedEliminationCurrentStep,binderResult,internalSetMembershipBall,
      internalSetAll,internalSetOr] using complete_top hP hpHF hy hC hBranch
  · obtain ⟨u,a,rfl,_hu,_ha⟩ := h
    have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hpHF
    have hw := hReadHF a (succ d) (by
      simp [internalSetGuardedEliminationRead,internalSetMembershipBex,internalSetExs,internalSetAnd])
    have hBody' := hBody (by simp [internalSetMembershipBex,internalSetExs])
    obtain ⟨hy,C,hC,hLeaf⟩ := binder_complete hP false hX hb ha hd
      (by simpa [internalSetMembershipBex,internalSetExs,internalSetAnd] using hw) hBody'
    have hBranch : currentBranch φ
        (binderResult false E s X N b (kpair.π₂ (internalSetMembershipBex u a)) H d)
        s X N b (internalSetMembershipBex u a) H d C := by
      simpa [currentBranch,internalSetMembershipBex,internalSetExs] using hLeaf
    simpa [internalSetGuardedEliminationCurrentStep,binderResult,internalSetMembershipBex,
      internalSetExs,internalSetAnd] using complete_top hP hpHF hy hC hBranch


end LO.FirstOrder.SetTheory

