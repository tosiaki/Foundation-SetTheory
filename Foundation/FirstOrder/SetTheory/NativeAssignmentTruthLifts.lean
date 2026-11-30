module

public import Foundation.FirstOrder.SetTheory.AssignmentPrependBounded
public import Foundation.FirstOrder.SetTheory.GodelBoundedSeparation
public import Foundation.FirstOrder.SetTheory.GodelFiniteSupport
public import Foundation.FirstOrder.SetTheory.InternalFiniteAssignments
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The child graph and quantified value are the first two coordinates;
the remaining coordinates retain the parent assignment and all bounds. -/
def boundedAssignmentTruthPrependBody : Semisentence ℒₛₑₜ 8 :=
  boundedAssignmentPrependWitness.subst ![#0,#3,#4,#1,#2,#5] ⋏
    .rel Language.Set.Rel.mem ![#0,#7]

private theorem assignmentTruthPrependBody_bounded :
    IsMembershipBounded boundedAssignmentTruthPrependBody :=
  .and (boundedAssignmentPrependWitness_membershipBounded.subst _) (.rel _ _)

/-- A universally quantified truth-slice lift on native assignment graphs.
Arguments are v,A,n,N,T,S. The successor N and the common assignment
carrier T are explicit bounds, not unbounded graph-function calls. -/
def boundedAssignmentAllLift : Semisentence ℒₛₑₜ 6 :=
  boundedFunctionGraph #0 #2 #1 ⋏
    membershipBall #1 (membershipBex #5 boundedAssignmentTruthPrependBody)

/-- The existential dual uses exactly the same bounded prepend matrix
and the same named native graph carrier. -/
def boundedAssignmentExsLift : Semisentence ℒₛₑₜ 6 :=
  boundedFunctionGraph #0 #2 #1 ⋏
    membershipBex #1 (membershipBex #5 boundedAssignmentTruthPrependBody)

theorem boundedAssignmentAllLift_membershipBounded :
    IsMembershipBounded boundedAssignmentAllLift :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.ball #1 (.bex #5 assignmentTruthPrependBody_bounded))

theorem boundedAssignmentExsLift_membershipBounded :
    IsMembershipBounded boundedAssignmentExsLift :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.bex #1 (.bex #5 assignmentTruthPrependBody_bounded))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

private theorem assignmentTruthPrependBody_eval (e : Fin 8 → V) :
    V ⊧/e boundedAssignmentTruthPrependBody ↔
      (e 5 = succ (e 4) ∧
        e 0 = assignmentPrepend (e 3) (e 4) (e 1) (e 2)) ∧ e 0 ∈ e 7 := by
  have hPrepend : V ⊧/e
      (boundedAssignmentPrependWitness.subst ![#0,#3,#4,#1,#2,#5]) ↔
      e 5 = succ (e 4) ∧
        e 0 = assignmentPrepend (e 3) (e 4) (e 1) (e 2) := by
    rw [Semiformula.eval_substs]
    exact eval_boundedAssignmentPrependWitness_iff _
  simp only [boundedAssignmentTruthPrependBody,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,hPrepend,Semiformula.eval_rel₂,Semiterm.val_bvar]
  rfl

private theorem allLift_raw (e : Fin 6 → V) :
    V ⊧/e boundedAssignmentAllLift ↔
      e 0 ∈ (e 1) ^ (e 2) ∧
        ∀ a ∈ e 1, ∃ w ∈ e 4,
          (e 3 = succ (e 2) ∧ w = assignmentPrepend (e 1) (e 2) a (e 0)) ∧
            w ∈ e 5 := by
  simp only [boundedAssignmentAllLift,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,eval_boundedFunctionGraph_iff,Semiterm.val_bvar,
    eval_membershipBall,eval_membershipBex,assignmentTruthPrependBody_eval]
  rfl

private theorem exsLift_raw (e : Fin 6 → V) :
    V ⊧/e boundedAssignmentExsLift ↔
      e 0 ∈ (e 1) ^ (e 2) ∧
        ∃ a ∈ e 1, ∃ w ∈ e 4,
          (e 3 = succ (e 2) ∧ w = assignmentPrepend (e 1) (e 2) a (e 0)) ∧
            w ∈ e 5 := by
  simp only [boundedAssignmentExsLift,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,eval_boundedFunctionGraph_iff,Semiterm.val_bvar,
    eval_membershipBex,assignmentTruthPrependBody_eval]
  rfl

/-- Exact universal lifting, including the vacuous empty-carrier case.
The child slice is arbitrary; it need not belong to an ambient carrier
or be a subset of the common native assignment set. -/
theorem eval_boundedAssignmentAllLift_iff {n : V} (hn : n ∈ (ω : V))
    (v A S : V) :
    V ⊧/![v,A,n,succ n,internalFiniteAssignments A,S] boundedAssignmentAllLift ↔
      IsInternalAssignment A n v ∧
        ∀ a ∈ A, assignmentPrepend A n a v ∈ S := by
  rw [allLift_raw]
  change (v ∈ A ^ n ∧ ∀ a ∈ A, ∃ w ∈ internalFiniteAssignments A,
    (succ n = succ n ∧ w = assignmentPrepend A n a v) ∧ w ∈ S) ↔ _
  constructor
  · rintro ⟨hv,hAll⟩
    refine ⟨⟨hn,hv⟩,?_⟩
    intro a ha
    obtain ⟨w,_hw,⟨_hN,rfl⟩,hS⟩ := hAll a ha
    exact hS
  · rintro ⟨hv,hAll⟩
    refine ⟨hv.2,?_⟩
    intro a ha
    exact ⟨assignmentPrepend A n a v,(hv.prepend ha).mem_internalFiniteAssignments,
      ⟨rfl,rfl⟩,hAll a ha⟩

theorem eval_boundedAssignmentExsLift_iff {n : V} (hn : n ∈ (ω : V))
    (v A S : V) :
    V ⊧/![v,A,n,succ n,internalFiniteAssignments A,S] boundedAssignmentExsLift ↔
      IsInternalAssignment A n v ∧
        ∃ a ∈ A, assignmentPrepend A n a v ∈ S := by
  rw [exsLift_raw]
  change (v ∈ A ^ n ∧ ∃ a ∈ A, ∃ w ∈ internalFiniteAssignments A,
    (succ n = succ n ∧ w = assignmentPrepend A n a v) ∧ w ∈ S) ↔ _
  constructor
  · rintro ⟨hv,a,ha,w,_hw,⟨_hN,rfl⟩,hS⟩
    exact ⟨⟨hn,hv⟩,a,ha,hS⟩
  · rintro ⟨hv,a,ha,hS⟩
    exact ⟨hv.2,a,ha,assignmentPrepend A n a v,
      (hv.prepend ha).mem_internalFiniteAssignments,⟨rfl,rfl⟩,hS⟩

namespace IsClosedUnderGodelOperations

/-- Bounded quantifier lifting stays in the same operation-closed class.
In the application U is the class generated from a transitive M: the
child slice need only be generated, not already an element of M.
Neither definability nor transitivity of U is required. -/
theorem exists_assignment_all_lift {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) {A n S : V}
    (hn : n ∈ (ω : V)) (hA : U A) (hT : U (internalFiniteAssignments A))
    (hN : U n) (hS : U S) :
    ∃ Y : V, U Y ∧ ∀ v : V, v ∈ Y ↔
      IsInternalAssignment A n v ∧
        ∀ a ∈ A, assignmentPrepend A n a v ∈ S := by
  have hSucc : U (succ n) := hU.insert hN hN
  let e : Fin 5 → V := ![A,n,succ n,internalFiniteAssignments A,S]
  have he : ∀ i, U (e i) := by
    intro i
    fin_cases i
    · exact hA
    · exact hN
    · exact hSucc
    · exact hT
    · exact hS
  obtain ⟨Y,hY,hMem⟩ := hU.exists_bounded_separation boundedAssignmentAllLift
    boundedAssignmentAllLift_membershipBounded hT e he
  refine ⟨Y,hY,?_⟩
  intro v
  rw [hMem]
  have hEval : V ⊧/(v :> e) boundedAssignmentAllLift ↔
      IsInternalAssignment A n v ∧
        ∀ a ∈ A, assignmentPrepend A n a v ∈ S :=
    eval_boundedAssignmentAllLift_iff hn v A S
  rw [hEval]
  exact ⟨And.right,fun h ↦ ⟨h.1.mem_internalFiniteAssignments,h⟩⟩

theorem exists_assignment_exs_lift {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) {A n S : V}
    (hn : n ∈ (ω : V)) (hA : U A) (hT : U (internalFiniteAssignments A))
    (hN : U n) (hS : U S) :
    ∃ Y : V, U Y ∧ ∀ v : V, v ∈ Y ↔
      IsInternalAssignment A n v ∧
        ∃ a ∈ A, assignmentPrepend A n a v ∈ S := by
  have hSucc : U (succ n) := hU.insert hN hN
  let e : Fin 5 → V := ![A,n,succ n,internalFiniteAssignments A,S]
  have he : ∀ i, U (e i) := by
    intro i
    fin_cases i
    · exact hA
    · exact hN
    · exact hSucc
    · exact hT
    · exact hS
  obtain ⟨Y,hY,hMem⟩ := hU.exists_bounded_separation boundedAssignmentExsLift
    boundedAssignmentExsLift_membershipBounded hT e he
  refine ⟨Y,hY,?_⟩
  intro v
  rw [hMem]
  have hEval : V ⊧/(v :> e) boundedAssignmentExsLift ↔
      IsInternalAssignment A n v ∧
        ∃ a ∈ A, assignmentPrepend A n a v ∈ S :=
    eval_boundedAssignmentExsLift_iff hn v A S
  rw [hEval]
  exact ⟨And.right,fun h ↦ ⟨h.1.mem_internalFiniteAssignments,h⟩⟩

end IsClosedUnderGodelOperations
end LO.FirstOrder.SetTheory
