module

public import Foundation.FirstOrder.SetTheory.ConstructibleFiniteStages
public import Foundation.FirstOrder.SetTheory.ConstructibleLimitOperations
public import Foundation.FirstOrder.SetTheory.BoundedSetNaturals
public import Foundation.FirstOrder.SetTheory.BoundedSetFunctions
public import Foundation.FirstOrder.SetTheory.LevyUniformClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
universe v
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every internally finite subset of a transitive carrier is definable
over it with native finite parameters. The carrier need not be finite;
no external enumeration of the subset or its native arity is used. -/
theorem IsFinite.mem_definablePowerSet_of_subset {A B : V}
    (hFin : IsFinite B) (hA : IsTransitive A) (hBA : B ⊆ A) :
    B ∈ definablePowerSet A := by
  have hClosed := internallyGodelGenerated_closed A
  have hDef : ℒₛₑₜ-predicate[V] (IsInternalGodelGenerated A) :=
    Language.DefinableRel.comp (P := IsInternalGodelGenerated)
      (Language.DefinableFunction.const A) (Language.DefinableFunction.projection 0)
  have hEmpty := hClosed.empty_of_nonempty ⟨A,internallyGodelGenerated_self A⟩
  have hGen : IsInternalGodelGenerated A B :=
    hClosed.finite_set hDef hEmpty hFin
      (fun x hx ↦ internallyGodelGenerated_of_mem (hBA x hx))
  exact hGen.mem_definablePowerSet hA hBA

/-- One Def successor contains every native finite subset of the earlier
stage, uniformly even for internally nonstandard finite cardinalities. -/
theorem IsFinite.mem_constructibleHierarchy_succ_of_subset {α B : V}
    (hFin : IsFinite B) (hα : IsOrdinal α) (hBA : B ⊆ constructibleHierarchy α) :
    B ∈ constructibleHierarchy (succ α) := by
  rw [constructibleHierarchy_succ hα]
  exact hFin.mem_definablePowerSet_of_subset (constructibleHierarchy_isTransitive hα) hBA

/-- The bound is three externally fixed successor stages, independent
of the native finite domain. Coordinates may be arbitrary infinite sets. -/
theorem IsInternalAssignment.mem_constructibleHierarchy_advance_three {α A n t : V}
    (ht : IsInternalAssignment A n t) (hα : IsOrdinal α)
    (hω : (ω : V) ⊆ constructibleHierarchy α) (hA : A ⊆ constructibleHierarchy α) :
    t ∈ constructibleHierarchy (constructibleStageAdvance α 3) := by
  have hRows : t ⊆ constructibleHierarchy (constructibleStageAdvance α 2) := by
    intro p hp
    obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function ht.2 p hp)
    exact kpair_mem_constructibleHierarchy_advance_two hα
      (hω i (IsOrdinal.ω.transitive n ht.1 i hi)) (hA a ha)
  exact ht.finite_graph.mem_constructibleHierarchy_succ_of_subset
    (constructibleStageAdvance_isOrdinal hα 2) hRows

/-- Native finite assignment membership uses one natural-domain witness
and a literal bounded function graph. It does not name the whole omega set. -/
def nativeFiniteAssignmentFormula : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ (boundedNaturalGraph #0 ⋏ boundedFunctionGraph #1 #0 #2)

theorem nativeFiniteAssignmentFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 nativeFiniteAssignmentFormula :=
  (IsLevyFormula.of_bounded 𝚷 (.and (boundedNaturalGraph_membershipBounded _)
    (boundedFunctionGraph_membershipBounded _ _ _))).sigma

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_nativeFiniteAssignmentFormula (e : Fin 2 → V) :
    V ⊧/e nativeFiniteAssignmentFormula ↔ e 0 ∈ internalFiniteAssignments (e 1) := by
  rw [mem_internalFiniteAssignments_iff_exists]
  simp only [nativeFiniteAssignmentFormula,Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    eval_boundedNaturalGraph_iff,eval_boundedFunctionGraph_iff,Semiterm.val_bvar]
  rfl

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Exact local semantics only needs transitivity and membership of
each native natural. It does not need omega as a member, operation closure,
or any axioms holding inside the local carrier. -/
theorem evalInSet_nativeFiniteAssignmentFormula {M : V}
    (hTrans : IsTransitive M) (hω : (ω : V) ⊆ M)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim nativeFiniteAssignmentFormula ↔
      e 0 ∈ internalFiniteAssignments (e 1) := by
  have hBound : IsMembershipBounded
      (boundedNaturalGraph #0 ⋏ boundedFunctionGraph #1 #0 #2 : Semisentence ℒₛₑₜ 3) :=
    .and (boundedNaturalGraph_membershipBounded _) (boundedFunctionGraph_membershipBounded _ _ _)
  have hAt (n : V) (hn : n ∈ M) :
      evalInSet M (n :> e) Empty.elim
        (boundedNaturalGraph #0 ⋏ boundedFunctionGraph #1 #0 #2) ↔
      IsInternalAssignment (e 1) n (e 0) := by
    rw [hBound.evalInSet_iff (fun a ha b hb ↦ hTrans.transitive a ha b hb)
      (n :> e) Empty.elim (Fin.cases hn he) (fun i ↦ nomatch i)]
    simp only [LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
      eval_boundedNaturalGraph_iff,eval_boundedFunctionGraph_iff,Semiterm.val_bvar]
    rfl
  rw [nativeFiniteAssignmentFormula,evalInSet_exs_iff,mem_internalFiniteAssignments_iff_exists]
  exact ⟨fun ⟨n,hn,h⟩ ↦ ⟨n,(hAt n hn).mp h⟩,
    fun ⟨n,hn⟩ ↦ ⟨n,hω n hn.1,(hAt n (hω n hn.1)).mpr hn⟩⟩

/-- The whole native assignment carrier is admitted by one fixed
formula once its individual assignments lie in the transitive carrier.
No operation closure of that carrier is required. -/
theorem internalFiniteAssignments_mem_definablePowerSet_of_subset {M A : V}
    (hTrans : IsTransitive M) (hω : (ω : V) ⊆ M) (hA : A ∈ M)
    (hSub : internalFiniteAssignments A ⊆ M) :
    internalFiniteAssignments A ∈ definablePowerSet M := by
  apply mem_definablePowerSet_of_evalInSet nativeFiniteAssignmentFormula ![A]
    (by intro i; fin_cases i; exact hA) hSub
  intro t ht
  exact (evalInSet_nativeFiniteAssignmentFormula hTrans hω (t :> ![A])
    (Fin.cases ht (Fin.cases hA (fun i ↦ Fin.elim0 i)))).symm

/-- Uniform collection of all native finite assignments costs four
successor stages, not a number of stages depending on the native arity. -/
theorem internalFiniteAssignments_mem_constructibleHierarchy_advance_four {α A : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hA : A ⊆ constructibleHierarchy α)
    (hAM : A ∈ constructibleHierarchy (constructibleStageAdvance α 3)) :
    internalFiniteAssignments A ∈ constructibleHierarchy (constructibleStageAdvance α 4) := by
  change internalFiniteAssignments A ∈
    constructibleHierarchy (succ (constructibleStageAdvance α 3))
  rw [constructibleHierarchy_succ (constructibleStageAdvance_isOrdinal hα 3)]
  apply internalFiniteAssignments_mem_definablePowerSet_of_subset
    (constructibleHierarchy_isTransitive (constructibleStageAdvance_isOrdinal hα 3))
    (subset_trans hω (constructibleHierarchy_advance_mono hα (show 0 ≤ 3 by decide))) hAM
  intro t ht
  exact (mem_internalFiniteAssignments_iff.mp ht).mem_constructibleHierarchy_advance_three hα hω hA

theorem internalFiniteAssignments_constructibleHierarchy_mem_advance_four {α : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    internalFiniteAssignments (constructibleHierarchy α) ∈
      constructibleHierarchy (constructibleStageAdvance α 4) :=
  internalFiniteAssignments_mem_constructibleHierarchy_advance_four hα hω (subset_refl _)
    (constructibleHierarchy_advance_mono hα (show 1 ≤ 3 by decide) _
      (constructibleHierarchy_mem_succ hα))

end LO.FirstOrder.SetTheory
