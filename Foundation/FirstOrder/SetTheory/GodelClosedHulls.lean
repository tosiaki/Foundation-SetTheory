module

public import Foundation.FirstOrder.SetTheory.InternalGodelGeneration
public import Foundation.FirstOrder.SetTheory.ContinuousTransitiveWitnessClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Choice-free closure under a set-indexed definable family of functions
on native finite assignments. The tuple lengths need not be standard. -/
theorem exists_cumulativeHierarchy_family_function_closed_limit
    (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F) (I X : V)
    {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ cumulativeHierarchy δ ∧
      ∀ i ∈ I, ∀ t ∈ internalFiniteAssignments (cumulativeHierarchy δ),
        F i t ∈ cumulativeHierarchy δ := by
  letI := hF
  obtain ⟨δ,hδ,hβδ,hX,hClosed⟩ := exists_cumulativeHierarchy_family_witness_closed_limit
    (fun i t w ↦ w = F i t) (by definability) I X hβ
  refine ⟨δ,hδ,hβδ,hX,?_⟩
  intro i hi t ht
  obtain ⟨w,hw,he⟩ := hClosed i hi t ht ⟨F i t,rfl⟩
  exact he ▸ hw

theorem exists_transitive_family_function_closed_hull
    (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F) (I X : V) :
    ∃ M : V, X ⊆ M ∧ IsTransitive M ∧
      ∀ i ∈ I, ∀ t ∈ internalFiniteAssignments M, F i t ∈ M := by
  obtain ⟨δ,hδ,_,hX,hClosed⟩ :=
    exists_cumulativeHierarchy_family_function_closed_limit F hF I X IsOrdinal.zero
  exact ⟨cumulativeHierarchy δ,hX,cumulativeHierarchy_isTransitive hδ.1,hClosed⟩

/-- A tagged family used only to construct a closure carrier. These tags
are not new expression constructors: (0,o) selects a binary operation and
(1,o) a unary one from the existing five-plus-five operation labels. -/
noncomputable def godelIndexedOperation (i t : V) : V := by
  classical
  exact if kpair.π₁ i = (0 : V) then
    internalGodelBinaryValue (kpair.π₂ i) (t ‘ (0 : V)) (t ‘ (1 : V))
  else internalGodelUnaryValue (kpair.π₂ i) (t ‘ (0 : V))

instance godelIndexedOperation.definable : ℒₛₑₜ-function₂[V] godelIndexedOperation := by
  have hd : ℒₛₑₜ-relation₃[V] (fun z i t ↦
      (kpair.π₁ i = (0 : V) ∧ z =
        internalGodelBinaryValue (kpair.π₂ i) (t ‘ (0 : V)) (t ‘ (1 : V))) ∨
      (kpair.π₁ i ≠ (0 : V) ∧ z =
        internalGodelUnaryValue (kpair.π₂ i) (t ‘ (0 : V)))) := by definability
  apply hd.of_iff
  intro v
  change v 0 = godelIndexedOperation (v 1) (v 2) ↔ _
  unfold godelIndexedOperation
  split_ifs <;> simp_all

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem closedHull_opcode (i : Fin 5) : ((i : ℕ) : V) ∈ (5 : V) :=
  (SetSyntaxQuotation.natCode_mem_iff i 5).mpr i.isLt

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem godel_closed_of_indexed_function_closed {M : V}
    (hClosed : ∀ i ∈ (2 : V) ×ˢ (5 : V),
      ∀ t ∈ internalFiniteAssignments M, godelIndexedOperation i t ∈ M) :
    IsClosedUnderGodelOperations (fun x ↦ x ∈ M) := by
  have hBinary {o a b : V} (ho : o ∈ (5 : V)) (ha : a ∈ M) (hb : b ∈ M) :
      internalGodelBinaryValue o a b ∈ M := by
    let e : Fin 2 → V := ![a,b]
    have he : ∀ i, e i ∈ M :=
      Fin.cases ha (Fin.cases hb (fun j ↦ Fin.elim0 j))
    let t := quoteInternalAssignment M e
    have ht : t ∈ internalFiniteAssignments M :=
      (quoteInternalAssignment_valid e he).mem_internalFiniteAssignments
    have hi : (⟨(0 : V),o⟩ₖ : V) ∈ (2 : V) ×ˢ (5 : V) :=
      kpair_mem_iff.mpr ⟨(SetSyntaxQuotation.natCode_mem_iff 0 2).mpr (by decide),ho⟩
    have h := hClosed _ hi t ht
    have hZero : t ‘ (0 : V) = a := quoteInternalAssignment_value e he 0
    have hOne : t ‘ (1 : V) = b := quoteInternalAssignment_value e he 1
    simpa only [godelIndexedOperation,kpair.π₁_kpair,kpair.π₂_kpair,if_pos rfl,hZero,hOne] using h
  have hUnary {o a : V} (ho : o ∈ (5 : V)) (ha : a ∈ M) :
      internalGodelUnaryValue o a ∈ M := by
    let e : Fin 1 → V := ![a]
    have he : ∀ i, e i ∈ M := Fin.cases ha (fun j ↦ Fin.elim0 j)
    let t := quoteInternalAssignment M e
    have ht : t ∈ internalFiniteAssignments M :=
      (quoteInternalAssignment_valid e he).mem_internalFiniteAssignments
    have hi : (⟨(1 : V),o⟩ₖ : V) ∈ (2 : V) ×ˢ (5 : V) :=
      kpair_mem_iff.mpr ⟨(SetSyntaxQuotation.natCode_mem_iff 1 2).mpr (by decide),ho⟩
    have h := hClosed _ hi t ht
    have hZero : t ‘ (0 : V) = a := quoteInternalAssignment_value e he 0
    simpa only [godelIndexedOperation,kpair.π₁_kpair,kpair.π₂_kpair,
      one_ne_zero,if_false,hZero] using h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b ha hb
    simpa only [internalGodelBinaryValue_zero] using hBinary (o := (0 : V)) (closedHull_opcode 0) ha hb
  · intro a b ha hb
    simpa only [internalGodelBinaryValue_one] using hBinary (o := (1 : V)) (closedHull_opcode 1) ha hb
  · intro a b ha hb
    simpa only [internalGodelBinaryValue_two] using hBinary (o := (2 : V)) (closedHull_opcode 2) ha hb
  · intro a b ha hb
    simpa only [internalGodelBinaryValue_three] using hBinary (o := (3 : V)) (closedHull_opcode 3) ha hb
  · intro a b ha hb
    simpa only [internalGodelBinaryValue_four] using hBinary (o := (4 : V)) (closedHull_opcode 4) ha hb
  · intro a ha
    simpa only [internalGodelUnaryValue_zero] using hUnary (o := (0 : V)) (closedHull_opcode 0) ha
  · intro a ha
    simpa only [internalGodelUnaryValue_one] using hUnary (o := (1 : V)) (closedHull_opcode 1) ha
  · intro a ha
    simpa only [internalGodelUnaryValue_two] using hUnary (o := (2 : V)) (closedHull_opcode 2) ha
  · intro a ha
    simpa only [internalGodelUnaryValue_three] using hUnary (o := (3 : V)) (closedHull_opcode 3) ha
  · intro a ha
    simpa only [internalGodelUnaryValue_four] using hUnary (o := (4 : V)) (closedHull_opcode 4) ha

/-- Arbitrarily late limit hierarchy stages closed under all ten Gödel
operations. This uses Collection/Replacement, not object-level Choice. -/
theorem exists_cumulativeHierarchy_godel_closed_limit (X : V)
    {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ cumulativeHierarchy δ ∧
      IsClosedUnderGodelOperations (fun x ↦ x ∈ cumulativeHierarchy δ) := by
  obtain ⟨δ,hδ,hβδ,hX,hClosed⟩ :=
    exists_cumulativeHierarchy_family_function_closed_limit
      godelIndexedOperation godelIndexedOperation.definable ((2 : V) ×ˢ (5 : V)) X hβ
  exact ⟨δ,hδ,hβδ,hX,godel_closed_of_indexed_function_closed hClosed⟩

theorem exists_transitive_godel_closed_hull (X : V) :
    ∃ M : V, X ⊆ M ∧ IsTransitive M ∧
      IsClosedUnderGodelOperations (fun x ↦ x ∈ M) := by
  obtain ⟨δ,hδ,_,hX,hClosed⟩ := exists_cumulativeHierarchy_godel_closed_limit X IsOrdinal.zero
  exact ⟨cumulativeHierarchy δ,hX,cumulativeHierarchy_isTransitive hδ.1,hClosed⟩

/-- Specializing native definable-class closure to an actual set removes
the need to supply a separate predicate-definability witness. -/
theorem IsInternalGodelExpression.eval_mem_closedSet {M n c : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hc : IsInternalGodelExpression n c) (env : V)
    (hValues : ∀ i ∈ n, env ‘ i ∈ M) : internalGodelEval env c ∈ M :=
  hc.eval_mem_definableClass (by definability) hM env hValues

end LO.FirstOrder.SetTheory
