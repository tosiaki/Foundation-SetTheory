module

public import Foundation.FirstOrder.SetTheory.GodelExpression
public import Foundation.FirstOrder.SetTheory.FiniteAssignmentCapture
public import Foundation.FirstOrder.SetTheory.InternalSetHFEncoding

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

namespace IsClosedUnderGodelOperations

omit [V ⊧ₘ* 𝗭𝗙] in
theorem singleton {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {x : V} (hx : U x) : U ({x} : V) :=
  hU.doubleton hx hx

omit [V ⊧ₘ* 𝗭𝗙] in
theorem binaryUnion {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {x y : V} (hx : U x) (hy : U y) : U (x ∪ y) :=
  hU.sUnion (hU.doubleton hx hy)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem insert {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {x s : V} (hx : U x) (hs : U s) : U (SetTheory.insert x s) :=
  hU.binaryUnion (hU.singleton hx) hs

omit [V ⊧ₘ* 𝗭𝗙] in
theorem kpair {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {x y : V} (hx : U x) (hy : U y) : U (⟨x,y⟩ₖ : V) := by
  simpa only [SetTheory.kpair,pair_eq_doubleton] using
    hU.doubleton (hU.singleton hx) (hU.doubleton hx hy)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem empty_of_nonempty {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    (hne : ∃ x, U x) : U (∅ : V) := by
  obtain ⟨x,hx⟩ := hne
  have hDiff : x \ x = (∅ : V) := by ext z; simp
  exact hDiff ▸ hU.diff hx hx

/-- Definable operation-closed classes contain each internally finite
set of their members. The finiteness and induction are native to the
ambient ZF model, not external finite enumeration or object-level choice. -/
theorem finite_set {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    (hDef : ℒₛₑₜ-predicate[V] U) (hEmpty : U (∅ : V))
    {s : V} (hs : IsFinite s) (hMembers : ∀ x ∈ s, U x) : U s := by
  letI := hDef
  have h := finiteSet_induction
    (P := fun s : V ↦ (∀ x ∈ s, U x) → U s) (by definability)
    (fun _ ↦ hEmpty) (by
      intro x s ih hEach
      exact hU.insert (hEach x (mem_insert.mpr (Or.inl rfl)))
        (ih (fun y hy ↦ hEach y (mem_insert.mpr (Or.inr hy))))) hs
  exact h hMembers

/-- Every internally finite subset of a set closed under the operations
is an actual member of that set, not merely a member of a further hull. -/
theorem finite_subset_mem {M s : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hs : IsFinite s) (hSub : s ⊆ M) : s ∈ M :=
  hM.finite_set (by definability) hEmpty hs hSub

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Native induction puts every internal natural number in a definable
closed class containing the empty set. -/
theorem naturals {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    (hDef : ℒₛₑₜ-predicate[V] U) (hEmpty : U (∅ : V)) :
    ∀ n ∈ (ω : V), U n := by
  apply naturalNumber_induction (P := U) hDef
  · simpa only [zero_def] using hEmpty
  · intro n _hn ih
    exact hU.insert ih ih

omit [V ⊧ₘ* 𝗭𝗙] in
theorem naturals_subset {M : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) : (ω : V) ⊆ M :=
  hM.naturals (by definability) hEmpty

/-- Each native hereditarily finite set belongs to the closed class.
The whole collection V_omega need not itself belong to the class. -/
theorem hereditarilyFinite {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) (hDef : ℒₛₑₜ-predicate[V] U)
    (hEmpty : U (∅ : V)) : ∀ p ∈ cumulativeHierarchy (ω : V), U p := by
  letI := hDef
  apply membership_induction_on_class
    (fun p ↦ p ∈ cumulativeHierarchy (ω : V)) U
    (by definability) hDef
    (fun p hp q hq ↦
      isLimitOrdinal_omega.transitive_cumulativeHierarchy.transitive p hp q hq)
  intro p hp ih
  exact hU.finite_set hDef hEmpty (isFinite_of_mem_cumulativeHierarchy_omega hp) ih

theorem hf_subset {M : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) : cumulativeHierarchy (ω : V) ⊆ M :=
  hM.hereditarilyFinite (by definability) hEmpty

end IsClosedUnderGodelOperations

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A function graph is finite whenever its domain is finite. Its values
need not be finite, and no choice of enumerations of those values is used. -/
theorem IsFunction.finite_of_finite_domain {f : V} [IsFunction f]
    (hFin : IsFinite (domain f)) : IsFinite f := by
  obtain ⟨n,hn,he⟩ := hFin
  exact ⟨n,hn,(graph_cardEQ_domain_of_mem_function (IsFunction.mem_function f)).trans he⟩

/-- An assignment graph with internally finite domain is internally finite,
even when its values are infinite sets. -/
theorem IsInternalAssignment.finite_graph {A n v : V}
    (hv : IsInternalAssignment A n v) : IsFinite v :=
  IsFinite.of_subset
    (subset_prod_of_mem_function (mem_function_range_of_mem_function hv.2))
    ((IsFinite.of_mem_ω hv.1).prod hv.finite_range)

/-- Native finite assignment graphs of values in an operation-closed set
are members of it. This does not require M to satisfy ZF, nor even that M
be transitive. The premise concerns only the ambient ZF model. -/
theorem IsClosedUnderGodelOperations.assignment_mem {M A n v : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hv : IsInternalAssignment A n v)
    (hA : A ⊆ M) : v ∈ M := by
  apply hM.finite_subset_mem hEmpty hv.finite_graph
  intro p hp
  obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hv.2 p hp)
  exact hM.kpair
    (hM.naturals_subset hEmpty i (IsOrdinal.ω.transitive _ hv.1 _ hi)) (hA a ha)

end LO.FirstOrder.SetTheory

