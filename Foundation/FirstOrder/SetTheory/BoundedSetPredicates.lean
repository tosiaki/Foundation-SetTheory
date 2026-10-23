module

public import Foundation.FirstOrder.SetTheory.MembershipBounded

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The existing subset formula is genuinely membership-bounded. -/
theorem isSubsetOf_membershipBounded : IsMembershipBounded isSubsetOf := by
  exact .ball #0 (.rel Language.Set.Rel.mem ![#0, #2])

/-- Transitivity is expressed by two nested membership-bounded quantifiers. -/
theorem isTransitive_membershipBounded : IsMembershipBounded IsTransitive.dfn := by
  simpa [IsTransitive.dfn, isSubsetOf, membershipBall, Semiformula.ballMem] using
    (show IsMembershipBounded (membershipBall (#0 : Semiterm ℒₛₑₜ Empty 1)
      (membershipBall #0 (Semiformula.rel Language.Set.Rel.mem ![#0, #2]))) from
      .ball #0 (.ball #0 (.rel Language.Set.Rel.mem ![#0, #2])))

/-- The repository's ordinal formula is transitivity together with bounded
membership trichotomy; no unbounded well-foundedness assertion is added. -/
theorem isOrdinal_membershipBounded : IsMembershipBounded IsOrdinal.dfn := by
  apply IsMembershipBounded.and
  · simpa [IsTransitive.dfn, isSubsetOf, membershipBall, Semiformula.ballMem] using isTransitive_membershipBounded
  · exact .ball #0 (.ball #1 (.or (.rel Language.Set.Rel.mem ![#1, #0])
      (.or (.rel Language.Eq.eq ![#1, #0]) (.rel Language.Set.Rel.mem ![#0, #1]))))

/-- A bounded empty-set predicate. The old `isEmpty` uses an unbounded
universal quantifier and is only asserted semantically equivalent below. -/
def boundedIsEmpty : Semisentence ℒₛₑₜ 1 := membershipBall #0 ⊥

theorem boundedIsEmpty_membershipBounded : IsMembershipBounded boundedIsEmpty := .ball #0 .falsum

variable {V : Type*} [SetStructure V]

@[simp] theorem eval_boundedIsEmpty_iff (e : Fin 1 → V) :
    V ⊧/e boundedIsEmpty ↔ IsEmpty (e 0) := by
  simp [boundedIsEmpty, eval_membershipBall, IsEmpty]

/-- The bounded and old unbounded empty formulas agree in every membership
structure. This does not make the old formula syntactically bounded. -/
theorem eval_boundedIsEmpty_iff_isEmpty (e : Fin 1 → V) :
    V ⊧/e boundedIsEmpty ↔ V ⊧/e isEmpty := by
  simp [eval_boundedIsEmpty_iff, isEmpty, IsEmpty]

/-- Literal relative-evaluation absoluteness for the existing subset formula. -/
theorem eval_isSubsetOf_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 2 → U) :
    U ⊧/e isSubsetOf ↔ V ⊧/(fun i ↦ (e i).val) isSubsetOf :=
  isSubsetOf_membershipBounded.eval_subtype_iff hU e Empty.elim

theorem eval_boundedIsEmpty_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 1 → U) :
    U ⊧/e boundedIsEmpty ↔ V ⊧/(fun i ↦ (e i).val) boundedIsEmpty :=
  boundedIsEmpty_membershipBounded.eval_subtype_iff hU e Empty.elim

theorem eval_isTransitive_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 1 → U) :
    U ⊧/e IsTransitive.dfn ↔ V ⊧/(fun i ↦ (e i).val) IsTransitive.dfn :=
  isTransitive_membershipBounded.eval_subtype_iff hU e Empty.elim

theorem eval_isOrdinal_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 1 → U) :
    U ⊧/e IsOrdinal.dfn ↔ V ⊧/(fun i ↦ (e i).val) IsOrdinal.dfn :=
  isOrdinal_membershipBounded.eval_subtype_iff hU e Empty.elim

/-- These actual-predicate statements use inherited membership, with no
nonemptiness, ZF, definability, or internal-set assumption on the class. -/
theorem subset_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a b : U) :
    a ⊆ b ↔ a.val ⊆ b.val := by
  simpa [isSubsetOf, subset_def] using eval_isSubsetOf_subtype_iff hU ![a, b]

theorem isEmpty_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a : U) : IsEmpty a ↔ IsEmpty a.val := by
  simpa only [eval_boundedIsEmpty_iff, Matrix.cons_val_zero] using
    eval_boundedIsEmpty_subtype_iff hU ![a]

theorem isTransitive_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a : U) : IsTransitive a ↔ IsTransitive a.val := by
  simpa [IsTransitive.dfn, isTransitive_def, isSubsetOf, subset_def] using
    eval_isTransitive_subtype_iff hU ![a]

theorem isOrdinal_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a : U) : IsOrdinal a ↔ IsOrdinal a.val := by
  simpa [IsOrdinal.dfn, IsTransitive.dfn, isOrdinal_iff, isTransitive_def, isSubsetOf, subset_def] using
    eval_isOrdinal_subtype_iff hU ![a]

/-- The old unbounded empty formula is absolute by semantic equivalence
with the bounded predicate, not by a syntactic boundedness certificate. -/
theorem eval_isEmpty_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 1 → U) :
    U ⊧/e isEmpty ↔ V ⊧/(fun i ↦ (e i).val) isEmpty := by
  simpa [isEmpty, IsEmpty] using isEmpty_subtype_iff hU (e 0)

end LO.FirstOrder.SetTheory
