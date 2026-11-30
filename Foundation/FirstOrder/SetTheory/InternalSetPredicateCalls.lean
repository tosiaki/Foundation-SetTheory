module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionComposition
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionSemantics
public import Foundation.FirstOrder.SetTheory.InternalAssignmentQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Apply a native relation body to terms by simultaneous substitution, not
by evaluating a truth predicate. The only external bound is the number of arguments. -/
noncomputable def internalSetPredicateCall {r : ℕ} (X n p : V) (v : Fin r → V) : V :=
  internalSetSubst X n (quoteInternalAssignment (internalSetTerms X n) v) ∅ p

theorem IsInternalSetFormula.predicateCall {r : ℕ} {X n p : V} {v : Fin r → V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) (hn : n ∈ (ω : V))
    (hv : ∀ i, IsInternalSetTerm X n (v i)) :
    IsInternalSetFormula X n (internalSetPredicateCall X n p v) :=
  hp.subst hn (quoteInternalAssignment_valid v (fun i ↦ mem_internalSetTerms.mpr (hv i))).2
    (IsInternalAssignment.empty _).2

/-- The capture-avoidance square for an atomic predicate call. At any
native binder depth, rewriting the application is literally application
to the rewritten arguments, even when the body has nonstandard depth.
The lifted state's target context and the new tuple's context need not
be definitionally equal. -/
theorem internalSetSubstAt_predicateCall {r : ℕ} {X n p Z m b f k l : V} {v w : Fin r → V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) (hn : n ∈ (ω : V))
    (hk : k ∈ (ω : V)) (hM : internalSetSubstContextAt Z m b f k ∈ (ω : V))
    (hl : l ∈ (ω : V)) (hv : ∀ i, IsInternalSetTerm X n (v i))
    (hw : ∀ i, IsInternalSetTerm Z l (w i))
    (hb : internalSetSubstBoundAt Z m b f k ∈ internalSetTerms Z (internalSetSubstContextAt Z m b f k) ^ n)
    (hf : internalSetSubstFreeAt Z m b f k ∈ internalSetTerms Z (internalSetSubstContextAt Z m b f k) ^ X)
    (h : ∀ i, internalSetTermSubst (internalSetSubstBoundAt Z m b f k)
      (internalSetSubstFreeAt Z m b f k) (v i) = w i) :
    internalSetSubstAt Z m b f k (internalSetPredicateCall X n p v) =
      internalSetPredicateCall Z l p w := by
  have hV i := mem_internalSetTerms.mpr (hv i)
  have hW i := mem_internalSetTerms.mpr (hw i)
  unfold internalSetPredicateCall internalSetSubst
  apply internalSetSubstAt_comp (D₁ := (∅ : V)) (D₂ := X) (D₃ := (∅ : V)) hp zero_mem_ω hk zero_mem_ω
  simp only [internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero]
  refine ⟨hn,hM,hl,(quoteInternalAssignment_valid v hV).2,(IsInternalAssignment.empty _).2,
    hb,hf,(quoteInternalAssignment_valid w hW).2,(IsInternalAssignment.empty _).2,
    subset_refl _,subset_refl _,subset_refl _,?_,fun _ hx ↦ (not_mem_empty hx).elim⟩
  intro j hj
  obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin r j).mp hj
  exact (congrArg _ (quoteInternalAssignment_value v hV i)).trans
    ((h i).trans (quoteInternalAssignment_value w hW i).symm)

end LO.FirstOrder.SetTheory
