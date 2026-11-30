module

public import Foundation.FirstOrder.SetTheory.InternalSetNativeTermMaps
public import Foundation.FirstOrder.SetTheory.InternalSetClosedGraphCallSemantics
public import Foundation.FirstOrder.SetTheory.BoundedSetEvaluation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Instantiate a fixed bounded formula by arbitrary native terms. Only
the template is external; the target arity and all terms remain native. -/
noncomputable def internalSetBoundedInstantiateFormula {k : ℕ}
    (X n : V) (φ : Semisentence ℒₛₑₜ k) (t : Fin k → V) : V :=
  internalSetSubst X n (quoteInternalAssignment (internalSetTerms X n) t)
    (∅ : V) (SetSyntaxQuotation.quoteSetSemisentence φ)

theorem internalSetBoundedInstantiateFormula_bounded {k : ℕ}
    {X n : V} {φ : Semisentence ℒₛₑₜ k} (hφ : IsMembershipBounded φ)
    {t : Fin k → V} (hn : n ∈ (ω : V)) (ht : ∀ i, IsInternalSetTerm X n (t i)) :
    IsInternalBoundedFormula X n (internalSetBoundedInstantiateFormula X n φ t) :=
  (isInternalBoundedFormula_quoteSetSemisentence hφ (∅ : V)).subst hn
    (quoteInternalAssignment_valid t (fun i ↦ mem_internalSetTerms.mpr (ht i))).2
    (IsInternalAssignment.empty (internalSetTerms X n)).2

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetSubstitutionValues_quoteTerms {k : ℕ} {A X n ε v : V}
    {t : Fin k → V} (ht : ∀ i, IsInternalSetTerm X n (t i))
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    internalSetSubstitutionValues A ε v (quoteInternalAssignment (internalSetTerms X n) t) =
      quoteInternalAssignment A (fun i ↦ internalSetTermValue ε v (t i)) := by
  have hb := (quoteInternalAssignment_valid t
    (fun i ↦ mem_internalSetTerms.mpr (ht i))).2
  have he : ∀ i, internalSetTermValue ε v (t i) ∈ A := fun i ↦ (ht i).value_mem hε hv
  apply (internalSetSubstitutionValues_assignment (ofNat_mem_ω k) hb hε hv).ext_fin
    (quoteInternalAssignment_valid _ he)
  intro i
  rw [internalSetSubstitutionValues_value hb hε hv
    ((mem_natCast_iff_exists_fin k _).mpr ⟨i,rfl⟩),
    quoteInternalAssignment_value_fin t (fun i ↦ mem_internalSetTerms.mpr (ht i)) i,
    quoteInternalAssignment_value_fin _ he i]

/-- Exact evaluation of a fixed template in any set carrier, including
the empty carrier when the assignment premises can be met. -/
theorem internalSetEval_boundedInstantiateFormula_set {k : ℕ}
    {A X n ε v : V} {φ : Semisentence ℒₛₑₜ k} (hφ : IsMembershipBounded φ)
    {t : Fin k → V} (ht : ∀ i, IsInternalSetTerm X n (t i))
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    InternalSetEval A X ε v (internalSetBoundedInstantiateFormula X n φ t) ↔
      evalInSet A (fun i ↦ internalSetTermValue ε v (t i)) Empty.elim φ := by
  have hb := (quoteInternalAssignment_valid t
    (fun i ↦ mem_internalSetTerms.mpr (ht i))).2
  have hf := (IsInternalAssignment.empty (internalSetTerms X n)).2
  have hp := (isInternalBoundedFormula_quoteSetSemisentence hφ (∅ : V)).formula
  rw [internalSetBoundedInstantiateFormula,internalSetEval_subst hp hv.1 hb hf hε hv,
    internalSetSubstitutionValues_empty,internalSetSubstitutionValues_quoteTerms ht hε hv]
  exact internalSetEval_quoteSetSemisentence_iff A φ _ (fun i ↦ (ht i).value_mem hε hv)

/-- A bounded fixed template instantiated at arbitrary native terms has
its ambient meaning over a transitive set. No ambient truth predicate for
arbitrary native formulas is asserted. -/
theorem internalSetEval_boundedInstantiateFormula {k : ℕ}
    {A X n ε v : V} (hA : IsTransitive A)
    {φ : Semisentence ℒₛₑₜ k} (hφ : IsMembershipBounded φ)
    {t : Fin k → V} (ht : ∀ i, IsInternalSetTerm X n (t i))
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    InternalSetEval A X ε v (internalSetBoundedInstantiateFormula X n φ t) ↔
      Semiformula.Evalm V (fun i ↦ internalSetTermValue ε v (t i)) Empty.elim φ :=
  (internalSetEval_boundedInstantiateFormula_set hφ ht hε hv).trans
    (hφ.evalInSet_iff (fun a ha b hb ↦ hA.transitive a ha b hb) _ Empty.elim
      (fun i ↦ (ht i).value_mem hε hv) (fun i ↦ Empty.elim i))

end LO.FirstOrder.SetTheory
