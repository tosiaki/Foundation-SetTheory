module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedEvaluation
public import Foundation.FirstOrder.SetTheory.InternalSetEvaluationDefinitions

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Native Δ₀ absoluteness at arbitrary internal parse depth and with native
free and bound assignments. Only the smaller carrier must be transitive. -/
theorem IsInternalBoundedFormula.eval_iff_of_transitive_subset {A B X ε n p v : V}
    (hp : IsInternalBoundedFormula X n p) (hA : IsTransitive A) (hAB : A ⊆ B)
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    InternalSetEval A X ε v p ↔ InternalSetEval B X ε v p := by
  suffices ∀ w : V, IsInternalAssignment A n w →
      (InternalSetEval A X ε w p ↔ InternalSetEval B X ε w p) from this v hv
  refine IsInternalBoundedFormula.induction (fun n p ↦ ∀ w : V, IsInternalAssignment A n w →
    (InternalSetEval A X ε w p ↔ InternalSetEval B X ε w p)) (by
      apply Language.Definable.all
      apply Language.Definable.imp
      · definability
      apply Language.Definable.biconditional
      · exact Language.DefinableRel₅.comp (P := InternalSetEval) (.const A) (.const X) (.const ε)
          (.projection 0) (.projection 2)
      · exact Language.DefinableRel₅.comp (P := InternalSetEval) (.const B) (.const X) (.const ε)
          (.projection 0) (.projection 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u _ hr ht hu w hw
    rw [internalSetEval_rel hw hr ht hu,internalSetEval_rel (hw.mono_carrier hAB) hr ht hu]
  · intro n r t u _ hr ht hu w hw
    rw [internalSetEval_nrel hw hr ht hu,internalSetEval_nrel (hw.mono_carrier hAB) hr ht hu]
  · intro _ _ w hw
    exact iff_of_true (internalSetEval_verum hw) (internalSetEval_verum (hw.mono_carrier hAB))
  · simp [internalSetEval_falsum]
  · intro n a b ha hb ih jh w hw
    rw [internalSetEval_and hw ha.formula hb.formula,
      internalSetEval_and (hw.mono_carrier hAB) ha.formula hb.formula,ih w hw,jh w hw]
  · intro n a b ha hb ih jh w hw
    rw [internalSetEval_or hw ha.formula hb.formula,
      internalSetEval_or (hw.mono_carrier hAB) ha.formula hb.formula,ih w hw,jh w hw]
  · intro n t a ht ha ih w hw
    rw [internalSetEval_membershipBall hw ht ha.formula,
      internalSetEval_membershipBall (hw.mono_carrier hAB) ht ha.formula]
    constructor
    · intro h x _ hxt
      have hx := hA.transitive _ (ht.value_mem hε hw) _ hxt
      rw [assignmentPrepend_eq_of_subset hw hx hAB]
      exact (ih _ (hw.prepend hx)).mp (h x hx hxt)
    · intro h x hx hxt
      apply (ih _ (hw.prepend hx)).mpr
      rw [← assignmentPrepend_eq_of_subset hw hx hAB]
      exact h x (hAB x hx) hxt
  · intro n t a ht ha ih w hw
    rw [internalSetEval_membershipBex hw ht ha.formula,
      internalSetEval_membershipBex (hw.mono_carrier hAB) ht ha.formula]
    constructor
    · rintro ⟨x,hx,hxt,h⟩
      refine ⟨x,hAB x hx,hxt,?_⟩
      rw [assignmentPrepend_eq_of_subset hw hx hAB]
      exact (ih _ (hw.prepend hx)).mp h
    · rintro ⟨x,_,hxt,h⟩
      have hx := hA.transitive _ (ht.value_mem hε hw) _ hxt
      rw [assignmentPrepend_eq_of_subset hw hx hAB] at h
      exact ⟨x,hx,hxt,(ih _ (hw.prepend hx)).mpr h⟩

/-- A single ambient truth predicate for the bounded fragment only. Outside
that fragment its value is not asserted to compute ambient truth. -/
def InternalSetBoundedTruth (X ε v p : V) : Prop :=
  ∃ A : V, IsTransitive A ∧ ε ∈ A ^ X ∧ v ∈ A ^ domain v ∧ InternalSetEval A X ε v p

def InternalSetBoundedTruth.dfn : Semisentence ℒₛₑₜ 4 := f“X E v p.
  ∃ A, !IsTransitive.dfn A ∧ E ∈ !function.dfn A X ∧
    v ∈ !function.dfn A (!domain.dfn v) ∧ v ∈ !internalSetTruthAssignments.dfn A X E p”

instance InternalSetBoundedTruth.defined :
    ℒₛₑₜ-relation₄[V] InternalSetBoundedTruth via InternalSetBoundedTruth.dfn :=
  ⟨fun e ↦ by simp [InternalSetBoundedTruth.dfn,InternalSetBoundedTruth,InternalSetEval]⟩

instance InternalSetBoundedTruth.definable :
    ℒₛₑₜ-relation₄[V] InternalSetBoundedTruth := InternalSetBoundedTruth.defined.to_definable

/-- Even disjoint transitive witnessing carriers give compatible answers:
compare them inside their union. No global well-order or choice of carriers. -/
theorem IsInternalBoundedFormula.boundedTruth_iff_eval {A X ε n v p : V}
    (hp : IsInternalBoundedFormula X n p) (hA : IsTransitive A) (hε : ε ∈ A ^ X)
    (hv : IsInternalAssignment A n v) : InternalSetBoundedTruth X ε v p ↔ InternalSetEval A X ε v p := by
  have hdom := domain_eq_of_mem_function hv.2
  constructor
  · rintro ⟨B,hB,hεB,hvB,h⟩
    rw [hdom] at hvB
    exact (hp.eval_iff_of_transitive_subset hA (subset_union_left A B) hε hv).mpr
      ((hp.eval_iff_of_transitive_subset hB (subset_union_right A B) hεB ⟨hv.1,hvB⟩).mp h)
  · intro h
    exact ⟨A,hA,hε,hdom.symm ▸ hv.2,h⟩

end LO.FirstOrder.SetTheory
