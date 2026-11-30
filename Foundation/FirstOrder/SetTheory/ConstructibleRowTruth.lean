module

public import Foundation.FirstOrder.SetTheory.ConstructibleNativeRowDisquotation
public import Foundation.FirstOrder.SetTheory.InternalSetSignedParameterElimination

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A row's truth predicate applied to three native *terms*, not three values. -/
noncomputable def constructibleRowTruth (a ε v t : V) : V :=
  internalSetPredicateCall ω 0 (schematicPredicateStep rankTaggedTruth (constructibleTruthRow a)) ![ε,v,t]

theorem constructibleRowTruth_open {a ε v t : V} (ha : a ∈ (ω : V))
    (hε : IsInternalSetTerm (ω : V) 0 ε) (hv : IsInternalSetTerm (ω : V) 0 v)
    (ht : IsInternalSetTerm (ω : V) 0 t) : IsInternalSetOpenFormula (constructibleRowTruth a ε v t) :=
  (schematicPredicateStep_typed rankTaggedTruth (constructibleTruthRow_typed ha)).predicateCall zero_mem_ω
    (by simpa [Fin.forall_fin_succ] using And.intro hε (And.intro hv ht))

theorem internalSetSyntacticShift_predicateCall {r : ℕ} {M : V} (p : Fin r → V)
    (hM : IsInternalSetFormula (∅ : V) (r : V) M) (hp : ∀ i, IsInternalSetTerm (ω : V) 0 (p i)) :
    internalSetSyntacticShift (internalSetPredicateCall ω 0 M p) =
      internalSetPredicateCall ω 0 M (fun i ↦ internalSetTermFreeShift (p i)) := by
  apply internalSetSubstAt_predicateCall hM zero_mem_ω zero_mem_ω (by simp) zero_mem_ω hp (fun i ↦ (hp i).termFreeShift)
  · simpa using (IsInternalAssignment.empty (internalSetTerms (ω : V) 0)).2
  · simpa using internalSetFreeShiftMap_mem_function (V := V)
  · intro i; simp [internalSetTermFreeShift]

theorem constructibleRowTruth_shift {a ε v t : V} (ha : a ∈ (ω : V))
    (hε : IsInternalSetTerm (ω : V) 0 ε) (hv : IsInternalSetTerm (ω : V) 0 v)
    (ht : IsInternalSetTerm (ω : V) 0 t) :
    internalSetSyntacticShift (constructibleRowTruth a ε v t) =
      constructibleRowTruth a (internalSetTermFreeShift ε) (internalSetTermFreeShift v) (internalSetTermFreeShift t) := by
  unfold constructibleRowTruth
  rw [internalSetSyntacticShift_predicateCall _ (schematicPredicateStep_typed rankTaggedTruth (constructibleTruthRow_typed ha))
    (by simpa [Fin.forall_fin_succ] using And.intro hε (And.intro hv ht))]
  apply congrArg (internalSetPredicateCall _ _ _)
  exact Matrix.fun_eq_vec_three

namespace SetSatisfactionNode
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)

/-- Read the three indicated argument slots. This also works underneath
the fixed (existential, tag-zero) truth projection. -/
theorem ruleInstance_rowTruth {n : ℕ} {a : V} (ha : a ∈ (ω : V)) (t : Fin n → V)
    (ht : ∀ i, IsInternalSetTerm (ω : V) 0 (t i)) (i j k : Fin n) :
    let I := nativeSetPredicateExpansion (constructibleTruthRow_typed ha)
    I.ruleInstance (quoteNativeTuple t) (Rew.subst (fun m ↦ (.bvar ((![i,j,k] : Fin 3 → Fin n) m) : ClosedSemiterm S₄ n)) ▹ rankTaggedTruth) =
      constructibleRowTruth a (t i) (t j) (t k) := by
  let I := nativeSetPredicateExpansion (constructibleTruthRow_typed ha)
  let σ : Fin 3 → Fin n := ![i,j,k]
  let b : Fin 3 → V := ![t i,t j,t k]
  have hb : ∀ m, IsInternalSetTerm (ω : V) 0 (b m) := by simpa [b,Fin.forall_fin_succ] using And.intro (ht i) (And.intro (ht j) (ht k))
  have h := I.ruleInstance_project σ rankTaggedTruth (quoteNativeTuple_mem_function t (fun i ↦ mem_internalSetTerms.mpr (ht i)))
    (quoteNativeTuple_mem_function b (fun i ↦ mem_internalSetTerms.mpr (hb i))) (by
      intro m
      rw [quoteNativeTuple_value,quoteNativeTuple_value]
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.cases rfl (fun u ↦ Fin.elim0 u) k) j) m)
  rw [I.ruleInstance_quoteNativeTuple _ _ hb] at h
  simpa only [constructibleRowTruth,schematicPredicateStep_eq _ (constructibleTruthRow_typed ha)] using h

end SetSatisfactionNode
end LO.FirstOrder.SetTheory
