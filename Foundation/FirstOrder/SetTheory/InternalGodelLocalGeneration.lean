module

public import Foundation.FirstOrder.SetTheory.InternalGodelLocalEvaluation
public import Foundation.FirstOrder.SetTheory.InternalGodelGenerationClosure
public import Foundation.FirstOrder.SetTheory.LevyDefinablePowerSet
public import Foundation.FirstOrder.SetTheory.ClassEvaluationSubstitution
public import Foundation.FirstOrder.SetTheory.FormulaReflectionCriterion

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V]

/-- Fixed closed-formula substitution commutes with set-relative truth.
The parameter tuple belongs to the carrier, but the carrier need not
satisfy any axioms or be transitive. -/
theorem evalInSet_closed_subst (M : V) {n m : ℕ}
    (φ : Semisentence ℒₛₑₜ n) (σ : Fin n → Semiterm ℒₛₑₜ Empty m)
    (e : Fin m → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (φ.subst σ) ↔
      evalInSet M (fun i ↦ (σ i).valm V e Empty.elim) Empty.elim φ :=
  (evalInClass_mem_iff_evalInSet M (φ.subst σ) e).symm.trans
    ((evalInClass_subst (fun x ↦ x ∈ M) φ σ e he).trans
      (evalInClass_mem_iff_evalInSet M φ _))

/-- The seed and arbitrary finite seed-valued input environment. The
grammar and evaluation certificate is supplied separately; the whole
operation hull is not named or collected. -/
def boundedInternalGodelGenerationInputs (A S N E : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedDefSeedGraph S A ⋏ (boundedNaturalGraph N ⋏ boundedFunctionGraph E N S)

theorem boundedInternalGodelGenerationInputs_membershipBounded
    (A S N E : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalGodelGenerationInputs A S N E) :=
  .and (boundedDefSeedGraph_membershipBounded _ _)
    (.and (boundedNaturalGraph_membershipBounded _) (boundedFunctionGraph_membershipBounded _ _ _))

/-- One fixed local definition of native operation generation, with
output-first order (B,A). Any native finite environment in A union {A}
is allowed; it is not required to carry a distinguished input position. -/
def internalGodelGenerationFormula : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ (∃⁰ (∃⁰ (∃⁰ (boundedInternalGodelGenerationInputs #5 #3 #2 #1 ⋏
    internalGodelEvaluationFormula.subst ![#4,#1,#2,#0]))))

variable [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedInternalGodelGenerationInputs (A S N E : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalGodelGenerationInputs A S N E) ↔
      S.valm V e ε = A.valm V e ε ∪ {A.valm V e ε} ∧
        N.valm V e ε ∈ (ω : V) ∧ E.valm V e ε ∈ S.valm V e ε ^ N.valm V e ε := by
  simp only [boundedInternalGodelGenerationInputs,LogicalConnective.HomClass.map_and,
    eval_boundedDefSeedGraph,eval_boundedNaturalGraph_iff,eval_boundedFunctionGraph_iff]
  rfl

variable [V ⊧ₘ* 𝗭𝗙]

/-- Allowing arbitrary finite seed-valued environments gives exactly
the existing native generated class. Finite parameter amalgamation and
native structural induction, not an external finite decoding, justify
the direction without a distinguished carrier input. -/
theorem isInternalGodelGenerated_iff_seedEvaluation {A B : V} :
    IsInternalGodelGenerated A B ↔ ∃ N E C : V,
      N ∈ (ω : V) ∧ E ∈ (A ∪ ({A} : V)) ^ N ∧
        IsInternalGodelExpression N C ∧ B = internalGodelEval E C := by
  constructor
  · rintro ⟨n,v,c,hv,hc,hB⟩
    exact ⟨succ n,internalGodelInputAssignment A n v,c,ω_succ_closed hv.1,
      (internalGodelInputAssignment_valid hv).2,hc,hB⟩
  · rintro ⟨N,E,C,_hN,hE,hC,rfl⟩
    apply hC.eval_mem_definableClass (by definability) (internallyGodelGenerated_closed A) E
    intro i hi
    have hValue := range_subset_of_mem_function hE _ (value_mem_range hE hi)
    rcases mem_union_iff.mp hValue with hA | hA
    · exact internallyGodelGenerated_of_mem hA
    · exact (mem_singleton_iff.mp hA) ▸ internallyGodelGenerated_self A

theorem eval_internalGodelGenerationFormula (w : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Evalm V w ε internalGodelGenerationFormula ↔
      IsInternalGodelGenerated (w 1) (w 0) := by
  have hEval (S N E C : V) :
      Semiformula.Evalm V (C :> E :> N :> S :> w) ε
        (internalGodelEvaluationFormula.subst ![#4,#1,#2,#0]) ↔
          IsInternalGodelExpression N C ∧ w 0 = internalGodelEval E C := by
    rw [Semiformula.eval_substs]
    exact eval_internalGodelEvaluationFormula _ ε
  simp only [internalGodelGenerationFormula,Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and,eval_boundedInternalGodelGenerationInputs,
    Semiterm.val_bvar,hEval]
  change (∃ S N E C : V, (S = w 1 ∪ {w 1} ∧ N ∈ (ω : V) ∧ E ∈ S ^ N) ∧
    IsInternalGodelExpression N C ∧ w 0 = internalGodelEval E C) ↔ _
  rw [isInternalGodelGenerated_iff_seedEvaluation]
  constructor
  · rintro ⟨S,N,E,C,⟨rfl,hN,hE⟩,hC,hB⟩
    exact ⟨N,E,C,hN,hE,hC,hB⟩
  · rintro ⟨N,E,C,hN,hE,hC,hB⟩
    exact ⟨w 1 ∪ {w 1},N,E,C,⟨rfl,hN,hE⟩,hC,hB⟩

/-- Local truth of the fixed native generation formula agrees exactly
with the unchanged ambient generated predicate. The transitive carrier
is only required to be closed under the ten operations and contain zero;
no local ZF instance or whole-omega-hull membership is assumed. -/
theorem evalInSet_internalGodelGenerationFormula {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (w : Fin 2 → V) (hw : ∀ i, w i ∈ M) :
    evalInSet M w Empty.elim internalGodelGenerationFormula ↔
      IsInternalGodelGenerated (w 1) (w 0) := by
  have hBody (S N E C : V) (hS : S ∈ M) (hN : N ∈ M) (hE : E ∈ M) (hC : C ∈ M) :
      evalInSet M (C :> E :> N :> S :> w) Empty.elim
        (boundedInternalGodelGenerationInputs #5 #3 #2 #1 ⋏
          internalGodelEvaluationFormula.subst ![#4,#1,#2,#0]) ↔
        (S = w 1 ∪ {w 1} ∧ N ∈ (ω : V) ∧ E ∈ S ^ N) ∧
          IsInternalGodelExpression N C ∧ w 0 = internalGodelEval E C := by
    have hEnv : ∀ i, (C :> E :> N :> S :> w) i ∈ M :=
      Fin.cases hC (Fin.cases hE (Fin.cases hN (Fin.cases hS hw)))
    rw [evalInSet_and_iff,
      (boundedInternalGodelGenerationInputs_membershipBounded #5 #3 #2 #1).evalInSet_iff
        (fun a ha b hb ↦ hTrans.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i),
      eval_boundedInternalGodelGenerationInputs]
    apply and_congr_right
    rintro ⟨_hSeed,_hNat,hFunction⟩
    rw [evalInSet_closed_subst M internalGodelEvaluationFormula ![#4,#1,#2,#0] _ hEnv]
    have hValues : (fun i : Fin 4 ↦
        ((![#4,#1,#2,#0] : Fin 4 → Semiterm ℒₛₑₜ Empty 6) i).valm V
          (C :> E :> N :> S :> w) Empty.elim) = ![w 0,E,N,C] := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j ↦ Fin.elim0 j)))) i
    rw [hValues]
    exact evalInSet_internalGodelEvaluationFormula hTrans hM hEmpty ![w 0,E,N,C]
      (Fin.cases (hw 0) (Fin.cases hE (Fin.cases hN (Fin.cases hC (fun j ↦ Fin.elim0 j)))))
      (fun i hi ↦ hTrans.transitive S hS _
        (range_subset_of_mem_function hFunction _ (value_mem_range hFunction hi)))
  simp only [internalGodelGenerationFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨S,hS,N,hN,E,hE,C,hC,hCheck⟩
    obtain ⟨⟨rfl,hNω,hFunction⟩,hGrammar,hValue⟩ := (hBody S N E C hS hN hE hC).mp hCheck
    exact isInternalGodelGenerated_iff_seedEvaluation.mpr ⟨N,E,C,hNω,hFunction,hGrammar,hValue⟩
  · rintro ⟨n,v,c,hv,hc,hB⟩
    let S := w 1 ∪ ({w 1} : V)
    let E := internalGodelInputAssignment (w 1) n v
    have hS : S ∈ M := hM.binaryUnion (hw 1) (hM.singleton (hw 1))
    have hSub : S ⊆ M := by
      intro x hx
      rcases mem_union_iff.mp hx with hx | hx
      · exact hTrans.transitive (w 1) (hw 1) x hx
      · exact (mem_singleton_iff.mp hx) ▸ hw 1
    have hE : E ∈ M := hM.assignment_mem hEmpty (internalGodelInputAssignment_valid hv) hSub
    have hN : succ n ∈ M := hM.naturals_subset hEmpty _ (ω_succ_closed hv.1)
    have hC : c ∈ M := hM.hf_subset hEmpty _ hc.mem_cumulativeHierarchy_omega
    refine ⟨S,hS,succ n,hN,E,hE,c,hC,(hBody S (succ n) E c hS hN hE hC).mpr ?_⟩
    exact ⟨⟨rfl,ω_succ_closed hv.1,(internalGodelInputAssignment_valid hv).2⟩,hc,hB⟩

end LO.FirstOrder.SetTheory
