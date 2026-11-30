module

public import Foundation.FirstOrder.SetTheory.InternalGodelFullOutputSubsetCollection
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A presentation is just an arity, a code, and a parameter graph.
It has the same row encoding as a subset query, but no subset guard. -/
noncomputable abbrev internalGodelPresentationCode (n c v : V) : V :=
  internalGodelSubsetQuery n c v

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalGodelPresentationCode_eq_iff {n c v m d w : V} :
    internalGodelPresentationCode n c v = internalGodelPresentationCode m d w ↔
      n = m ∧ c = d ∧ v = w := by
  simp only [internalGodelPresentationCode,internalGodelSubsetQuery,kpair_iff,and_assoc]

/-- A valid presentation is supported by the seed and five successor
stages, even when its native finite arity is internally nonstandard. -/
theorem internalGodelPresentationCode_mem_constructibleHierarchy_advance_five
    {α n c v : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hc : IsInternalGodelExpression (succ n) c)
    (hv : IsInternalAssignment (constructibleHierarchy α) n v) :
    internalGodelPresentationCode n c v ∈
      constructibleHierarchy (constructibleStageAdvance α 5) := by
  have hKey : (⟨n,c⟩ₖ : V) ∈ constructibleHierarchy α :=
    cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω _
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        (mem_cumulativeHierarchy_omega_of_mem_omega hv.1)
        (internalGodelExpression_mem_cumulativeHierarchy_omega hc))
  have hv3 := hv.mem_constructibleHierarchy_advance_three hα hω (subset_refl _)
  exact kpair_mem_constructibleHierarchy_advance_two (constructibleStageAdvance_isOrdinal hα 3)
    (constructibleHierarchy_advance_mono hα (show 0 ≤ 3 by decide) _ hKey) hv3

/-- Literal row and assignment checks with slots N,key,p,A,n,c,v.
Syntax validity uses the independent HF grammar checker. -/
def boundedGodelPresentationGuard : Semisentence ℒₛₑₜ 7 :=
  boundedKPairGraph #2 #1 #6 ⋏
    (boundedKPairGraph #1 #4 #5 ⋏
      (boundedInsertGraph #0 #4 #4 ⋏
        (boundedNaturalGraph #4 ⋏ boundedFunctionGraph #6 #4 #3)))

theorem boundedGodelPresentationGuard_membershipBounded :
    IsMembershipBounded boundedGodelPresentationGuard :=
  .and (boundedKPairGraph_membershipBounded _ _ _)
    (.and (boundedKPairGraph_membershipBounded _ _ _)
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and (boundedNaturalGraph_membershipBounded _) (boundedFunctionGraph_membershipBounded _ _ _))))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedGodelPresentationGuard_iff (e : Fin 7 → V) :
    V ⊧/e boundedGodelPresentationGuard ↔
      e 2 = ⟨e 1,e 6⟩ₖ ∧ e 1 = ⟨e 4,e 5⟩ₖ ∧ e 0 = succ (e 4) ∧
        IsInternalAssignment (e 3) (e 4) (e 6) := by
  simp only [boundedGodelPresentationGuard,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,eval_boundedKPairGraph_iff,eval_boundedInsertGraph_iff,
    eval_boundedNaturalGraph_iff,eval_boundedFunctionGraph_iff,Semiterm.val_bvar,
    IsInternalAssignment,succ]

/-- The five displayed slots are p,A,n,c,v. A successful check both
decodes the row and certifies it in the original native context. -/
def internalGodelPresentationFormula : Semisentence ℒₛₑₜ 5 :=
  ∃⁰ ∃⁰ (boundedGodelPresentationGuard ⋏ internalGodelExpressionGrammarFormula.subst ![#0,#5])

theorem internalGodelPresentationFormula_sigmaOne :
    IsLevyFormula 𝚺 1 internalGodelPresentationFormula :=
  (((IsLevyFormula.of_bounded 𝚺 boundedGodelPresentationGuard_membershipBounded).of_zero).and
    (internalGodelExpressionGrammarFormula_sigmaOne.rew (Rew.subst ![#0,#5]))).exs.exs

/-- Soundness and completeness refer to the actual row, syntax and
assignments, not merely their traces in M. The resulting expression
output need not exist in M. -/
theorem evalInSet_internalGodelPresentationFormula_of_hf_subset {M p A n c v : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (hp : p ∈ M) (hA : A ∈ M) (hn : n ∈ M) (hc : c ∈ M) (hv : v ∈ M) :
    evalInSet M ![p,A,n,c,v] Empty.elim internalGodelPresentationFormula ↔
      p = internalGodelPresentationCode n c v ∧
        IsInternalGodelExpression (succ n) c ∧ IsInternalAssignment A n v := by
  have hAt (t N : V) (ht : t ∈ M) (hN : N ∈ M) :
      evalInSet M (N :> t :> ![p,A,n,c,v]) Empty.elim
        (boundedGodelPresentationGuard ⋏ internalGodelExpressionGrammarFormula.subst ![#0,#5]) ↔
      (p = ⟨t,v⟩ₖ ∧ t = ⟨n,c⟩ₖ ∧ N = succ n ∧ IsInternalAssignment A n v) ∧
        IsInternalGodelExpression N c := by
    let e : Fin 7 → V := N :> t :> ![p,A,n,c,v]
    have he : ∀ i, e i ∈ M := Fin.cases hN (Fin.cases ht (Fin.cases hp (Fin.cases hA
      (Fin.cases hn (Fin.cases hc (Fin.cases hv (fun i ↦ Fin.elim0 i)))))))
    have hMat := (boundedGodelPresentationGuard_membershipBounded.evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he
      (fun i ↦ nomatch i)).trans (eval_boundedGodelPresentationGuard_iff e)
    let σ : Fin 2 → Semiterm ℒₛₑₜ Empty 7 := ![#0,#5]
    have hEnv : (fun i ↦ (σ i).valm V e Empty.elim) = ![N,c] := by
      funext i
      fin_cases i <;> rfl
    have hGr := evalInSet_closed_subst M internalGodelExpressionGrammarFormula σ e he
    rw [hEnv] at hGr
    have hExact := evalInSet_internalGodelExpressionGrammarFormula_of_hf_subset hM hHF
      ![N,c] (Fin.cases hN (Fin.cases hc (fun i ↦ Fin.elim0 i)))
    exact (evalInSet_and_iff M e Empty.elim _ _).trans (and_congr hMat (hGr.trans hExact))
  simp only [internalGodelPresentationFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨t,ht,N,hN,h⟩
    obtain ⟨⟨hP,rfl,rfl,hV⟩,hC⟩ := (hAt t N ht hN).mp h
    exact ⟨hP,hC,hV⟩
  · rintro ⟨hP,hC,hV⟩
    have hNHF := mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hV.1)
    have hKey := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega hV.1)
      (internalGodelExpression_mem_cumulativeHierarchy_omega hC)
    exact ⟨⟨n,c⟩ₖ,hHF _ hKey,succ n,hHF _ hNHF,
      (hAt _ _ (hHF _ hKey) (hHF _ hNHF)).mpr ⟨⟨hP,rfl,rfl,hV⟩,hC⟩⟩

end LO.FirstOrder.SetTheory
