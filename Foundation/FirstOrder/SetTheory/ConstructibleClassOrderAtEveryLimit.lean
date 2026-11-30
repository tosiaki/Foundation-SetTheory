module

public import Foundation.FirstOrder.SetTheory.ConstructibleLocalClassOrder
public import Foundation.FirstOrder.SetTheory.ConstructibleOrderAtEveryLimit

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Any actual earlier stage order can witness the class comparison directly.
No assumption about an entire order history, or any ZF axiom in M, is used. -/
private theorem localConstructibleLess_of_stage {M R α : V} (hM : IsTransitive M)
    (hα : α ∈ M) (hR : R ∈ M) (e : Fin 2 → V) (he : ∀ i, e i ∈ M)
    (hGraph : evalInSet M ![R,α] Empty.elim localConstructibleWellOrderFormula)
    (hPair : (⟨e 0,e 1⟩ₖ : V) ∈ R) :
    evalInSet M e Empty.elim localConstructibleLessFormula := by
  simp only [localConstructibleLessFormula,evalInSet_exs_iff]
  refine ⟨α,hα,R,hR,?_⟩
  let v : Fin 4 → V := R :> α :> e
  have hv : ∀ i, v i ∈ M := Fin.cases hR (Fin.cases hα he)
  rw [localConstructibleLessBodyFormula,evalInSet_and_iff]
  constructor
  · rw [evalInSet_closed_subst M _ _ v hv]
    have hEnv : (fun i : Fin 2 ↦ ((![#0,#1] : Fin 2 → Semiterm ℒₛₑₜ Empty 4) i).valm V v Empty.elim) =
        ![R,α] := by funext i; fin_cases i <;> rfl
    rwa [hEnv]
  · apply ((boundedPairMemGraph_membershipBounded _ _ _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) v Empty.elim hv (fun i ↦ nomatch i)).mpr
    exact (eval_boundedPairMemGraph_iff v Empty.elim #0 #2 #3).mpr hPair

/-- Every limit stage compares its own elements by the unchanged coherent
class well-order. There is no additional closure-ordinal or Choice hypothesis. -/
theorem evalInSet_localConstructibleLessFormula_every_limit {δ : V} (hδ : IsLimitOrdinal δ)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) e Empty.elim localConstructibleLessFormula ↔
      constructibleLess (e 0) (e 1) := by
  have hM := constructibleHierarchy_isTransitive hδ.1
  constructor
  · exact evalInSet_localConstructibleLessFormula_sound hM
      (constructibleHierarchy_limit_godelClosed hδ)
      (mem_constructibleHierarchy_limit_of_hf hδ isLimitOrdinal_omega.empty_mem_cumulativeHierarchy)
      (fun _ hX ↦ godelClosureStep_mem_constructibleHierarchy_limit hδ hX) e he
  · intro hxy
    obtain ⟨a,ha,hy⟩ := (mem_constructibleHierarchy_limit hδ).mp (he 1)
    obtain ⟨hR,hGraph⟩ := evalInSet_localConstructibleWellOrderFormula_actualValue_limit hδ ha
    exact localConstructibleLess_of_stage hM (ordinal_subset_constructibleHierarchy hδ.1 a ha)
      hR e he hGraph ((constructibleLess_predecessor_iff (hδ.1.of_mem ha) hy).mp hxy).2

/-- The two limit stages need not be adjacent or satisfy any agreement
hypothesis beyond containing the two elements being compared. -/
theorem evalInSet_localConstructibleLessFormula_every_limits_iff {δ ε : V}
    (hδ : IsLimitOrdinal δ) (hε : IsLimitOrdinal ε)
    (e : Fin 2 → V) (heδ : ∀ i, e i ∈ constructibleHierarchy δ)
    (heε : ∀ i, e i ∈ constructibleHierarchy ε) :
    evalInSet (constructibleHierarchy δ) e Empty.elim localConstructibleLessFormula ↔
      evalInSet (constructibleHierarchy ε) e Empty.elim localConstructibleLessFormula :=
  (evalInSet_localConstructibleLessFormula_every_limit hδ e heδ).trans
    (evalInSet_localConstructibleLessFormula_every_limit hε e heε).symm

end LO.FirstOrder.SetTheory
