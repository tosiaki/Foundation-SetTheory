module

public import Foundation.FirstOrder.SetTheory.LocalFiniteHistoryCheck
public import Foundation.FirstOrder.SetTheory.GodelPresentedSeedTableGraph
public import Foundation.FirstOrder.SetTheory.GodelPresentedSuccessorTableLocal
public import Foundation.FirstOrder.SetTheory.GodelPresentedFiniteHistories
public import Foundation.FirstOrder.SetTheory.GodelPresentedUniformTableBound
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

def godelPresentedHistoryInit : Semisentence ℒₛₑₜ 8 :=
  godelPresentedSeedTableGraph.subst ![#0,#1,#2,#3,#4]

def godelPresentedHistoryStep : Semisentence ℒₛₑₜ 11 :=
  godelPresentedSuccessorTableGraph.subst ![#0,#1,#2,#5,#8,#6,#3,#9,#10]

/-- One fixed formula for every native history. Slots F,k,succ(k),U,0,
A,P,E,R,H,O,W. Neither the preceding table nor a denotation function
is an input to this checker. -/
def godelPresentedHistoryCheck : Semisentence ℒₛₑₜ 12 :=
  localFiniteHistoryCheck (n := 7) godelPresentedHistoryInit godelPresentedHistoryStep

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def godelPresentedHistoryParams (A R W : V) : Fin 7 → V :=
  ![A,internalGodelPresentationPool A,internalGodelIndependentEqualityQueries A,R,
    internalGodelExpressionDepthTable,godelOrderingLabelOrder,W]

/-- On *any* candidate graph in a transitive set above the fixed support,
the checker accepts precisely the canonical sequence, with all of its
values in the displayed bound U. No well-ordering of syntax is chosen. -/
theorem evalInSet_godelPresentedHistoryCheck_eq {α M R k F U : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M) (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M)
    (hk : k ∈ (ω : V))
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hRMem : R ∈ M) (hF : F ∈ M) (hU : U ∈ M) :
    evalInSet M (F :> k :> succ k :> U :> (0 : V) :>
      godelPresentedHistoryParams (constructibleHierarchy α) R
        (constructibleHierarchy (constructibleStageAdvance α 5))) Empty.elim godelPresentedHistoryCheck ↔
      F ∈ U ^ succ k ∧ F = godelPresentedFiniteHistory (constructibleHierarchy α) R k := by
  let A := constructibleHierarchy α
  let W := constructibleHierarchy (constructibleStageAdvance α 5)
  let G := godelPresentedRoundTable A R
  let e := godelPresentedHistoryParams A R W
  have hArgs := godelPresentedSuccessorParams_mem (T := R) hα hω hBound hk hRMem
  have hA : A ∈ M := hBound _ (constructibleHierarchy_advance_mono hα (show 1 ≤ 9 by decide) _
    (constructibleHierarchy_mem_succ hα))
  have hNat : (ω : V) ⊆ M := subset_trans hω
    (subset_trans (constructibleHierarchy_advance_mono hα (show 0 ≤ 9 by decide)) hBound)
  have he : ∀ j, e j ∈ M := by
    intro j
    fin_cases j
    · exact hA
    · exact hArgs 2
    · exact hArgs 4
    · exact hRMem
    · exact hArgs 3
    · exact hArgs 6
    · exact hArgs 7
  have hG : ℒₛₑₜ-function₁[V] G := by
    change ℒₛₑₜ-function₁[V] (godelPresentedRoundTable A R)
    definability
  apply evalInSet_localFiniteHistoryCheck_eq hM godelPresentedHistoryInit godelPresentedHistoryStep
    e he hk hF (hArgs 0) (hArgs 1) hU (hNat _ zero_mem_ω) G hG
  · intro t ht
    let σ : Fin 5 → Semiterm ℒₛₑₜ Empty 8 := ![#0,#1,#2,#3,#4]
    let w := t :> e
    have hw : ∀ j, w j ∈ M := Fin.cases ht he
    have h := evalInSet_closed_subst M godelPresentedSeedTableGraph σ w hw
    have hEnv : (fun j ↦ (σ j).valm V w Empty.elim) =
        ![t,A,internalGodelPresentationPool A,internalGodelIndependentEqualityQueries A,R] := by
      funext j; fin_cases j <;> rfl
    rw [hEnv] at h
    exact h.trans (evalInSet_godelPresentedSeedTableGraph_of_advance_nine_subset hα hω hM hBound
      hR.1.subset_prod hRMem ht)
  · intro i hi hT y hy
    have hiω := IsOrdinal.ω.transitive _ hk _ hi
    let σ : Fin 9 → Semiterm ℒₛₑₜ Empty 11 := ![#0,#1,#2,#5,#8,#6,#3,#9,#10]
    let w := y :> i :> succ i :> G i :> e
    have hw : ∀ j, w j ∈ M := Fin.cases hy (Fin.cases (hNat _ hiω)
      (Fin.cases (hNat _ (ω_succ_closed hiω)) (Fin.cases hT he)))
    have h := evalInSet_closed_subst M godelPresentedSuccessorTableGraph σ w hw
    have hEnv : (fun j ↦ (σ j).valm V w Empty.elim) =
        (y :> godelPresentedSuccessorParams A i (G i) W) := by
      funext j; fin_cases j <;> rfl
    rw [hEnv] at h
    exact h.trans (evalInSet_godelPresentedSuccessorTableGraph_eq hα hω hM hBound hiω hR hT hy)

/-- Every history of a native round is a genuine function into the same
set of allowed tables, independent of the length of the history. -/
theorem godelPresentedFiniteHistory_mem_fixed_table_space {α β R k : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hβ : IsOrdinal β)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ constructibleHierarchy β)
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hRMem : R ∈ constructibleHierarchy β) (hk : k ∈ (ω : V)) :
    godelPresentedFiniteHistory (constructibleHierarchy α) R k ∈ constructibleHierarchy (succ β) ^ succ k := by
  let F := godelPresentedFiniteHistory (constructibleHierarchy α) R k
  have hF : F ∈ range F ^ succ k := by
    simpa only [domain_godelPresentedFiniteHistory] using (godelPresentedFiniteHistory.isFunction _ R k).mem_function
  apply mem_function_of_mem_function_of_subset hF
  intro T hT
  obtain ⟨j,hjT⟩ := mem_range_iff.mp hT
  obtain ⟨hj,hEq⟩ := kpair_mem_godelPresentedFiniteHistory_iff.mp hjT
  rw [hEq]
  exact godelPresentedRoundTable_mem_fixed_constructibleHierarchy_succ hα hω hβ hBound hR hRMem j
    (IsOrdinal.ω.transitive _ (ω_succ_closed hk) j hj)

/-- Positive certificate in any transitive carrier containing L_(β+4).
All rounds use the same U=L_(β+1), and no table or history is supplied. -/
theorem godelPresentedHistoryCheck_fixed_advance_four {α β M R k : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hβ : IsOrdinal β)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ constructibleHierarchy β)
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hRMem : R ∈ constructibleHierarchy β) (hM : IsTransitive M)
    (hFour : constructibleHierarchy (constructibleStageAdvance β 4) ⊆ M) (hk : k ∈ (ω : V)) :
    evalInSet M (godelPresentedFiniteHistory (constructibleHierarchy α) R k :> k :> succ k :>
      constructibleHierarchy (succ β) :> (0 : V) :> godelPresentedHistoryParams (constructibleHierarchy α) R
        (constructibleHierarchy (constructibleStageAdvance α 5))) Empty.elim godelPresentedHistoryCheck := by
  have hUp {j : ℕ} (hj : j ≤ 4) := subset_trans (constructibleHierarchy_advance_mono hβ hj) hFour
  have hβM : constructibleHierarchy β ⊆ M := hUp (show 0 ≤ 4 by decide)
  exact (evalInSet_godelPresentedHistoryCheck_eq hα hω hM (subset_trans hBound hβM) hk hR
    (hβM _ hRMem) (hFour _ (godelPresentedFiniteHistory_mem_fixed_advance_four hα hω hβ hBound hR hRMem k hk))
    (hUp (show 2 ≤ 4 by decide) _ (constructibleHierarchy_mem_succ hβ.succ))).mpr
      ⟨godelPresentedFiniteHistory_mem_fixed_table_space hα hω hβ hBound hR hRMem hk,rfl⟩

end LO.FirstOrder.SetTheory
