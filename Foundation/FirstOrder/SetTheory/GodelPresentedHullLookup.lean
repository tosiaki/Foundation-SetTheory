module

public import Foundation.FirstOrder.SetTheory.LocalFiniteEndpointLookup
public import Foundation.FirstOrder.SetTheory.GodelPresentedHistoryCheck
public import Foundation.FirstOrder.SetTheory.GodelOrderingLocalComparison
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Local comparison of arbitrary guarded presentations in the original
whole hull. Slots p,q,U,0,A,P,E,R,H,O,W; no previous round, table,
history, or ambient denotation is a parameter. -/
def godelPresentedHullLookupFormula : Semisentence ℒₛₑₜ 11 :=
  localEndpointLookup (n := 7) godelPresentedHistoryCheck

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

-- The proof uses only monotonicity and membership at successor stages;
-- do not unfold the ambient ordinal recursion when comparing stage bounds.
attribute [local irreducible] constructibleHierarchy

private theorem hullLookupAssignmentMem {α β M R p q : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hβ : IsOrdinal β)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ constructibleHierarchy β)
    (hRMem : R ∈ constructibleHierarchy β) (hM : IsTransitive M)
    (hFour : constructibleHierarchy (constructibleStageAdvance β 4) ⊆ M)
    (hp : p ∈ internalGodelPresentationPool (constructibleHierarchy α))
    (hq : q ∈ internalGodelPresentationPool (constructibleHierarchy α)) :
    ∀ i, (p :> q :> constructibleHierarchy (succ β) :> (0 : V) :>
      godelPresentedHistoryParams (constructibleHierarchy α) R
        (constructibleHierarchy (constructibleStageAdvance α 5))) i ∈ M := by
  let A := constructibleHierarchy α
  let U := constructibleHierarchy (succ β)
  let W := constructibleHierarchy (constructibleStageAdvance α 5)
  let e := godelPresentedHistoryParams A R W
  have hUp {j : ℕ} (hj : j ≤ 4) := subset_trans (constructibleHierarchy_advance_mono hβ hj) hFour
  have hA9 : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M :=
    fun x hx ↦ hUp (show 0 ≤ 4 by decide) x (hBound x hx)
  have hRM := hUp (show 0 ≤ 4 by decide) _ hRMem
  have hArgs := godelPresentedSuccessorParams_mem (k := (0 : V)) (T := R) hα hω hA9 zero_mem_ω hRM
  have hA : A ∈ M := hA9 _ (constructibleHierarchy_advance_mono hα (show 1 ≤ 9 by decide) _
    (constructibleHierarchy_mem_succ hα))
  have hU : U ∈ M := hUp (show 2 ≤ 4 by decide) _ (constructibleHierarchy_mem_succ hβ.succ)
  have hNat : (ω : V) ⊆ M := fun i hi ↦ hA9 i
    (constructibleHierarchy_advance_mono hα (show 0 ≤ 9 by decide) i (hω i hi))
  have he : ∀ i, e i ∈ M := by
    intro i
    fin_cases i
    · exact hA
    · exact hArgs 2
    · exact hArgs 4
    · exact hRM
    · exact hArgs 3
    · exact hArgs 6
    · exact hArgs 7
  have hAll : ∀ i, (p :> q :> U :> (0 : V) :> e) i ∈ M := Fin.cases (hM.transitive _ (hArgs 2) p hp)
    (Fin.cases (hM.transitive _ (hArgs 2) q hq) (Fin.cases hU (Fin.cases (hNat _ zero_mem_ω) he)))
  exact hAll

private theorem hullLookupSound {α β M R p q k F T : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M) (hSup : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M)
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hRM : R ∈ M) (hU : constructibleHierarchy (succ β) ∈ M)
    (hp : p ∈ internalGodelPresentationPool (constructibleHierarchy α))
    (hq : q ∈ internalGodelPresentationPool (constructibleHierarchy α))
    (hk : k ∈ (ω : V)) (hF : F ∈ M) (hRow : (⟨k,T⟩ₖ : V) ∈ F) (hPair : (⟨p,q⟩ₖ : V) ∈ T)
    (hCheck : evalInSet M (F :> k :> succ k :> constructibleHierarchy (succ β) :> (0 : V) :>
      godelPresentedHistoryParams (constructibleHierarchy α) R (constructibleHierarchy (constructibleStageAdvance α 5)))
      Empty.elim godelPresentedHistoryCheck) :
    (⟨godelPresentationValue (constructibleHierarchy α) p,godelPresentationValue (constructibleHierarchy α) q⟩ₖ : V) ∈
      godelOrderingHullOrder R (constructibleHierarchy α ∪ {constructibleHierarchy α}) := by
  have hFExact := ((evalInSet_godelPresentedHistoryCheck_eq (U := constructibleHierarchy (succ β)) (F := F)
    hα hω hM hSup hk hR hRM hF hU).mp hCheck).2
  rw [hFExact,kpair_mem_godelPresentedFiniteHistory_iff] at hRow
  rw [hRow.2] at hPair
  exact kpair_mem_godelOrderingHullOrder_iff.mpr
    ⟨k,hk,(kpair_mem_godelPresentedRoundTable_iff (R := R) (k := k) hp hq).mp hPair⟩

/-- Four successors above a common working stage suffice to recognize the
original hull order on full outputs of arbitrary guarded presentations.
Only the seed order is supplied; the finite history and endpoint table
are both found by the formula. -/
theorem evalInSet_godelPresentedHullLookupFormula_fixed_advance_four {α β M R p q : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hβ : IsOrdinal β)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ constructibleHierarchy β)
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hRMem : R ∈ constructibleHierarchy β) (hM : IsTransitive M)
    (hFour : constructibleHierarchy (constructibleStageAdvance β 4) ⊆ M)
    (hp : p ∈ internalGodelPresentationPool (constructibleHierarchy α))
    (hq : q ∈ internalGodelPresentationPool (constructibleHierarchy α)) :
    evalInSet M (p :> q :> constructibleHierarchy (succ β) :> (0 : V) :>
      godelPresentedHistoryParams (constructibleHierarchy α) R
        (constructibleHierarchy (constructibleStageAdvance α 5))) Empty.elim godelPresentedHullLookupFormula ↔
      (⟨godelPresentationValue (constructibleHierarchy α) p,
        godelPresentationValue (constructibleHierarchy α) q⟩ₖ : V) ∈
        godelOrderingHullOrder R (constructibleHierarchy α ∪ {constructibleHierarchy α}) := by
  let A := constructibleHierarchy α
  let U := constructibleHierarchy (succ β)
  let W := constructibleHierarchy (constructibleStageAdvance α 5)
  let e := godelPresentedHistoryParams A R W
  have hUp {j : ℕ} (hj : j ≤ 4) := subset_trans (constructibleHierarchy_advance_mono hβ hj) hFour
  have hA9 : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M :=
    fun x hx ↦ hUp (show 0 ≤ 4 by decide) x (hBound x hx)
  have hRM := hUp (show 0 ≤ 4 by decide) _ hRMem
  have hU := hUp (show 2 ≤ 4 by decide) _ (constructibleHierarchy_mem_succ hβ.succ)
  have hNat : (ω : V) ⊆ M := fun i hi ↦ hA9 i
    (constructibleHierarchy_advance_mono hα (show 0 ≤ 9 by decide) i (hω i hi))
  have hAll := hullLookupAssignmentMem hα hω hβ hBound hRMem hM hFour hp hq
  refine (evalInSet_localEndpointLookup_iff (n := 7) (M := M) (p := p) (q := q) (U := U) (Z := (0 : V))
    hM hNat godelPresentedHistoryCheck e hAll).trans ?_
  constructor
  · rintro ⟨k,hk,F,hF,T,_hT,hRow,hPair,hCheck⟩
    exact hullLookupSound (β := β) hα hω hM hA9 hR hRM hU hp hq hk hF hRow hPair hCheck
  · intro hHull
    obtain ⟨k,hk,hPair⟩ := kpair_mem_godelOrderingHullOrder_iff.mp hHull
    let F := godelPresentedFiniteHistory A R k
    let T := godelPresentedRoundTable A R k
    have hF : F ∈ M := hFour _ (godelPresentedFiniteHistory_mem_fixed_advance_four hα hω hβ hBound hR hRMem k hk)
    have hT : T ∈ M := hUp (show 1 ≤ 4 by decide) _
      (godelPresentedRoundTable_mem_fixed_constructibleHierarchy_succ hα hω hβ hBound hR hRMem k hk)
    exact ⟨k,hk,F,hF,T,hT,kpair_mem_godelPresentedFiniteHistory_iff.mpr ⟨mem_succ_self k,rfl⟩,
      (kpair_mem_godelPresentedRoundTable_iff hp hq).mpr hPair,
      godelPresentedHistoryCheck_fixed_advance_four hα hω hβ hBound hR hRMem hM hFour hk⟩

end LO.FirstOrder.SetTheory
