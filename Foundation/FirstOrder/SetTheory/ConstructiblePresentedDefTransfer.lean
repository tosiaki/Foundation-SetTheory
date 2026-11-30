module

public import Foundation.FirstOrder.SetTheory.GodelPresentedHistoryCheck
public import Foundation.FirstOrder.SetTheory.GodelPresentedSubsetValueLocal
public import Foundation.FirstOrder.SetTheory.LocalRepresentedOrderAdmission
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem exists_godelPresentation_of_mem_definablePowerSet {A x : V}
    (hx : x ∈ definablePowerSet A) :
    ∃ p ∈ internalGodelPresentationPool A, godelPresentationValue A p = x := by
  obtain ⟨n,v,c,hv,hc,rfl⟩ := internallyGodelGenerated_of_mem_definablePowerSet hx
  exact ⟨internalGodelPresentationCode n c v,internalGodelPresentationCode_mem_pool_iff.mpr ⟨hc,hv⟩,
    godelPresentationValue_code A n c v⟩

/-- A fixed five successors above the seed order and the support suffice for
the actual Def order, with its original least-code and nesting-depth conventions. -/
theorem godelDefinablePowerSetOrder_mem_of_fixed_comparison {α β Q : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hβ : IsOrdinal β)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ constructibleHierarchy β)
    (hRβ : godelOrderingSeedOrder Q (constructibleHierarchy α) ∈ constructibleHierarchy β) :
    ∀ (cmp : Semisentence ℒₛₑₜ 11), (∀ p ∈ internalGodelPresentationPool (constructibleHierarchy α),
      ∀ q ∈ internalGodelPresentationPool (constructibleHierarchy α),
      evalInSet (constructibleHierarchy (constructibleStageAdvance β 4)) (p :> q :> constructibleHierarchy (succ β) :> (0 : V) :>
        godelPresentedHistoryParams (constructibleHierarchy α) (godelOrderingSeedOrder Q (constructibleHierarchy α))
          (constructibleHierarchy (constructibleStageAdvance α 5))) Empty.elim cmp ↔
        (⟨godelPresentationValue (constructibleHierarchy α) p,godelPresentationValue (constructibleHierarchy α) q⟩ₖ : V) ∈
          godelOrderingHullOrder (godelOrderingSeedOrder Q (constructibleHierarchy α))
            (constructibleHierarchy α ∪ {constructibleHierarchy α})) →
    godelDefinablePowerSetOrder Q (constructibleHierarchy α) ∈
      constructibleHierarchy (constructibleStageAdvance β 5) := by
  intro cmp hCmp
  let A := constructibleHierarchy α
  let D := constructibleHierarchy (succ α)
  let R := godelOrderingSeedOrder Q A
  let P := internalGodelPresentationPool A
  let E := internalGodelIndependentEqualityQueries A
  let H : V := internalGodelExpressionDepthTable
  let O : V := godelOrderingLabelOrder
  let W := constructibleHierarchy (constructibleStageAdvance α 5)
  let U := constructibleHierarchy (succ β)
  let S := internalGodelFullOutputSubsetQueries A
  let M := constructibleHierarchy (constructibleStageAdvance β 4)
  let e : Fin 11 → V := ![D,U,0,A,P,E,R,H,O,W,S]
  have hM : IsTransitive M := constructibleHierarchy_isTransitive (constructibleStageAdvance_isOrdinal hβ 4)
  have hβM : constructibleHierarchy β ⊆ M := constructibleHierarchy_advance_mono hβ (show 0 ≤ 4 by decide)
  have h9 := subset_trans hBound hβM
  have hUp {j : ℕ} (hj : j ≤ 9) := subset_trans (constructibleHierarchy_advance_mono hα hj) h9
  have hPars := godelPresentedSuccessorParams_mem hα hω h9 zero_mem_ω (hβM R hRβ)
  have hD : D = definablePowerSet A := constructibleHierarchy_succ hα
  have hDef : transitiveDefinablePowerSet A = D :=
    (transitiveDefinablePowerSet_of_transitive (constructibleHierarchy_isTransitive hα)).trans hD.symm
  have he : ∀ i, e i ∈ M := by
    intro i
    fin_cases i
    · exact hUp (show 2 ≤ 9 by decide) _ (constructibleHierarchy_mem_succ hα.succ)
    · exact constructibleHierarchy_advance_mono hβ (show 2 ≤ 4 by decide) _ (constructibleHierarchy_mem_succ hβ.succ)
    · exact hPars 0
    · exact hUp (show 1 ≤ 9 by decide) _ (constructibleHierarchy_mem_succ hα)
    · exact hPars 2
    · exact hPars 4
    · exact hβM R hRβ
    · exact hPars 3
    · exact hPars 6
    · exact hPars 7
    · exact h9 _ (internalGodelFullOutputSubsetQueries_mem_constructibleHierarchy_advance_nine hα hω)
  let σ : Fin 6 → Semiterm ℒₛₑₜ Empty 13 := ![#0,#1,#5,#6,#7,#12]
  let τ : Fin 11 → Semiterm ℒₛₑₜ Empty 13 := ![#0,#1,#3,#4,#5,#6,#7,#8,#9,#10,#11]
  change _ ∈ constructibleHierarchy (succ (constructibleStageAdvance β 4))
  rw [constructibleHierarchy_succ (constructibleStageAdvance_isOrdinal hβ 4)]
  change godelOrderingHullOrder R (A ∪ {A}) ∩ (transitiveDefinablePowerSet A ×ˢ transitiveDefinablePowerSet A) ∈ definablePowerSet M
  rw [hDef]
  apply mem_definablePowerSet_of_presentedRelation hM (#0 : Semiterm ℒₛₑₜ Empty 11) #4
    (godelPresentedSubsetValueFormula.subst σ) (cmp.subst τ) e he (godelPresentationValue A)
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp hz
    exact hUp (show 3 ≤ 9 by decide) _ (kpair_mem_constructibleHierarchy_advance_two hα.succ hx hy)
  · intro x hx
    exact exists_godelPresentation_of_mem_definablePowerSet (hD ▸ (show x ∈ D from hx))
  · intro p hp x hx
    let v := p :> x :> e
    have hv : ∀ i, v i ∈ M := Fin.cases (hM.transitive P (he 4) p hp) (Fin.cases (hM.transitive D (he 0) x hx) he)
    have hs := evalInSet_closed_subst M godelPresentedSubsetValueFormula σ v hv
    have hEnv : (fun i ↦ (σ i).valm V v Empty.elim) = ![p,x,A,P,E,S] := by
      funext i; fin_cases i <;> rfl
    rw [hEnv] at hs
    have hSub := mem_power_iff.mp (definablePowerSet_subset_power A x (hD ▸ (show x ∈ D from hx)))
    have hv' : ∀ i, (![p,x,A,P,E,S] : Fin 6 → V) i ∈ M := by
      rw [← hEnv]
      exact fun i ↦ closedSetTerm_mem_of_assignment v hv (σ i)
    exact hs.trans ((evalInSet_godelPresentedSubsetValueFormula_iff (A := A) hM hp hv').trans
      (and_iff_left hSub))
  · intro p hp q hq
    let v := p :> q :> e
    have hv : ∀ i, v i ∈ M := Fin.cases (hM.transitive P (he 4) p hp) (Fin.cases (hM.transitive P (he 4) q hq) he)
    have hs := evalInSet_closed_subst M cmp τ v hv
    have hEnv : (fun i ↦ (τ i).valm V v Empty.elim) =
        p :> q :> U :> (0 : V) :> godelPresentedHistoryParams A R W := by
      funext i; fin_cases i <;> rfl
    rw [hEnv] at hs
    exact hs.trans (hCmp p hp q hq)

end LO.FirstOrder.SetTheory
