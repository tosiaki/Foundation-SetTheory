module

public import Foundation.FirstOrder.SetTheory.ConstructibleLocalDefOrder
public import Foundation.FirstOrder.SetTheory.ConstructibleWellOrder

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Membership in typed Def, checked one generated subset at a time.
The entire Def carrier is not a parameter or a witness. -/
def localTypedDefMemberFormula : Semisentence ℒₛₑₜ 2 :=
  boundedDefCarrier #1 ⋏
    (membershipBall #0 (.rel Language.Set.Rel.mem ![#0,#2]) ⋏
      internalGodelGenerationFormula)

/-- A pair in an ordered Def carrier. Arguments are the row, old carrier,
seed carrier and seed order. Only the two coordinates and individual
native computations are existential witnesses. -/
def localDefOrderMemberFormula : Semisentence ℒₛₑₜ 4 :=
  ∃⁰ (∃⁰ (boundedKPairGraph #2 #1 #0 ⋏
    (localTypedDefMemberFormula.subst ![#1,#3] ⋏
      (localTypedDefMemberFormula.subst ![#0,#3] ⋏
        localGodelOrderingHullComparisonFormula.subst ![#1,#0,#5,#4]))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem typedDefMember_iff (x A : V) :
    x ∈ transitiveDefinablePowerSet A ↔
      IsTransitive A ∧ x ⊆ A ∧ IsInternalGodelGenerated A x := by
  by_cases hA : IsTransitive A
  · rw [transitiveDefinablePowerSet_of_transitive hA]
    exact (mem_definablePowerSet_iff_internallyGodelGenerated hA).trans
      ⟨fun h ↦ ⟨hA,h⟩,And.right⟩
  · rw [transitiveDefinablePowerSet_of_not_transitive hA]
    simp only [not_mem_empty,false_iff,not_and]
    exact fun h ↦ (hA h).elim

theorem eval_localTypedDefMemberFormula (w : Fin 2 → V) :
    V ⊧/w localTypedDefMemberFormula ↔ w 0 ∈ transitiveDefinablePowerSet (w 1) := by
  rw [typedDefMember_iff]
  simp only [localTypedDefMemberFormula,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,eval_boundedDefCarrier,eval_membershipBall,
    Semiformula.eval_rel₂,Semiterm.val_bvar,eval_internalGodelGenerationFormula]
  rfl

theorem evalInSet_localTypedDefMemberFormula {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (w : Fin 2 → V) (hw : ∀ i, w i ∈ M) :
    evalInSet M w Empty.elim localTypedDefMemberFormula ↔
      w 0 ∈ transitiveDefinablePowerSet (w 1) := by
  have hGuard : evalInSet M w Empty.elim (boundedDefCarrier #1) ↔ IsTransitive (w 1) :=
    ((boundedDefCarrier_membershipBounded _).evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) w Empty.elim hw
      (fun i ↦ nomatch i)).trans (eval_boundedDefCarrier #1 w Empty.elim)
  have hSub : evalInSet M w Empty.elim
      (membershipBall #0 (.rel Language.Set.Rel.mem ![#0,#2])) ↔ w 0 ⊆ w 1 :=
    ((IsMembershipBounded.ball #0 (.rel _ _)).evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) w Empty.elim hw
      (fun i ↦ nomatch i)).trans (by
        simp only [eval_membershipBall,Semiformula.eval_rel₂,Semiterm.val_bvar]
        rfl)
  rw [localTypedDefMemberFormula,evalInSet_and_iff,hGuard,
    evalInSet_and_iff,hSub,evalInSet_internalGodelGenerationFormula hTrans hM hEmpty w hw,
    typedDefMember_iff]

/-- Every individual typed Def element belongs to a transitive
operation-closed carrier containing A, even if typed Def(A) does not. -/
theorem transitiveDefinablePowerSet_subset_of_godelClosed {M A : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hA : A ∈ M) : transitiveDefinablePowerSet A ⊆ M := by
  intro x hx
  have hGen := ((typedDefMember_iff x A).mp hx).2.2
  exact hGen.mem_of_godelClosed hM hA (fun y hy ↦ hTrans.transitive A hA y hy)

/-- A bound on the actual pair rows, not membership of the entire new
order. Primitive pairing suffices once its coordinates are generated. -/
theorem godelDefinablePowerSetOrder_subset_of_godelClosed {M R A : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hA : A ∈ M) : godelDefinablePowerSetOrder R A ⊆ M := by
  intro p hp
  have hBound := (mem_inter_iff.mp hp).2
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp hBound
  exact hM.kpair (transitiveDefinablePowerSet_subset_of_godelClosed hTrans hM hA x hx)
    (transitiveDefinablePowerSet_subset_of_godelClosed hTrans hM hA y hy)

private theorem defOrderMember_body_eval (e : Fin 6 → V) :
    V ⊧/e (boundedKPairGraph #2 #1 #0 ⋏
      (localTypedDefMemberFormula.subst ![#1,#3] ⋏
        (localTypedDefMemberFormula.subst ![#0,#3] ⋏
          localGodelOrderingHullComparisonFormula.subst ![#1,#0,#5,#4]))) ↔
      e 2 = ⟨e 1,e 0⟩ₖ ∧ e 1 ∈ transitiveDefinablePowerSet (e 3) ∧
        e 0 ∈ transitiveDefinablePowerSet (e 3) ∧
          ⟨e 1,e 0⟩ₖ ∈ godelOrderingHullOrder (e 5) (e 4) := by
  have hx : V ⊧/e (localTypedDefMemberFormula.subst ![#1,#3]) ↔
      e 1 ∈ transitiveDefinablePowerSet (e 3) := by
    rw [Semiformula.eval_substs]
    exact eval_localTypedDefMemberFormula _
  have hy : V ⊧/e (localTypedDefMemberFormula.subst ![#0,#3]) ↔
      e 0 ∈ transitiveDefinablePowerSet (e 3) := by
    rw [Semiformula.eval_substs]
    exact eval_localTypedDefMemberFormula _
  have hHull : V ⊧/e
      (localGodelOrderingHullComparisonFormula.subst ![#1,#0,#5,#4]) ↔
      ⟨e 1,e 0⟩ₖ ∈ godelOrderingHullOrder (e 5) (e 4) := by
    rw [Semiformula.eval_substs]
    exact eval_localGodelOrderingHullComparisonFormula _
  simp only [LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    eval_boundedKPairGraph_iff,Semiterm.val_bvar,hx,hy,hHull]

theorem eval_localDefOrderMemberFormula (w : Fin 4 → V) :
    V ⊧/w localDefOrderMemberFormula ↔
      w 0 ∈ godelOrderingHullOrder (w 3) (w 2) ∩
        (transitiveDefinablePowerSet (w 1) ×ˢ transitiveDefinablePowerSet (w 1)) := by
  simp only [localDefOrderMemberFormula,Semiformula.eval_ex]
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨hp,hx,hy,hHull⟩ := (defOrderMember_body_eval (y :> x :> w)).mp h
    change w 0 = ⟨x,y⟩ₖ at hp
    rw [hp]
    exact mem_inter_iff.mpr ⟨hHull,kpair_mem_iff.mpr ⟨hx,hy⟩⟩
  · intro hp
    obtain ⟨hHull,hPair⟩ := mem_inter_iff.mp hp
    obtain ⟨x,hx,y,hy,hpEq⟩ := mem_prod_iff.mp hPair
    refine ⟨x,y,?_⟩
    exact (defOrderMember_body_eval (y :> x :> w)).mpr ⟨hpEq,hx,hy,hpEq ▸ hHull⟩

private theorem defOrderMember_body_local {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 6 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (boundedKPairGraph #2 #1 #0 ⋏
      (localTypedDefMemberFormula.subst ![#1,#3] ⋏
        (localTypedDefMemberFormula.subst ![#0,#3] ⋏
          localGodelOrderingHullComparisonFormula.subst ![#1,#0,#5,#4]))) ↔
      e 2 = ⟨e 1,e 0⟩ₖ ∧ e 1 ∈ transitiveDefinablePowerSet (e 3) ∧
        e 0 ∈ transitiveDefinablePowerSet (e 3) ∧
          ⟨e 1,e 0⟩ₖ ∈ godelOrderingHullOrder (e 5) (e 4) := by
  have hPair : evalInSet M e Empty.elim (boundedKPairGraph #2 #1 #0) ↔
      e 2 = ⟨e 1,e 0⟩ₖ :=
    ((boundedKPairGraph_membershipBounded _ _ _).evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) e Empty.elim he
      (fun i ↦ nomatch i)).trans (eval_boundedKPairGraph_iff _ _ _ e Empty.elim)
  have hx : evalInSet M e Empty.elim (localTypedDefMemberFormula.subst ![#1,#3]) ↔
      e 1 ∈ transitiveDefinablePowerSet (e 3) := by
    rw [evalInSet_closed_subst M _ _ e he]
    exact evalInSet_localTypedDefMemberFormula hTrans hM hEmpty _
      (fun i ↦ closedSetTerm_mem_of_assignment e he
        ((![#1,#3] : Fin 2 → Semiterm ℒₛₑₜ Empty 6) i))
  have hy : evalInSet M e Empty.elim (localTypedDefMemberFormula.subst ![#0,#3]) ↔
      e 0 ∈ transitiveDefinablePowerSet (e 3) := by
    rw [evalInSet_closed_subst M _ _ e he]
    exact evalInSet_localTypedDefMemberFormula hTrans hM hEmpty _
      (fun i ↦ closedSetTerm_mem_of_assignment e he
        ((![#0,#3] : Fin 2 → Semiterm ℒₛₑₜ Empty 6) i))
  have hHull : evalInSet M e Empty.elim
      (localGodelOrderingHullComparisonFormula.subst ![#1,#0,#5,#4]) ↔
      ⟨e 1,e 0⟩ₖ ∈ godelOrderingHullOrder (e 5) (e 4) := by
    rw [evalInSet_closed_subst M _ _ e he]
    exact evalInSet_localGodelOrderingHullComparisonFormula hTrans hM hEmpty hNext _
      (fun i ↦ closedSetTerm_mem_of_assignment e he
        ((![#1,#0,#5,#4] : Fin 4 → Semiterm ℒₛₑₜ Empty 6) i))
  rw [evalInSet_and_iff,hPair,evalInSet_and_iff,hx,evalInSet_and_iff,hy,hHull]

/-- Exact local element recognition, without assuming that the whole
new Def carrier or the whole new order belongs to M. -/
theorem evalInSet_localDefOrderMemberFormula {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (w : Fin 4 → V) (hw : ∀ i, w i ∈ M) :
    evalInSet M w Empty.elim localDefOrderMemberFormula ↔
      w 0 ∈ godelOrderingHullOrder (w 3) (w 2) ∩
        (transitiveDefinablePowerSet (w 1) ×ˢ transitiveDefinablePowerSet (w 1)) := by
  simp only [localDefOrderMemberFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨x,hxM,y,hyM,h⟩
    obtain ⟨hp,hx,hy,hHull⟩ :=
      (defOrderMember_body_local hTrans hM hEmpty hNext _
        (Fin.cases hyM (Fin.cases hxM hw))).mp h
    change w 0 = ⟨x,y⟩ₖ at hp
    rw [hp]
    exact mem_inter_iff.mpr ⟨hHull,kpair_mem_iff.mpr ⟨hx,hy⟩⟩
  · intro hp
    obtain ⟨hHull,hPair⟩ := mem_inter_iff.mp hp
    obtain ⟨x,hx,y,hy,hpEq⟩ := mem_prod_iff.mp hPair
    have hxM := transitiveDefinablePowerSet_subset_of_godelClosed hTrans hM (hw 1) x hx
    have hyM := transitiveDefinablePowerSet_subset_of_godelClosed hTrans hM (hw 1) y hy
    refine ⟨x,hxM,y,hyM,?_⟩
    exact (defOrderMember_body_local hTrans hM hEmpty hNext _
      (Fin.cases hyM (Fin.cases hxM hw))).mpr ⟨hpEq,hx,hy,hpEq ▸ hHull⟩

/-- Actual new-order membership by Def admission. Neither the whole
typed Def carrier nor the new order is presumed to be a member of M. -/
theorem godelDefinablePowerSetOrder_mem_definablePowerSet_of_closure {M R A : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (hR : R ∈ M) (hA : A ∈ M) :
    godelDefinablePowerSetOrder R A ∈ definablePowerSet M := by
  have hSeedCarrier := hM.binaryUnion hA (hM.singleton hA)
  have hSeedOrder : godelOrderingSeedOrder R A ∈ M :=
    hM.localOrderedUnion hR hA hEmpty (hM.singleton hA)
  apply mem_definablePowerSet_of_evalInSet (A := M)
    (B := godelDefinablePowerSetOrder R A) (n := 3) localDefOrderMemberFormula
    ![A,A ∪ {A},godelOrderingSeedOrder R A]
    (Fin.cases hA (Fin.cases hSeedCarrier (Fin.cases hSeedOrder (fun i ↦ Fin.elim0 i))))
    (godelDefinablePowerSetOrder_subset_of_godelClosed (R := R) hTrans hM hA)
  intro p hp
  have hEval := evalInSet_localDefOrderMemberFormula hTrans hM hEmpty hNext
    (p :> ![A,A ∪ {A},godelOrderingSeedOrder R A])
    (Fin.cases hp (Fin.cases hA (Fin.cases hSeedCarrier
      (Fin.cases hSeedOrder (fun i ↦ Fin.elim0 i)))))
  exact hEval.symm

/-- One successor above any limit L stage contains the actual next Def
order on its named old inputs, with no extra new-carrier parameter. -/
theorem godelDefinablePowerSetOrder_mem_constructibleHierarchy_succ_limit {δ R A : V}
    (hδ : IsLimitOrdinal δ) (hR : R ∈ constructibleHierarchy δ)
    (hA : A ∈ constructibleHierarchy δ) :
    godelDefinablePowerSetOrder R A ∈ constructibleHierarchy (succ δ) := by
  rw [constructibleHierarchy_succ hδ.1]
  exact godelDefinablePowerSetOrder_mem_definablePowerSet_of_closure
    (constructibleHierarchy_isTransitive hδ.1) (constructibleHierarchy_limit_godelClosed hδ)
    (mem_constructibleHierarchy_limit_of_hf hδ isLimitOrdinal_omega.empty_mem_cumulativeHierarchy)
    (fun _ hX ↦ godelClosureStep_mem_constructibleHierarchy_limit hδ hX) hR hA

/-- A successor of the unchanged canonical order is admitted once its
old carrier and actual old order have been obtained in a limit stage. -/
theorem constructibleWellOrder_succ_mem_constructibleHierarchy_succ_limit {α δ : V}
    (hα : IsOrdinal α) (hδ : IsLimitOrdinal δ)
    (hR : constructibleWellOrder α ∈ constructibleHierarchy δ)
    (hA : constructibleHierarchy α ∈ constructibleHierarchy δ) :
    constructibleWellOrder (succ α) ∈ constructibleHierarchy (succ δ) := by
  rw [constructibleWellOrder_succ hα]
  exact godelDefinablePowerSetOrder_mem_constructibleHierarchy_succ_limit hδ hR hA

end LO.FirstOrder.SetTheory
