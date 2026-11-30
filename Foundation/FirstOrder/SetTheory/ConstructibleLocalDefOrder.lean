module

public import Foundation.FirstOrder.SetTheory.GodelOrderingLocalComparison
public import Foundation.FirstOrder.SetTheory.ConstructibleLocalDef
public import Foundation.FirstOrder.SetTheory.LevyGodelWellOrderOperations
public import Foundation.FirstOrder.SetTheory.LocalSetFormulaEvaluation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Named seed order and carrier precede (new order, old order,
new typed Def carrier, old carrier). The output carrier is never an
implicit local-totality assumption. -/
def localConstructibleDefOrderBodyFormula : Semisentence ℒₛₑₜ 6 :=
  boundedInsertGraph #1 #5 #5 ⋏
    (godelOrderingSeedOrderFormula.subst ![#0,#3,#5] ⋏
      (localTotalDefinablePowerSetFormula.subst ![#4,#5] ⋏
        boundedBinaryRelationGraph #2 #4
          (localGodelOrderingHullComparisonFormula.subst ![#0,#1,#2,#3])))

/-- A fixed local graph checker with arguments (T,R,D,A). It names
the actual seed values and compares only pairs of members of D.
No whole ordered hull or ordered transfinite history is a witness. -/
def localConstructibleDefOrderFormula : Semisentence ℒₛₑₜ 4 :=
  ∃⁰ (∃⁰ localConstructibleDefOrderBodyFormula)

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem defOrder_insert_self (A : V) : insert A A = A ∪ {A} := by
  rw [insert_def,union_comm]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem defOrder_pairClauses_iff (T B Q : V) (P : V → V → Prop)
    (hSub : Q ⊆ B ×ˢ B)
    (hPair : ∀ x ∈ B, ∀ y ∈ B, P x y ↔ ⟨x,y⟩ₖ ∈ Q) :
    ((∀ p ∈ T, ∃ x ∈ B, ∃ y ∈ B, p = ⟨x,y⟩ₖ ∧ P x y) ∧
      ∀ x ∈ B, ∀ y ∈ B, P x y → ⟨x,y⟩ₖ ∈ T) ↔ T = Q := by
  constructor
  · rintro ⟨hRows,hTotal⟩
    apply mem_ext
    intro p
    constructor
    · intro hp
      obtain ⟨x,hx,y,hy,rfl,hP⟩ := hRows p hp
      exact (hPair x hx y hy).mp hP
    · intro hp
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (hSub p hp)
      exact hTotal x hx y hy ((hPair x hx y hy).mpr hp)
  · rintro rfl
    refine ⟨?_,fun x hx y hy hP ↦ (hPair x hx y hy).mp hP⟩
    intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (hSub p hp)
    exact ⟨x,hx,y,hy,rfl,(hPair x hx y hy).mpr hp⟩

private theorem defOrder_hullClauses_iff (T R D A : V)
    (hD : D = transitiveDefinablePowerSet A) :
    ((∀ p ∈ T, ∃ x ∈ D, ∃ y ∈ D, p = ⟨x,y⟩ₖ ∧
      ⟨x,y⟩ₖ ∈ godelOrderingHullOrder (godelOrderingSeedOrder R A) (A ∪ {A})) ∧
      ∀ x ∈ D, ∀ y ∈ D,
        ⟨x,y⟩ₖ ∈ godelOrderingHullOrder (godelOrderingSeedOrder R A) (A ∪ {A}) →
          ⟨x,y⟩ₖ ∈ T) ↔ T = godelDefinablePowerSetOrder R A := by
  apply defOrder_pairClauses_iff
  · intro p hp
    exact hD.symm ▸ (mem_inter_iff.mp hp).2
  · intro x hx y hy
    change _ ↔ ⟨x,y⟩ₖ ∈ godelOrderingHullOrder (godelOrderingSeedOrder R A) (A ∪ {A}) ∩
      (transitiveDefinablePowerSet A ×ˢ transitiveDefinablePowerSet A)
    rw [mem_inter_iff,kpair_mem_iff]
    exact ⟨fun h ↦ ⟨h,hD ▸ hx,hD ▸ hy⟩,And.left⟩

private theorem defOrder_hullBody (e : Fin 6 → V) (x y : V) :
    Semiformula.Evalm V (x :> y :> e) Empty.elim
      (localGodelOrderingHullComparisonFormula.subst ![#0,#1,#2,#3]) ↔
        ⟨x,y⟩ₖ ∈ godelOrderingHullOrder (e 0) (e 1) := by
  rw [Semiformula.eval_substs]
  have hEnv : (fun i : Fin 4 ↦
      ((![#0,#1,#2,#3] : Fin 4 → Semiterm ℒₛₑₜ Empty 8) i).valm V
        (x :> y :> e) Empty.elim) = ![x,y,e 0,e 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hEnv]
  exact eval_localGodelOrderingHullComparisonFormula _

private theorem defOrder_body_eval (e : Fin 6 → V) :
    V ⊧/e localConstructibleDefOrderBodyFormula ↔
      e 1 = insert (e 5) (e 5) ∧ e 0 = godelOrderingSeedOrder (e 3) (e 5) ∧
        e 4 = transitiveDefinablePowerSet (e 5) ∧
        ((∀ p ∈ e 2, ∃ x ∈ e 4, ∃ y ∈ e 4, p = ⟨x,y⟩ₖ ∧
          ⟨x,y⟩ₖ ∈ godelOrderingHullOrder (e 0) (e 1)) ∧
          ∀ x ∈ e 4, ∀ y ∈ e 4,
            ⟨x,y⟩ₖ ∈ godelOrderingHullOrder (e 0) (e 1) → ⟨x,y⟩ₖ ∈ e 2) := by
  have hSeed : V ⊧/e (godelOrderingSeedOrderFormula.subst ![#0,#3,#5]) ↔
      e 0 = godelOrderingSeedOrder (e 3) (e 5) := by
    rw [Semiformula.eval_substs]
    exact eval_godelOrderingSeedOrderFormula _ Empty.elim
  have hDef : V ⊧/e (localTotalDefinablePowerSetFormula.subst ![#4,#5]) ↔
      e 4 = transitiveDefinablePowerSet (e 5) := by
    rw [Semiformula.eval_substs]
    exact eval_localTotalDefinablePowerSetFormula _ Empty.elim
  have hRelation : V ⊧/e (boundedBinaryRelationGraph #2 #4
      (localGodelOrderingHullComparisonFormula.subst ![#0,#1,#2,#3])) ↔
      ((∀ p ∈ e 2, ∃ x ∈ e 4, ∃ y ∈ e 4, p = ⟨x,y⟩ₖ ∧
        ⟨x,y⟩ₖ ∈ godelOrderingHullOrder (e 0) (e 1)) ∧
        ∀ x ∈ e 4, ∀ y ∈ e 4,
          ⟨x,y⟩ₖ ∈ godelOrderingHullOrder (e 0) (e 1) → ⟨x,y⟩ₖ ∈ e 2) := by
    rw [eval_boundedBinaryRelationGraph]
    constructor
    · rintro ⟨hRows,hTotal⟩
      refine ⟨?_,fun x hx y hy h ↦ hTotal x hx y hy ((defOrder_hullBody e x y).mpr h)⟩
      intro p hp
      obtain ⟨x,hx,y,hy,hpEq,h⟩ := hRows p hp
      exact ⟨x,hx,y,hy,hpEq,(defOrder_hullBody e x y).mp h⟩
    · rintro ⟨hRows,hTotal⟩
      refine ⟨?_,fun x hx y hy h ↦ hTotal x hx y hy ((defOrder_hullBody e x y).mp h)⟩
      intro p hp
      obtain ⟨x,hx,y,hy,hpEq,h⟩ := hRows p hp
      exact ⟨x,hx,y,hy,hpEq,(defOrder_hullBody e x y).mpr h⟩
  simp only [localConstructibleDefOrderBodyFormula,LogicalConnective.HomClass.map_and,
    eval_boundedInsertGraph_iff,Semiterm.val_bvar,hSeed,hDef,hRelation,
    LogicalConnective.Prop.and_eq]

/-- Ambient exactness is total on the raw old inputs, including
nontransitive carriers through the existing typed Def convention. -/
theorem eval_localConstructibleDefOrderFormula (e : Fin 4 → V) :
    V ⊧/e localConstructibleDefOrderFormula ↔
      e 2 = transitiveDefinablePowerSet (e 3) ∧
        e 0 = godelDefinablePowerSetOrder (e 1) (e 3) := by
  simp only [localConstructibleDefOrderFormula,Semiformula.eval_ex]
  constructor
  · rintro ⟨B,Q,h⟩
    obtain ⟨hB,hQ,hD,hRows⟩ := (defOrder_body_eval (Q :> B :> e)).mp h
    change B = insert (e 3) (e 3) at hB
    change Q = godelOrderingSeedOrder (e 1) (e 3) at hQ
    change e 2 = transitiveDefinablePowerSet (e 3) at hD
    rw [hB,defOrder_insert_self,hQ] at hRows
    exact ⟨hD,(defOrder_hullClauses_iff (e 0) (e 1) (e 2) (e 3) hD).mp hRows⟩
  · rintro ⟨hD,hT⟩
    refine ⟨insert (e 3) (e 3),godelOrderingSeedOrder (e 1) (e 3),?_⟩
    apply (defOrder_body_eval _).mpr
    refine ⟨rfl,rfl,hD,?_⟩
    rw [defOrder_insert_self]
    exact (defOrder_hullClauses_iff (e 0) (e 1) (e 2) (e 3) hD).mpr hT

private def defOrderSeedMatrix : Semisentence ℒₛₑₜ 6 :=
  boundedNumeralGraph 0 #2 ⋏
    (boundedSingletonGraph #1 #5 ⋏ boundedOrderedUnionGraph #3 #4 #5 #2 #1 #0)

private theorem defOrderSeedMatrix_bounded : IsMembershipBounded defOrderSeedMatrix :=
  .and (boundedNumeralGraph_membershipBounded _ _)
    (.and (boundedSingletonGraph_membershipBounded _ _)
      (boundedOrderedUnionGraph_membershipBounded _ _ _ _ _ _))

omit [V ⊧ₘ* 𝗭𝗙] in
/-- The old fixed seed-order graph is locally exact using only its
three primitive witnesses. No setwise hull or local ZF is needed. -/
theorem evalInSet_godelOrderingSeedOrderFormula_of_closure {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (e : Fin 3 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim godelOrderingSeedOrderFormula ↔
      e 0 = godelOrderingSeedOrder (e 1) (e 2) := by
  have hAbs (a : Fin 6 → V) (ha : ∀ i, a i ∈ M) :
      evalInSet M a Empty.elim defOrderSeedMatrix ↔ V ⊧/a defOrderSeedMatrix :=
    defOrderSeedMatrix_bounded.evalInSet_iff
      (fun A hA b hb ↦ hTrans.transitive A hA b hb) a Empty.elim ha (fun i ↦ nomatch i)
  constructor
  · intro h
    change evalInSet M e Empty.elim (∃⁰ (∃⁰ (∃⁰ defOrderSeedMatrix))) at h
    simp only [evalInSet_exs_iff] at h
    obtain ⟨z,hz,s,hs,B,hB,hAccept⟩ := h
    have ha : ∀ i, (B :> s :> z :> e) i ∈ M :=
      Fin.cases hB (Fin.cases hs (Fin.cases hz he))
    have hGlobal : V ⊧/e godelOrderingSeedOrderFormula := by
      change V ⊧/e (∃⁰ (∃⁰ (∃⁰ defOrderSeedMatrix)))
      simp only [Semiformula.eval_ex]
      exact ⟨z,s,B,(hAbs _ ha).mp hAccept⟩
    exact (eval_godelOrderingSeedOrderFormula e Empty.elim).mp hGlobal
  · intro hEq
    have hz : (0 : V) ∈ M := by simpa only [zero_def] using hEmpty
    have hs := hM.singleton (he 2)
    have hB := hM.binaryUnion (he 2) hs
    change evalInSet M e Empty.elim (∃⁰ (∃⁰ (∃⁰ defOrderSeedMatrix)))
    simp only [evalInSet_exs_iff]
    refine ⟨0,hz,{e 2},hs,e 2 ∪ {e 2},hB,?_⟩
    apply (hAbs _ (Fin.cases hB (Fin.cases hs (Fin.cases hz he)))).mpr
    simp only [defOrderSeedMatrix,LogicalConnective.HomClass.map_and,
      eval_boundedNumeralGraph_iff,eval_boundedSingletonGraph_iff,
      eval_boundedOrderedUnionGraph,Semiterm.val_bvar]
    exact ⟨rfl,rfl,rfl,hEq⟩

private theorem defOrder_body_local {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 6 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleDefOrderBodyFormula ↔
      e 1 = insert (e 5) (e 5) ∧ e 0 = godelOrderingSeedOrder (e 3) (e 5) ∧
        e 4 = transitiveDefinablePowerSet (e 5) ∧
        ((∀ p ∈ e 2, ∃ x ∈ e 4, ∃ y ∈ e 4, p = ⟨x,y⟩ₖ ∧
          ⟨x,y⟩ₖ ∈ godelOrderingHullOrder (e 0) (e 1)) ∧
          ∀ x ∈ e 4, ∀ y ∈ e 4,
            ⟨x,y⟩ₖ ∈ godelOrderingHullOrder (e 0) (e 1) → ⟨x,y⟩ₖ ∈ e 2) := by
  have hSeed : evalInSet M e Empty.elim
      (godelOrderingSeedOrderFormula.subst ![#0,#3,#5]) ↔
      e 0 = godelOrderingSeedOrder (e 3) (e 5) := by
    rw [evalInSet_closed_subst M _ _ e he]
    exact evalInSet_godelOrderingSeedOrderFormula_of_closure hTrans hM hEmpty _
      (fun i ↦ closedSetTerm_mem_of_assignment e he
        ((![#0,#3,#5] : Fin 3 → Semiterm ℒₛₑₜ Empty 6) i))
  have hDef : evalInSet M e Empty.elim
      (localTotalDefinablePowerSetFormula.subst ![#4,#5]) ↔
      e 4 = transitiveDefinablePowerSet (e 5) := by
    rw [evalInSet_closed_subst M _ _ e he]
    exact evalInSet_localTotalDefinablePowerSetFormula hTrans hM hEmpty _
      (fun i ↦ closedSetTerm_mem_of_assignment e he
        ((![#4,#5] : Fin 2 → Semiterm ℒₛₑₜ Empty 6) i))
  have hInsert : evalInSet M e Empty.elim (boundedInsertGraph #1 #5 #5) ↔
      e 1 = insert (e 5) (e 5) :=
    ((boundedInsertGraph_membershipBounded _ _ _).evalInSet_iff
      (fun A hA b hb ↦ hTrans.transitive A hA b hb) e Empty.elim he
      (fun i ↦ nomatch i)).trans (eval_boundedInsertGraph_iff _ _ _ e Empty.elim)
  have hRow (x : V) (hx : x ∈ e 4) (y : V) (hy : y ∈ e 4) :
      evalInSet M (x :> y :> e) Empty.elim
        (localGodelOrderingHullComparisonFormula.subst ![#0,#1,#2,#3]) ↔
          ⟨x,y⟩ₖ ∈ godelOrderingHullOrder (e 0) (e 1) := by
    have hxy : ∀ i, (x :> y :> e) i ∈ M :=
      Fin.cases (hTrans.transitive _ (he 4) x hx)
        (Fin.cases (hTrans.transitive _ (he 4) y hy) he)
    rw [evalInSet_closed_subst M _ _ _ hxy]
    exact evalInSet_localGodelOrderingHullComparisonFormula hTrans hM hEmpty hNext _
      (fun i ↦ closedSetTerm_mem_of_assignment (x :> y :> e) hxy
        ((![#0,#1,#2,#3] : Fin 4 → Semiterm ℒₛₑₜ Empty 8) i))
  have hRelation : evalInSet M e Empty.elim
      (boundedBinaryRelationGraph #2 #4
        (localGodelOrderingHullComparisonFormula.subst ![#0,#1,#2,#3])) ↔
        ((∀ p ∈ e 2, ∃ x ∈ e 4, ∃ y ∈ e 4, p = ⟨x,y⟩ₖ ∧
          ⟨x,y⟩ₖ ∈ godelOrderingHullOrder (e 0) (e 1)) ∧
          ∀ x ∈ e 4, ∀ y ∈ e 4,
            ⟨x,y⟩ₖ ∈ godelOrderingHullOrder (e 0) (e 1) → ⟨x,y⟩ₖ ∈ e 2) := by
    rw [evalInSet_boundedBinaryRelationGraph hTrans #2 #4 _ e he]
    constructor
    · rintro ⟨hRows,hTotal⟩
      refine ⟨?_,fun x hx y hy h ↦ hTotal x hx y hy ((hRow x hx y hy).mpr h)⟩
      intro p hp
      obtain ⟨x,hx,y,hy,hpEq,h⟩ := hRows p hp
      exact ⟨x,hx,y,hy,hpEq,(hRow x hx y hy).mp h⟩
    · rintro ⟨hRows,hTotal⟩
      refine ⟨?_,fun x hx y hy h ↦ hTotal x hx y hy ((hRow x hx y hy).mp h)⟩
      intro p hp
      obtain ⟨x,hx,y,hy,hpEq,h⟩ := hRows p hp
      exact ⟨x,hx,y,hy,hpEq,(hRow x hx y hy).mpr h⟩
  rw [localConstructibleDefOrderBodyFormula,evalInSet_and_iff,hInsert,
    evalInSet_and_iff,hSeed,evalInSet_and_iff,hDef,hRelation]

/-- Exact local semantics with all four candidates explicitly named.
This is a graph equivalence, not the assertion that every Def carrier
or every ordered hull belongs to M. -/
theorem evalInSet_localConstructibleDefOrderFormula {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleDefOrderFormula ↔
      e 2 = transitiveDefinablePowerSet (e 3) ∧
        e 0 = godelDefinablePowerSetOrder (e 1) (e 3) := by
  simp only [localConstructibleDefOrderFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨B,hBMem,Q,hQMem,h⟩
    have hEnv : ∀ i, (Q :> B :> e) i ∈ M := Fin.cases hQMem (Fin.cases hBMem he)
    obtain ⟨hB,hQ,hD,hRows⟩ :=
      (defOrder_body_local hTrans hM hEmpty hNext (Q :> B :> e) hEnv).mp h
    change B = insert (e 3) (e 3) at hB
    change Q = godelOrderingSeedOrder (e 1) (e 3) at hQ
    change e 2 = transitiveDefinablePowerSet (e 3) at hD
    rw [hB,defOrder_insert_self,hQ] at hRows
    exact ⟨hD,(defOrder_hullClauses_iff (e 0) (e 1) (e 2) (e 3) hD).mp hRows⟩
  · rintro ⟨hD,hT⟩
    have hBMem := hM.insert (he 3) (he 3)
    have hQMem : godelOrderingSeedOrder (e 1) (e 3) ∈ M :=
      hM.localOrderedUnion (he 1) (he 3) hEmpty (hM.singleton (he 3))
    refine ⟨insert (e 3) (e 3),hBMem,godelOrderingSeedOrder (e 1) (e 3),hQMem,?_⟩
    have hEnv : ∀ i, (godelOrderingSeedOrder (e 1) (e 3) :>
        insert (e 3) (e 3) :> e) i ∈ M := Fin.cases hQMem (Fin.cases hBMem he)
    apply (defOrder_body_local hTrans hM hEmpty hNext _ hEnv).mpr
    refine ⟨rfl,rfl,hD,?_⟩
    rw [defOrder_insert_self]
    exact (defOrder_hullClauses_iff (e 0) (e 1) (e 2) (e 3) hD).mpr hT

/-- Every limit L stage has the needed actual setwise closure. The
candidate new carrier is still a named member, not a totality premise. -/
theorem evalInSet_localConstructibleDefOrderFormula_constructibleHierarchy_limit {δ : V}
    (hδ : IsLimitOrdinal δ) (e : Fin 4 → V)
    (he : ∀ i, e i ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) e Empty.elim localConstructibleDefOrderFormula ↔
      e 2 = transitiveDefinablePowerSet (e 3) ∧
        e 0 = godelDefinablePowerSetOrder (e 1) (e 3) :=
  evalInSet_localConstructibleDefOrderFormula (constructibleHierarchy_isTransitive hδ.1)
    (constructibleHierarchy_limit_godelClosed hδ)
    (mem_constructibleHierarchy_limit_of_hf hδ isLimitOrdinal_omega.empty_mem_cumulativeHierarchy)
    (fun _ hX ↦ godelClosureStep_mem_constructibleHierarchy_limit hδ hX) e he

end LO.FirstOrder.SetTheory
