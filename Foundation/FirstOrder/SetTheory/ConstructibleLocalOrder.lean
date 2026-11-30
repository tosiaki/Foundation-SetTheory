module

public import Foundation.FirstOrder.SetTheory.ConstructibleLocalDefOrder
public import Foundation.FirstOrder.SetTheory.ConstructibleOrderRestrictions
public import Foundation.FirstOrder.SetTheory.ConstructibleLocalHistories
public import Foundation.FirstOrder.SetTheory.LocalSetFormulaEvaluation
public import Foundation.FirstOrder.SetTheory.LevyConstructibleWellOrder

@[expose] public section
namespace LO.FirstOrder.SetTheory
universe v

/-- Five individually named successor witnesses followed by
(candidate-order, final-carrier, ordinal, carrier-history, stage).
The history contains carriers only, never earlier order relations. -/
def localConstructibleOrderRowBodyFormula : Semisentence ℒₛₑₜ 10 :=
  boundedInsertGraph #4 #9 #9 ⋏
    (boundedValueGraph #3 #8 #9 ⋏
      (((.rel Language.Set.Rel.eq ![#4,#7] ⋏ .rel Language.Set.Rel.eq ![#2,#6]) ⋎
        (.rel Language.Set.Rel.mem ![#4,#7] ⋏ boundedValueGraph #2 #8 #4)) ⋏
        (boundedRelationRestrictionGraph #1 #5 #3 ⋏
          (boundedRelationRestrictionGraph #0 #5 #2 ⋏
            localConstructibleDefOrderFormula.subst ![#0,#1,#2,#3]))))

/-- A sparse successor equation: only the two restrictions of the one
named candidate are supplied as order witnesses. -/
def localConstructibleOrderRowFormula : Semisentence ℒₛₑₜ 5 :=
  ∃⁰ (∃⁰ (∃⁰ (∃⁰ (∃⁰ localConstructibleOrderRowBodyFormula))))

/-- The supplied carrier-only history is checked by the existing native
recursion checker. The self-restriction equation is exactly support. -/
def localConstructibleOrderBodyFormula : Semisentence ℒₛₑₜ 4 :=
  (levyRecursionHistoryFormula localConstructibleStepFormula).subst ![#0,#3] ⋏
    (boundedRelationRestrictionGraph #1 #1 #2 ⋏
      membershipBall #3 (localConstructibleOrderRowFormula.subst ![#2,#3,#4,#1,#0]))

/-- Named-candidate canonical order recognition, with argument order
(R,A,alpha). Naming A explicitly does not assert that an unnamed stage
carrier or an earlier order-history is locally available. -/
def localConstructibleOrderFormula : Semisentence ℒₛₑₜ 3 :=
  localConstructibleHierarchyFormula.subst ![#1,#2] ⋏
    (∃⁰ localConstructibleOrderBodyFormula)

/-- The binary graph merely names the missing stage carrier. Local
completeness consequently requires that carrier to be available. -/
def localConstructibleWellOrderFormula : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ (localConstructibleOrderFormula.subst ![#1,#0,#2])

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem orderSubst_eval {m n : ℕ} (φ : Semisentence ℒₛₑₜ m)
    (σ : Fin m → Semiterm ℒₛₑₜ Empty n) (e : Fin n → V) (v : Fin m → V)
    (hv : ∀ i, (σ i).valm V e Empty.elim = v i) :
    V ⊧/e (φ.subst σ) ↔ V ⊧/v φ := by
  rw [Semiformula.eval_substs]
  have hEnv : (fun i ↦ (σ i).valm V e Empty.elim) = v := funext hv
  rw [hEnv]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem orderSubst_local {M : V} {m n : ℕ} (φ : Semisentence ℒₛₑₜ m)
    (σ : Fin m → Semiterm ℒₛₑₜ Empty n) (e : Fin n → V) (he : ∀ i, e i ∈ M)
    (v : Fin m → V) (hv : ∀ i, (σ i).valm V e Empty.elim = v i) :
    evalInSet M e Empty.elim (φ.subst σ) ↔ evalInSet M v Empty.elim φ := by
  rw [evalInSet_closed_subst M φ σ e he]
  have hEnv : (fun i ↦ (σ i).valm V e Empty.elim) = v := funext hv
  rw [hEnv]

private def orderRowCondition (e : Fin 10 → V) : Prop :=
  e 4 = succ (e 9) ∧ e 3 = value (e 8) (e 9) ∧
    ((e 4 = e 7 ∧ e 2 = e 6) ∨ (e 4 ∈ e 7 ∧ e 2 = value (e 8) (e 4))) ∧
      e 1 = e 5 ∩ (e 3 ×ˢ e 3) ∧ e 0 = e 5 ∩ (e 2 ×ˢ e 2) ∧
        e 2 = transitiveDefinablePowerSet (e 3) ∧
          e 0 = godelDefinablePowerSetOrder (e 1) (e 3)

private theorem orderRowBody_eval (e : Fin 10 → V) :
    V ⊧/e localConstructibleOrderRowBodyFormula ↔ orderRowCondition e := by
  have hDef : V ⊧/e (localConstructibleDefOrderFormula.subst ![#0,#1,#2,#3]) ↔
      e 2 = transitiveDefinablePowerSet (e 3) ∧
        e 0 = godelDefinablePowerSetOrder (e 1) (e 3) := by
    rw [orderSubst_eval _ _ e ![e 0,e 1,e 2,e 3] (by intro i; fin_cases i <;> rfl)]
    exact eval_localConstructibleDefOrderFormula ![e 0,e 1,e 2,e 3]
  simp only [localConstructibleOrderRowBodyFormula,
    LogicalConnective.HomClass.map_and,LogicalConnective.HomClass.map_or,
    LogicalConnective.Prop.and_eq,LogicalConnective.Prop.or_eq]
  rw [eval_boundedInsertGraph_iff,eval_boundedValueGraph_iff,
    eval_boundedValueGraph_iff,eval_boundedRelationRestrictionGraph,
    eval_boundedRelationRestrictionGraph,hDef]
  rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem orderLocalBounded {M : V} (hM : IsTransitive M) {n : ℕ}
    {φ : Semisentence ℒₛₑₜ n} (hφ : IsMembershipBounded φ)
    (e : Fin n → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim φ ↔ V ⊧/e φ :=
  hφ.evalInSet_iff (fun a ha b hb ↦ hM.transitive a ha b hb)
    e Empty.elim he (fun i ↦ nomatch i)

private theorem orderRowBody_local {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 10 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleOrderRowBodyFormula ↔ orderRowCondition e := by
  have hDef : evalInSet M e Empty.elim
      (localConstructibleDefOrderFormula.subst ![#0,#1,#2,#3]) ↔
      e 2 = transitiveDefinablePowerSet (e 3) ∧
        e 0 = godelDefinablePowerSetOrder (e 1) (e 3) := by
    rw [orderSubst_local _ _ e he ![e 0,e 1,e 2,e 3] (by intro i; fin_cases i <;> rfl)]
    exact evalInSet_localConstructibleDefOrderFormula hTrans hM hEmpty hNext
      ![e 0,e 1,e 2,e 3] (by intro i; fin_cases i <;> exact he _)
  simp only [localConstructibleOrderRowBodyFormula,evalInSet_and_iff,evalInSet_or_iff]
  rw [hDef]
  have hIns := (orderLocalBounded hTrans (boundedInsertGraph_membershipBounded #4 #9 #9) e he).trans
    (eval_boundedInsertGraph_iff #4 #9 #9 e Empty.elim)
  have hVal := (orderLocalBounded hTrans (boundedValueGraph_membershipBounded #3 #8 #9) e he).trans
    (eval_boundedValueGraph_iff #3 #8 #9 e Empty.elim)
  have hVal' := (orderLocalBounded hTrans (boundedValueGraph_membershipBounded #2 #8 #4) e he).trans
    (eval_boundedValueGraph_iff #2 #8 #4 e Empty.elim)
  have hRes := (orderLocalBounded hTrans (boundedRelationRestrictionGraph_membershipBounded #1 #5 #3) e he).trans
    (eval_boundedRelationRestrictionGraph #1 #5 #3 e Empty.elim)
  have hRes' := (orderLocalBounded hTrans (boundedRelationRestrictionGraph_membershipBounded #0 #5 #2) e he).trans
    (eval_boundedRelationRestrictionGraph #0 #5 #2 e Empty.elim)
  have hEq1 : evalInSet M e Empty.elim (.rel Language.Set.Rel.eq ![#4,#7]) ↔ e 4 = e 7 :=
    orderLocalBounded hTrans (IsMembershipBounded.rel Language.Set.Rel.eq ![#4,#7]) e he
  have hEq2 : evalInSet M e Empty.elim (.rel Language.Set.Rel.eq ![#2,#6]) ↔ e 2 = e 6 :=
    orderLocalBounded hTrans (IsMembershipBounded.rel Language.Set.Rel.eq ![#2,#6]) e he
  have hMem : evalInSet M e Empty.elim (.rel Language.Set.Rel.mem ![#4,#7]) ↔ e 4 ∈ e 7 :=
    orderLocalBounded hTrans (IsMembershipBounded.rel Language.Set.Rel.mem ![#4,#7]) e he
  rw [hIns,hVal,hVal',hRes,hRes',hEq1,hEq2,hMem]
  rfl

private theorem orderRow_local_iff {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleOrderRowFormula ↔
      ∃ γ ∈ M, ∃ B ∈ M, ∃ D ∈ M, ∃ T ∈ M, ∃ Q ∈ M,
        orderRowCondition (Q :> T :> D :> B :> γ :> e) := by
  simp only [localConstructibleOrderRowFormula,evalInSet_exs_iff]
  apply exists_congr; intro γ
  apply and_congr_right; intro hγ
  apply exists_congr; intro B
  apply and_congr_right; intro hB
  apply exists_congr; intro D
  apply and_congr_right; intro hD
  apply exists_congr; intro T
  apply and_congr_right; intro hT
  apply exists_congr; intro Q
  apply and_congr_right; intro hQ
  exact orderRowBody_local hTrans hM hEmpty hNext _
    (Fin.cases hQ (Fin.cases hT (Fin.cases hD (Fin.cases hB (Fin.cases hγ he)))))

private theorem carrierHistory_value {α β : V} (hβ : β ∈ α) :
    value (constructibleHistory α) β = constructibleHierarchy β := by
  exact (IsFunction.value_eq_iff_kpair_mem (by simpa only [domain_constructibleHistory] using hβ)).mpr
    (kpair_mem_constructibleHistory.mpr ⟨hβ,rfl⟩)

private theorem orderRow_canonical_iff {R α β : V}
    (hα : IsOrdinal α) (hβ : β ∈ α) :
    (∃ γ B D T Q : V,
      orderRowCondition (Q :> T :> D :> B :> γ :>
        ![R,constructibleHierarchy α,α,constructibleHistory α,β])) ↔
      R ∩ (constructibleHierarchy (succ β) ×ˢ constructibleHierarchy (succ β)) =
        godelDefinablePowerSetOrder
          (R ∩ (constructibleHierarchy β ×ˢ constructibleHierarchy β))
          (constructibleHierarchy β) := by
  have hβOrd := hα.of_mem hβ
  have hD : constructibleHierarchy (succ β) =
      transitiveDefinablePowerSet (constructibleHierarchy β) := by
    rw [transitiveDefinablePowerSet_of_transitive (constructibleHierarchy_isTransitive hβOrd),
      constructibleHierarchy_succ hβOrd]
  have hBranch : (succ β = α ∧ constructibleHierarchy (succ β) = constructibleHierarchy α) ∨
      (succ β ∈ α ∧ constructibleHierarchy (succ β) = value (constructibleHistory α) (succ β)) := by
    rcases (IsOrdinal.subset_iff (α := succ β) (β := α)).mp
        (IsOrdinal.succ_subset_of_mem hβ) with h | h
    · exact Or.inl ⟨h,congrArg constructibleHierarchy h⟩
    · exact Or.inr ⟨h,(carrierHistory_value h).symm⟩
  constructor
  · rintro ⟨γ,B,D,T,Q,hγ,hB,hBranch',hT,hQ,hDef,hOrder⟩
    change γ = succ β at hγ
    change B = value (constructibleHistory α) β at hB
    rw [carrierHistory_value hβ] at hB
    subst γ; subst B
    have hD' : D = constructibleHierarchy (succ β) := by
      change (succ β = α ∧ D = constructibleHierarchy α) ∨
        (succ β ∈ α ∧ D = value (constructibleHistory α) (succ β)) at hBranch'
      rcases hBranch' with ⟨hγ,hD'⟩ | ⟨hγ,hD'⟩
      · exact hD'.trans (congrArg constructibleHierarchy hγ.symm)
      · exact hD'.trans (carrierHistory_value hγ)
    subst D
    exact hQ.symm.trans (hOrder.trans (congrArg
      (fun T ↦ godelDefinablePowerSetOrder T (constructibleHierarchy β)) hT))
  · intro h
    exact ⟨succ β,constructibleHierarchy β,constructibleHierarchy (succ β),
      R ∩ (constructibleHierarchy β ×ˢ constructibleHierarchy β),
      R ∩ (constructibleHierarchy (succ β) ×ˢ constructibleHierarchy (succ β)),
      rfl, (carrierHistory_value hβ).symm,hBranch,rfl,rfl,hD,h⟩

private theorem orderRow_local_canonical_iff {M R α β : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (hα : IsOrdinal α) (hβ : β ∈ α) (hR : R ∈ M)
    (hA : constructibleHierarchy α ∈ M) (hαM : α ∈ M)
    (hf : constructibleHistory α ∈ M) :
    evalInSet M ![R,constructibleHierarchy α,α,constructibleHistory α,β]
      Empty.elim localConstructibleOrderRowFormula ↔
      R ∩ (constructibleHierarchy (succ β) ×ˢ constructibleHierarchy (succ β)) =
        godelDefinablePowerSetOrder
          (R ∩ (constructibleHierarchy β ×ˢ constructibleHierarchy β))
          (constructibleHierarchy β) := by
  have hβM := hTrans.transitive α hαM β hβ
  rw [orderRow_local_iff hTrans hM hEmpty hNext _
    (by intro i; fin_cases i <;> assumption)]
  constructor
  · rintro ⟨γ,_hγ,B,_hB,D,_hD,T,_hT,Q,_hQ,h⟩
    exact (orderRow_canonical_iff hα hβ).mp ⟨γ,B,D,T,Q,h⟩
  · intro h
    obtain ⟨γ,B,D,T,Q,hCond⟩ := (orderRow_canonical_iff hα hβ).mpr h
    have hAccept := hCond
    obtain ⟨hγ,hB,hBranch,hT,hQ,_hDef,_hOrder⟩ := hCond
    change γ = succ β at hγ
    change B = value (constructibleHistory α) β at hB
    have hγM : γ ∈ M := by
      rw [hγ]
      exact hM.insert hβM hβM
    have hBM : B ∈ M := by
      rw [hB]
      exact hM.localValue hTrans hf (by simpa only [domain_constructibleHistory] using hβ)
    have hDM : D ∈ M := by
      rcases hBranch with ⟨_hγ,hD⟩ | ⟨hγ,hD⟩
      · change D = constructibleHierarchy α at hD
        rw [hD]
        exact hA
      · change D = value (constructibleHistory α) γ at hD
        rw [hD]
        exact hM.localValue hTrans hf (by simpa only [domain_constructibleHistory] using hγ)
    have hTM : T ∈ M := by
      change T = R ∩ (B ×ˢ B) at hT
      rw [hT]
      exact hM.inter hR (hM.prod hBM hBM)
    have hQM : Q ∈ M := by
      change Q = R ∩ (D ×ˢ D) at hQ
      rw [hQ]
      exact hM.inter hR (hM.prod hDM hDM)
    exact ⟨γ,hγM,B,hBM,D,hDM,T,hTM,Q,hQM,hAccept⟩

private theorem orderHistory_unique {α f : V} (hα : IsOrdinal α)
    (hf : IsOrdinal.IsRecursionFunctionGraph
      (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) α f) :
    f = constructibleHistory α :=
  IsOrdinal.isRecursionFunctionGraph_unique_on
    (F := IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet)
    (α := ⟨α,hα⟩) hf (constructibleHistory_recursionGraph hα)

private theorem orderBody_eval (e : Fin 4 → V) :
    V ⊧/e localConstructibleOrderBodyFormula ↔
      IsOrdinal.IsRecursionFunctionGraph
        (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) (e 3) (e 0) ∧
      e 1 = e 1 ∩ (e 2 ×ˢ e 2) ∧
        ∀ β ∈ e 3, V ⊧/![e 1,e 2,e 3,e 0,β] localConstructibleOrderRowFormula := by
  have hHistory : V ⊧/e
      ((levyRecursionHistoryFormula localConstructibleStepFormula).subst ![#0,#3]) ↔
      IsOrdinal.IsRecursionFunctionGraph
        (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) (e 3) (e 0) := by
    rw [orderSubst_eval _ _ e ![e 0,e 3] (by intro i; fin_cases i <;> rfl)]
    exact eval_levyRecursionHistoryFormula localConstructibleStepFormula _ Empty.elim
      (fun w ↦ eval_localConstructibleStepFormula w Empty.elim) ![e 0,e 3]
  have hRow (β : V) : V ⊧/(β :> e)
      (localConstructibleOrderRowFormula.subst ![#2,#3,#4,#1,#0]) ↔
      V ⊧/![e 1,e 2,e 3,e 0,β] localConstructibleOrderRowFormula := by
    exact orderSubst_eval _ _ (β :> e) ![e 1,e 2,e 3,e 0,β]
      (by intro i; fin_cases i <;> rfl)
  simp only [localConstructibleOrderBodyFormula,LogicalConnective.HomClass.map_and,
    hHistory,eval_boundedRelationRestrictionGraph,eval_membershipBall,Semiterm.val_bvar,hRow]
  rfl

private theorem orderBody_local {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleOrderBodyFormula ↔
      IsOrdinal.IsRecursionFunctionGraph
        (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) (e 3) (e 0) ∧
      e 1 = e 1 ∩ (e 2 ×ˢ e 2) ∧
        ∀ β ∈ e 3, evalInSet M ![e 1,e 2,e 3,e 0,β]
          Empty.elim localConstructibleOrderRowFormula := by
  have hHistory : evalInSet M e Empty.elim
      ((levyRecursionHistoryFormula localConstructibleStepFormula).subst ![#0,#3]) ↔
      IsOrdinal.IsRecursionFunctionGraph
        (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) (e 3) (e 0) := by
    rw [orderSubst_local _ _ e he ![e 0,e 3] (by intro i; fin_cases i <;> rfl)]
    exact evalInSet_localConstructibleHistoryFormula hTrans hM hEmpty ![e 0,e 3]
      (by intro i; fin_cases i <;> exact he _)
  have hSupport : evalInSet M e Empty.elim (boundedRelationRestrictionGraph #1 #1 #2) ↔
      e 1 = e 1 ∩ (e 2 ×ˢ e 2) := by
    rw [orderLocalBounded hTrans (boundedRelationRestrictionGraph_membershipBounded _ _ _) e he,
      eval_boundedRelationRestrictionGraph]
    rfl
  have hRow (β : V) (hβ : β ∈ e 3) :
      evalInSet M (β :> e) Empty.elim
        (localConstructibleOrderRowFormula.subst ![#2,#3,#4,#1,#0]) ↔
      evalInSet M ![e 1,e 2,e 3,e 0,β] Empty.elim localConstructibleOrderRowFormula := by
    exact orderSubst_local _ _ (β :> e)
      (Fin.cases (hTrans.transitive _ (he 3) β hβ) he)
      ![e 1,e 2,e 3,e 0,β] (by intro i; fin_cases i <;> rfl)
  rw [localConstructibleOrderBodyFormula,evalInSet_and_iff,hHistory,
    evalInSet_and_iff,hSupport,evalInSet_membershipBall hTrans e he]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  exact forall₂_congr hRow

/-- The sparse fixed formula has the same actual ordinal/order graph as
the pre-existing canonical construction. No well-order premise is added. -/
theorem eval_localConstructibleOrderFormula (e : Fin 3 → V) :
    V ⊧/e localConstructibleOrderFormula ↔
      IsOrdinal (e 2) ∧ e 1 = constructibleHierarchy (e 2) ∧
        e 0 = constructibleWellOrder (e 2) := by
  have hHierarchy : V ⊧/e (localConstructibleHierarchyFormula.subst ![#1,#2]) ↔
      IsOrdinal (e 2) ∧ e 1 = constructibleHierarchy (e 2) := by
    rw [orderSubst_eval _ _ e ![e 1,e 2] (by intro i; fin_cases i <;> rfl)]
    exact eval_localConstructibleHierarchyFormula ![e 1,e 2] Empty.elim
  simp only [localConstructibleOrderFormula,LogicalConnective.HomClass.map_and,
    hHierarchy,Semiformula.eval_ex,orderBody_eval]
  constructor
  · rintro ⟨⟨hα,hA⟩,f,hf,hSupport,hRows⟩
    change IsOrdinal.IsRecursionFunctionGraph
      (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) (e 2) f at hf
    change e 0 = e 0 ∩ (e 1 ×ˢ e 1) at hSupport
    have hfEq := orderHistory_unique hα hf
    have hSteps : HasConstructibleOrderSuccessorRestrictions (e 0) (e 2) := by
      intro β hβ
      have h := hRows β hβ
      change V ⊧/![e 0,e 1,e 2,f,β] localConstructibleOrderRowFormula at h
      rw [hA,hfEq,localConstructibleOrderRowFormula] at h
      simp only [Semiformula.eval_ex,orderRowBody_eval] at h
      exact (orderRow_canonical_iff hα hβ).mp h
    refine ⟨hα,hA,(eq_constructibleWellOrder_iff_successorRestrictions hα).mpr ⟨?_,hSteps⟩⟩
    intro p hp
    rw [hA] at hSupport
    exact (mem_inter_iff.mp (hSupport ▸ hp)).2
  · rintro ⟨hα,hA,hR⟩
    refine ⟨⟨hα,hA⟩,constructibleHistory (e 2),constructibleHistory_recursionGraph hα,?_,?_⟩
    · change e 0 = e 0 ∩ (e 1 ×ˢ e 1)
      rw [hA,hR,constructibleWellOrder_restriction hα hα (subset_refl _)]
    · intro β hβ
      change V ⊧/![e 0,e 1,e 2,constructibleHistory (e 2),β] localConstructibleOrderRowFormula
      rw [hA,localConstructibleOrderRowFormula]
      simp only [Semiformula.eval_ex,orderRowBody_eval]
      apply (orderRow_canonical_iff hα hβ).mpr
      rw [hR]
      exact constructibleWellOrder_successorRestrictions hα β hβ

/-- Local soundness uses concrete primitive and finite-round closure,
not an assumption that the ambient carrier is a ZF model. -/
theorem evalInSet_localConstructibleOrderFormula_sound {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleOrderFormula →
      IsOrdinal (e 2) ∧ e 1 = constructibleHierarchy (e 2) ∧
        e 0 = constructibleWellOrder (e 2) := by
  intro h
  obtain ⟨hHierarchy,hBody⟩ := (evalInSet_and_iff _ _ _ _ _).mp h
  rw [orderSubst_local _ _ e he ![e 1,e 2] (by intro i; fin_cases i <;> rfl)] at hHierarchy
  obtain ⟨hα,hA⟩ := evalInSet_localConstructibleHierarchyFormula_sound hTrans hM hEmpty
    ![e 1,e 2] (by intro i; fin_cases i <;> exact he _) hHierarchy
  change IsOrdinal (e 2) at hα
  change e 1 = constructibleHierarchy (e 2) at hA
  obtain ⟨f,hfM,hBody⟩ := (evalInSet_exs_iff _ _ _ _).mp hBody
  obtain ⟨hf,hSupport,hRows⟩ := (orderBody_local hTrans hM hEmpty _ (Fin.cases hfM he)).mp hBody
  have hfEq := orderHistory_unique hα hf
  change f = constructibleHistory (e 2) at hfEq
  have hAM : constructibleHierarchy (e 2) ∈ M := hA ▸ he 1
  have hHistory : constructibleHistory (e 2) ∈ M := hfEq ▸ hfM
  have hSteps : HasConstructibleOrderSuccessorRestrictions (e 0) (e 2) := by
    intro β hβ
    have h := hRows β hβ
    change evalInSet M ![e 0,e 1,e 2,f,β] Empty.elim localConstructibleOrderRowFormula at h
    rw [hA,hfEq] at h
    exact (orderRow_local_canonical_iff hTrans hM hEmpty hNext hα hβ
      (he 0) hAM (he 2) hHistory).mp h
  refine ⟨hα,hA,(eq_constructibleWellOrder_iff_successorRestrictions hα).mpr ⟨?_,hSteps⟩⟩
  intro p hp
  change e 0 = e 0 ∩ (e 1 ×ˢ e 1) at hSupport
  rw [hA] at hSupport
  exact (mem_inter_iff.mp (hSupport ▸ hp)).2

/-- Completeness only names the carrier history. In particular it does
not collect any of the earlier canonical order relations. -/
theorem evalInSet_localConstructibleOrderFormula {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ M)
    (hHistory : IsOrdinal (e 2) → constructibleHistory (e 2) ∈ M) :
    evalInSet M e Empty.elim localConstructibleOrderFormula ↔
      IsOrdinal (e 2) ∧ e 1 = constructibleHierarchy (e 2) ∧
        e 0 = constructibleWellOrder (e 2) := by
  constructor
  · exact evalInSet_localConstructibleOrderFormula_sound hTrans hM hEmpty hNext e he
  · rintro ⟨hα,hA,hR⟩
    have hf := hHistory hα
    apply (evalInSet_and_iff _ _ _ _ _).mpr
    refine ⟨?_,?_⟩
    · rw [orderSubst_local _ _ e he ![e 1,e 2] (by intro i; fin_cases i <;> rfl)]
      exact (evalInSet_localConstructibleHierarchyFormula hTrans hM hEmpty
        ![e 1,e 2] (by intro i; fin_cases i <;> exact he _) hf).mpr ⟨hα,hA⟩
    · apply (evalInSet_exs_iff _ _ _ _).mpr
      refine ⟨constructibleHistory (e 2),hf,?_⟩
      apply (orderBody_local hTrans hM hEmpty _ (Fin.cases hf he)).mpr
      refine ⟨constructibleHistory_recursionGraph hα,?_,?_⟩
      · change e 0 = e 0 ∩ (e 1 ×ˢ e 1)
        rw [hA,hR,constructibleWellOrder_restriction hα hα (subset_refl _)]
      · intro β hβ
        change evalInSet M ![e 0,e 1,e 2,constructibleHistory (e 2),β]
          Empty.elim localConstructibleOrderRowFormula
        rw [hA]
        apply (orderRow_local_canonical_iff hTrans hM hEmpty hNext hα hβ
          (he 0) (hA ▸ he 1) (he 2) hf).mpr
        rw [hR]
        exact constructibleWellOrder_successorRestrictions hα β hβ

/-- Every nonzero limit L stage recognizes named candidate orders
correctly, including L_omega. The actual order is not asserted to be a
member before it has been named as an input parameter. -/
theorem evalInSet_localConstructibleOrderFormula_constructibleHierarchy_limit
    {δ : V} (hδ : IsLimitOrdinal δ) (e : Fin 3 → V)
    (he : ∀ i, e i ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) e Empty.elim localConstructibleOrderFormula ↔
      IsOrdinal (e 2) ∧ e 1 = constructibleHierarchy (e 2) ∧
        e 0 = constructibleWellOrder (e 2) := by
  have hClosed := constructibleHierarchy_limit_godelClosed hδ
  have hEmpty : (∅ : V) ∈ constructibleHierarchy δ := by
    simpa only [zero_def] using
      (ordinal_mem_constructibleHierarchy_iff hδ.1 IsOrdinal.zero).mpr
        (hδ.omega_subset 0 zero_mem_ω)
  apply evalInSet_localConstructibleOrderFormula
    (constructibleHierarchy_isTransitive hδ.1) hClosed hEmpty
    (fun X hX ↦ godelClosureStep_mem_constructibleHierarchy_limit hδ hX) e he
  intro hα
  exact constructibleHistory_mem_constructibleHierarchy_limit hδ
    ((ordinal_mem_constructibleHierarchy_iff hδ.1 hα).mp (he 2))

/-- Ambient projection is the actual original canonical-order graph. -/
theorem eval_localConstructibleWellOrderFormula (e : Fin 2 → V) :
    V ⊧/e localConstructibleWellOrderFormula ↔
      IsOrdinal (e 1) ∧ e 0 = constructibleWellOrder (e 1) := by
  have hAt (A : V) : V ⊧/(A :> e)
      (localConstructibleOrderFormula.subst ![#1,#0,#2]) ↔
      IsOrdinal (e 1) ∧ A = constructibleHierarchy (e 1) ∧
        e 0 = constructibleWellOrder (e 1) := by
    rw [orderSubst_eval _ _ (A :> e) ![e 0,A,e 1] (by intro i; fin_cases i <;> rfl)]
    exact eval_localConstructibleOrderFormula ![e 0,A,e 1]
  simp only [localConstructibleWellOrderFormula,Semiformula.eval_ex,hAt]
  exact ⟨fun ⟨_,hα,_,hR⟩ ↦ ⟨hα,hR⟩,
    fun ⟨hα,hR⟩ ↦ ⟨constructibleHierarchy (e 1),hα,rfl,hR⟩⟩

/-- Soundness does not infer local availability of an unnamed actual
stage carrier or actual canonical relation. -/
theorem evalInSet_localConstructibleWellOrderFormula_sound {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleWellOrderFormula →
      IsOrdinal (e 1) ∧ e 0 = constructibleWellOrder (e 1) := by
  intro h
  obtain ⟨A,hA,h⟩ := (evalInSet_exs_iff _ _ _ _).mp h
  rw [orderSubst_local _ _ (A :> e) (Fin.cases hA he)
    ![e 0,A,e 1] (by intro i; fin_cases i <;> rfl)] at h
  obtain ⟨hα,_hA,hR⟩ := evalInSet_localConstructibleOrderFormula_sound
    hTrans hM hEmpty hNext ![e 0,A,e 1]
      (by intro i; fin_cases i; exact he 0; exact hA; exact he 1) h
  exact ⟨hα,hR⟩

/-- The two explicit availability premises concern carriers and their
carrier-only histories, not order values. -/
theorem evalInSet_localConstructibleWellOrderFormula {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ M)
    (hCarrier : IsOrdinal (e 1) → constructibleHierarchy (e 1) ∈ M)
    (hHistory : IsOrdinal (e 1) → constructibleHistory (e 1) ∈ M) :
    evalInSet M e Empty.elim localConstructibleWellOrderFormula ↔
      IsOrdinal (e 1) ∧ e 0 = constructibleWellOrder (e 1) := by
  constructor
  · exact evalInSet_localConstructibleWellOrderFormula_sound hTrans hM hEmpty hNext e he
  · rintro ⟨hα,hR⟩
    apply (evalInSet_exs_iff _ _ _ _).mpr
    refine ⟨constructibleHierarchy (e 1),hCarrier hα,?_⟩
    rw [orderSubst_local _ _ (constructibleHierarchy (e 1) :> e)
      (Fin.cases (hCarrier hα) he) ![e 0,constructibleHierarchy (e 1),e 1]
      (by intro i; fin_cases i <;> rfl)]
    exact (evalInSet_localConstructibleOrderFormula hTrans hM hEmpty hNext
      ![e 0,constructibleHierarchy (e 1),e 1]
      (by intro i; fin_cases i; exact he 0; exact hCarrier hα; exact he 1)
      hHistory).mpr ⟨hα,rfl,hR⟩

/-- Actual limit L stages discharge both carrier/history availability
premises; this is still a relation on named inputs, not local totality. -/
theorem evalInSet_localConstructibleWellOrderFormula_constructibleHierarchy_limit
    {δ : V} (hδ : IsLimitOrdinal δ) (e : Fin 2 → V)
    (he : ∀ i, e i ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) e Empty.elim localConstructibleWellOrderFormula ↔
      IsOrdinal (e 1) ∧ e 0 = constructibleWellOrder (e 1) := by
  have hClosed := constructibleHierarchy_limit_godelClosed hδ
  have hEmpty : (∅ : V) ∈ constructibleHierarchy δ := by
    simpa only [zero_def] using
      (ordinal_mem_constructibleHierarchy_iff hδ.1 IsOrdinal.zero).mpr
        (hδ.omega_subset 0 zero_mem_ω)
  apply evalInSet_localConstructibleWellOrderFormula
    (constructibleHierarchy_isTransitive hδ.1) hClosed hEmpty
    (fun X hX ↦ godelClosureStep_mem_constructibleHierarchy_limit hδ hX) e he
  · intro hα
    exact constructibleHierarchy_mem_of_mem hδ.1
      ((ordinal_mem_constructibleHierarchy_iff hδ.1 hα).mp (he 1))
  · intro hα
    exact constructibleHistory_mem_constructibleHierarchy_limit hδ
      ((ordinal_mem_constructibleHierarchy_iff hδ.1 hα).mp (he 1))

/-- Classification is transferred by uniform global ZF equivalence.
The preceding local correctness proofs are structural and independent
of this classification. -/
theorem localConstructibleOrderFormula_deltaOne :
    IsLevyFormula.{0,v} 𝚺 1 localConstructibleOrderFormula ∧
      IsLevyFormula.{0,v} 𝚷 1 localConstructibleOrderFormula := by
  have hEq : ZFFormulaEquivalent.{0,v}
      (constructibleHierarchyFormula.subst ![#1,#2] ⋏
        constructibleWellOrderFormula.subst ![#0,#2]) localConstructibleOrderFormula := by
    intro W _ _ _ _ e ε
    have hε : ε = Empty.elim := by funext i; exact Empty.elim i
    rw [hε,LogicalConnective.HomClass.map_and]
    rw [orderSubst_eval _ _ e ![e 1,e 2] (by intro i; fin_cases i <;> rfl),
      orderSubst_eval _ _ e ![e 0,e 2] (by intro i; fin_cases i <;> rfl),
      eval_constructibleHierarchyFormula,eval_constructibleWellOrderFormula,
      eval_localConstructibleOrderFormula]
    change ((IsOrdinal (e 2) ∧ e 1 = constructibleHierarchy (e 2)) ∧
      IsOrdinal (e 2) ∧ e 0 = constructibleWellOrder (e 2)) ↔ _
    exact ⟨fun ⟨⟨hα,hA⟩,_hα,hR⟩ ↦ ⟨hα,hA,hR⟩,
      fun ⟨hα,hA,hR⟩ ↦ ⟨⟨hα,hA⟩,hα,hR⟩⟩
  exact ⟨((constructibleHierarchyFormula_deltaOne.1.rew (Rew.subst ![#1,#2])).and
    (constructibleWellOrderFormula_deltaOne.1.rew (Rew.subst ![#0,#2]))).of_equivalent hEq,
    ((constructibleHierarchyFormula_deltaOne.2.rew (Rew.subst ![#1,#2])).and
      (constructibleWellOrderFormula_deltaOne.2.rew (Rew.subst ![#0,#2]))).of_equivalent hEq⟩

/-- The new binary local formula is uniformly equivalent to the earlier
global canonical-order graph, including rejection of nonordinal inputs. -/
theorem localConstructibleWellOrderFormula_zfEquivalent :
    ZFFormulaEquivalent.{0,v} constructibleWellOrderFormula localConstructibleWellOrderFormula := by
  intro W _ _ _ _ e ε
  have hε : ε = Empty.elim := by funext i; exact Empty.elim i
  rw [hε,eval_constructibleWellOrderFormula,eval_localConstructibleWellOrderFormula]

theorem localConstructibleWellOrderFormula_deltaOne :
    IsLevyFormula.{0,v} 𝚺 1 localConstructibleWellOrderFormula ∧
      IsLevyFormula.{0,v} 𝚷 1 localConstructibleWellOrderFormula :=
  ⟨constructibleWellOrderFormula_deltaOne.1.of_equivalent localConstructibleWellOrderFormula_zfEquivalent,
    constructibleWellOrderFormula_deltaOne.2.of_equivalent localConstructibleWellOrderFormula_zfEquivalent⟩

end LO.FirstOrder.SetTheory
