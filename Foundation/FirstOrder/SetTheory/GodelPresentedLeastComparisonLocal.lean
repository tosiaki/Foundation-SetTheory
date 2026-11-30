module

public import Foundation.FirstOrder.SetTheory.GodelPresentedPrimitiveCodeLocal
public import Foundation.FirstOrder.SetTheory.InternalGodelPresentationPoolLocal
public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionDepthCollection
public import Foundation.FirstOrder.SetTheory.InternalGodelIndependentEqualityCollection
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Four alternative code coordinates followed by k,P,H,E,p,l,a,b,t,T,O,W.
This matrix asks for an earlier code in the same full-output fiber. -/
def godelPresentedEarlierCodeMatrix : Semisentence ℒₛₑₜ 16 :=
  godelPresentedPrimitiveFiberFormula.subst ![#4,#5,#6,#7,#8,#0,#1,#2,#3] ⋏
    godelPresentedPrimitiveLtFormula.subst ![#13,#7,#14,#0,#1,#2,#9,#10,#11]

/-- Slots k,P,H,E,p,l,a,b,t,T,O,W. A code is least exactly when it
belongs to the target fiber and there is no strictly earlier code. -/
def godelPresentedLeastCodeFormula : Semisentence ℒₛₑₜ 12 :=
  godelPresentedPrimitiveFiberFormula.subst ![#0,#1,#2,#3,#4,#5,#6,#7,#8] ⋏
    ∼ boundedWitnessBlock 4 #11 godelPresentedEarlierCodeMatrix

/-- Slots p,q,k,P,H,E,T,O,W. The eight witnesses are two primitive
codes; the original previous-round comparison T is supplied. -/
def godelPresentedNewRoundFormula : Semisentence ℒₛₑₜ 9 :=
  boundedWitnessBlock 8 #8
    (godelPresentedLeastCodeFormula.subst ![#10,#11,#12,#13,#8,#0,#1,#2,#3,#14,#15,#16] ⋏
      (godelPresentedLeastCodeFormula.subst ![#10,#11,#12,#13,#9,#4,#5,#6,#7,#14,#15,#16] ⋏
        godelPresentedPrimitiveLtFormula.subst ![#14,#13,#15,#0,#1,#2,#4,#5,#6]))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem evalInSet_presentedSubst_exact {M : V} {n m : ℕ}
    (φ : Semisentence ℒₛₑₜ m) (σ : Fin m → Semiterm ℒₛₑₜ Empty n)
    (e : Fin n → V) (he : ∀ i, e i ∈ M) (u : Fin m → V)
    (hU : ∀ i, (σ i).valm V e Empty.elim = u i) {Q : Prop}
    (hExact : (∀ i, u i ∈ M) → (evalInSet M u Empty.elim φ ↔ Q)) :
    evalInSet M e Empty.elim (φ.subst σ) ↔ Q := by
  have h := evalInSet_closed_subst M φ σ e he
  rw [funext hU] at h
  exact h.trans (hExact (fun i ↦ hU i ▸ closedSetTerm_mem_of_assignment e he (σ i)))

/-- Least-code verification quantifies over a fixed actual witness
container, not an ordered hull or an entire evaluation history. -/
theorem evalInSet_godelPresentedLeastCodeFormula_iff
    {A M H W k p T : V} (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (hH : ∀ n c : V, IsInternalGodelExpression n c → ∀ d : V,
      (⟨d,c⟩ₖ : V) ∈ H ↔ d = internalGodelExpressionDepth c)
    (hP : internalGodelPresentationPool A ⊆ W) (hL : (godelOrderingLabelDomain : V) ⊆ W)
    (c : Fin 4 → V)
    (he : ∀ i, (![k,internalGodelPresentationPool A,H,internalGodelIndependentEqualityQueries A,
      p,c 0,c 1,c 2,c 3,T,godelOrderingLabelOrder,W] : Fin 12 → V) i ∈ M) :
    evalInSet M ![k,internalGodelPresentationPool A,H,internalGodelIndependentEqualityQueries A,
      p,c 0,c 1,c 2,c 3,T,godelOrderingLabelOrder,W] Empty.elim godelPresentedLeastCodeFormula ↔
      IsLeastGodelPresentedPrimitiveCode A k T p c := by
  let P := internalGodelPresentationPool A
  let E := internalGodelIndependentEqualityQueries A
  let O : V := godelOrderingLabelOrder
  let e : Fin 12 → V := ![k,P,H,E,p,c 0,c 1,c 2,c 3,T,O,W]
  have hFirst := evalInSet_presentedSubst_exact godelPresentedPrimitiveFiberFormula
    ![#0,#1,#2,#3,#4,#5,#6,#7,#8] e he ![k,P,H,E,p,c 0,c 1,c 2,c 3]
    (by intro i; fin_cases i <;> rfl)
    (fun hs ↦ evalInSet_godelPresentedPrimitiveFiberFormula_iff hM hHF hH c hs)
  have hEarlier (d : Fin 4 → V) (hd : ∀ i, d i ∈ W) :
      evalInSet M (Matrix.appendr d e) Empty.elim godelPresentedEarlierCodeMatrix ↔
        (IsGodelPresentedPrimitiveCode A k d ∧ (⟨d 3,p⟩ₖ : V) ∈ E) ∧
          godelPresentedPrimitiveCodeLt A T d c := by
    let env := Matrix.appendr d e
    have hs : ∀ i, env i ∈ M :=
      appendr_preserves_predicate d e (fun i ↦ hM.transitive W (he 11) _ (hd i)) he
    have hFiber := evalInSet_presentedSubst_exact godelPresentedPrimitiveFiberFormula
      ![#4,#5,#6,#7,#8,#0,#1,#2,#3] env hs ![k,P,H,E,p,d 0,d 1,d 2,d 3]
      (by intro i; fin_cases i <;> rfl)
      (fun ht ↦ evalInSet_godelPresentedPrimitiveFiberFormula_iff hM hHF hH d ht)
    have hLt := evalInSet_presentedSubst_exact godelPresentedPrimitiveLtFormula
      ![#13,#7,#14,#0,#1,#2,#9,#10,#11] env hs ![T,E,O,d 0,d 1,d 2,c 0,c 1,c 2]
      (by intro i; fin_cases i <;> rfl)
      (fun ht ↦ evalInSet_godelPresentedPrimitiveLtFormula_iff hM d c ht)
    change evalInSet M env Empty.elim godelPresentedEarlierCodeMatrix ↔ _
    exact (evalInSet_and_iff _ _ _ _ _).trans (and_congr hFiber hLt)
  have hNo :
      evalInSet M e Empty.elim (∼ boundedWitnessBlock 4 #11 godelPresentedEarlierCodeMatrix) ↔
        ∀ d : Fin 4 → V, IsGodelPresentedPrimitiveCode A k d →
          (⟨d 3,p⟩ₖ : V) ∈ E → ¬ godelPresentedPrimitiveCodeLt A T d c := by
    rw [evalInSet_neg_iff e he,
      evalInSet_boundedWitnessBlock (m := 4) hM #11 godelPresentedEarlierCodeMatrix e he]
    change (¬ ∃ d : Fin 4 → V, (∀ i, d i ∈ W) ∧
      evalInSet M (Matrix.appendr d e) Empty.elim godelPresentedEarlierCodeMatrix) ↔ _
    constructor
    · intro h d hd hf hlt
      have hs := hd.coords_mem_of_cover hP hL
      exact h ⟨d,hs,(hEarlier d hs).mpr ⟨⟨hd,hf⟩,hlt⟩⟩
    · rintro h ⟨d,hs,hφ⟩
      obtain ⟨⟨hd,hf⟩,hlt⟩ := (hEarlier d hs).mp hφ
      exact h d hd hf hlt
  change evalInSet M e Empty.elim godelPresentedLeastCodeFormula ↔ _
  rw [godelPresentedLeastCodeFormula,evalInSet_and_iff,hFirst,hNo,
    IsLeastGodelPresentedPrimitiveCode,IsLeastLiftedFiberCode]
  exact and_assoc

theorem evalInSet_godelPresentedNewRoundFormula_iff
    {A M H W p q k T : V} (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (hH : ∀ n c : V, IsInternalGodelExpression n c → ∀ d : V,
      (⟨d,c⟩ₖ : V) ∈ H ↔ d = internalGodelExpressionDepth c)
    (hP : internalGodelPresentationPool A ⊆ W) (hL : (godelOrderingLabelDomain : V) ⊆ W)
    (he : ∀ i, (![p,q,k,internalGodelPresentationPool A,H,internalGodelIndependentEqualityQueries A,
      T,godelOrderingLabelOrder,W] : Fin 9 → V) i ∈ M) :
    evalInSet M ![p,q,k,internalGodelPresentationPool A,H,internalGodelIndependentEqualityQueries A,
      T,godelOrderingLabelOrder,W] Empty.elim godelPresentedNewRoundFormula ↔
      godelPresentedNewRoundLt A k T p q := by
  let P := internalGodelPresentationPool A
  let E := internalGodelIndependentEqualityQueries A
  let O : V := godelOrderingLabelOrder
  let e : Fin 9 → V := ![p,q,k,P,H,E,T,O,W]
  let ψ : Semisentence ℒₛₑₜ 17 :=
    godelPresentedLeastCodeFormula.subst ![#10,#11,#12,#13,#8,#0,#1,#2,#3,#14,#15,#16] ⋏
      (godelPresentedLeastCodeFormula.subst ![#10,#11,#12,#13,#9,#4,#5,#6,#7,#14,#15,#16] ⋏
        godelPresentedPrimitiveLtFormula.subst ![#14,#13,#15,#0,#1,#2,#4,#5,#6])
  have hAt (c d : Fin 4 → V) (hc : ∀ i, c i ∈ W) (hd : ∀ i, d i ∈ W) :
      evalInSet M (Matrix.appendr (Matrix.appendr c d) e) Empty.elim ψ ↔
        IsLeastGodelPresentedPrimitiveCode A k T p c ∧
          IsLeastGodelPresentedPrimitiveCode A k T q d ∧ godelPresentedPrimitiveCodeLt A T c d := by
    let env := Matrix.appendr (Matrix.appendr c d) e
    have hw := appendr_preserves_predicate c d hc hd
    have hs : ∀ i, env i ∈ M := appendr_preserves_predicate _ e
      (fun i ↦ hM.transitive W (he 8) _ (hw i)) he
    have hLeft := evalInSet_presentedSubst_exact godelPresentedLeastCodeFormula
      ![#10,#11,#12,#13,#8,#0,#1,#2,#3,#14,#15,#16] env hs
      ![k,P,H,E,p,c 0,c 1,c 2,c 3,T,O,W] (by intro i; fin_cases i <;> rfl)
      (fun ht ↦ evalInSet_godelPresentedLeastCodeFormula_iff hM hHF hH hP hL c ht)
    have hRight := evalInSet_presentedSubst_exact godelPresentedLeastCodeFormula
      ![#10,#11,#12,#13,#9,#4,#5,#6,#7,#14,#15,#16] env hs
      ![k,P,H,E,q,d 0,d 1,d 2,d 3,T,O,W] (by intro i; fin_cases i <;> rfl)
      (fun ht ↦ evalInSet_godelPresentedLeastCodeFormula_iff hM hHF hH hP hL d ht)
    have hLt := evalInSet_presentedSubst_exact godelPresentedPrimitiveLtFormula
      ![#14,#13,#15,#0,#1,#2,#4,#5,#6] env hs
      ![T,E,O,c 0,c 1,c 2,d 0,d 1,d 2] (by intro i; fin_cases i <;> rfl)
      (fun ht ↦ evalInSet_godelPresentedPrimitiveLtFormula_iff hM c d ht)
    change evalInSet M env Empty.elim ψ ↔ _
    simp only [ψ,evalInSet_and_iff,hLeft,hRight,hLt]
  change evalInSet M e Empty.elim (boundedWitnessBlock 8 #8 ψ) ↔ _
  rw [evalInSet_boundedWitnessBlock (m := 8) hM #8 ψ e he]
  change (∃ w : Fin 8 → V, (∀ i, w i ∈ W) ∧ evalInSet M (Matrix.appendr w e) Empty.elim ψ) ↔
    godelPresentedNewRoundLt A k T p q
  constructor
  · rintro ⟨w,hw,hφ⟩
    let c : Fin 4 → V := ![w 0,w 1,w 2,w 3]
    let d : Fin 4 → V := ![w 4,w 5,w 6,w 7]
    have hc : ∀ i, c i ∈ W := by intro i; fin_cases i <;> apply hw
    have hd : ∀ i, d i ∈ W := by intro i; fin_cases i <;> apply hw
    have hEnv : Matrix.appendr c d = w := by
      funext i
      fin_cases i <;> rfl
    rw [← hEnv] at hφ
    exact ⟨c,d,(hAt c d hc hd).mp hφ⟩
  · rintro ⟨c,d,hc,hd,hlt⟩
    have hCW := hc.1.coords_mem_of_cover hP hL
    have hDW := hd.1.coords_mem_of_cover hP hL
    exact ⟨Matrix.appendr c d,appendr_preserves_predicate c d hCW hDW,
      (hAt c d hCW hDW).mpr ⟨hc,hd,hlt⟩⟩

private theorem presentedLabelDomain_mem_hf :
    (godelOrderingLabelDomain : V) ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.prod_mem_cumulativeHierarchy
    (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 5))
    (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 2))

private theorem presentedLabelOrder_mem_hf :
    (godelOrderingLabelOrder : V) ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy presentedLabelDomain_mem_hf presentedLabelDomain_mem_hf)
    godelOrderingLabelOrder_isWellOrderOn.1.subset_prod

/-- All support sets for one round are available at advance nine.
Only the supplied previous-round comparison T is an extra premise. -/
theorem evalInSet_godelPresentedNewRoundFormula_of_advance_nine_subset
    {α M p q k T : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M)
    (hk : k ∈ (ω : V)) (hT : T ∈ M)
    (hp : p ∈ internalGodelPresentationPool (constructibleHierarchy α))
    (hq : q ∈ internalGodelPresentationPool (constructibleHierarchy α)) :
    evalInSet M
      ![p,q,k,internalGodelPresentationPool (constructibleHierarchy α),
        internalGodelExpressionDepthTable,internalGodelIndependentEqualityQueries (constructibleHierarchy α),
        T,godelOrderingLabelOrder,constructibleHierarchy (constructibleStageAdvance α 5)]
      Empty.elim godelPresentedNewRoundFormula ↔
      godelPresentedNewRoundLt (constructibleHierarchy α) k T p q := by
  let A := constructibleHierarchy α
  let W := constructibleHierarchy (constructibleStageAdvance α 5)
  have hUp {j : ℕ} (hj : j ≤ 9) :
      constructibleHierarchy (constructibleStageAdvance α j) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hj) hBound
  have hHFA := cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω
  have hHF : cumulativeHierarchy (ω : V) ⊆ M :=
    subset_trans hHFA (hUp (show 0 ≤ 9 by decide))
  have hPool : internalGodelPresentationPool A ∈ M :=
    hUp (show 6 ≤ 9 by decide) _ (internalGodelPresentationPool_mem_constructibleHierarchy_advance_six hα hω)
  have hW : W ∈ M := hUp (show 6 ≤ 9 by decide) _
    (constructibleHierarchy_mem_succ (constructibleStageAdvance_isOrdinal hα 5))
  have hDepth : (internalGodelExpressionDepthTable : V) ∈ M :=
    hUp (show 1 ≤ 9 by decide) _ (internalGodelExpressionDepthTable_mem_constructibleHierarchy_succ hα hω)
  have hE : internalGodelIndependentEqualityQueries A ∈ M :=
    hBound _ (internalGodelIndependentEqualityQueries_mem_constructibleHierarchy_advance_nine hα hω)
  have hLCover : (godelOrderingLabelDomain : V) ⊆ W := by
    intro x hx
    apply constructibleHierarchy_advance_mono hα (show 0 ≤ 5 by decide)
    exact hHFA x ((cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive _
      presentedLabelDomain_mem_hf x hx)
  apply evalInSet_godelPresentedNewRoundFormula_iff hM hHF
    (fun _ _ hc d ↦ internalGodelExpressionDepthTable_code_iff hc d)
    (internalGodelPresentationPool_subset_constructibleHierarchy_advance_five hα hω) hLCover
  intro i
  fin_cases i
  · exact hM.transitive _ hPool _ hp
  · exact hM.transitive _ hPool _ hq
  · exact hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hk)
  · exact hPool
  · exact hDepth
  · exact hE
  · exact hT
  · exact hHF _ presentedLabelOrder_mem_hf
  · exact hW

/-- Local same-depth comparison agrees exactly with the original
hull order when T is an exact comparison of the preceding round.
No set of intervening original hull values is a formula parameter. -/
theorem evalInSet_godelPresentedNewRoundFormula_iff_hullOrder_of_advance_nine_subset
    {α M p q k T R : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M)
    (hk : k ∈ (ω : V)) (hT : T ∈ M)
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hPull : IsGodelRoundOrderPullback (constructibleHierarchy α) k T
      (kpair.π₂ (godelOrderingState R (constructibleHierarchy α ∪ {constructibleHierarchy α}) k)))
    (hp : p ∈ internalGodelPresentationPool (constructibleHierarchy α))
    (hq : q ∈ internalGodelPresentationPool (constructibleHierarchy α))
    (hx : godelPresentationValue (constructibleHierarchy α) p ∈
      godelOrderingNew (godelClosureStage (constructibleHierarchy α ∪ {constructibleHierarchy α}) k))
    (hy : godelPresentationValue (constructibleHierarchy α) q ∈
      godelOrderingNew (godelClosureStage (constructibleHierarchy α ∪ {constructibleHierarchy α}) k)) :
    evalInSet M
      ![p,q,k,internalGodelPresentationPool (constructibleHierarchy α),
        internalGodelExpressionDepthTable,internalGodelIndependentEqualityQueries (constructibleHierarchy α),
        T,godelOrderingLabelOrder,constructibleHierarchy (constructibleStageAdvance α 5)]
      Empty.elim godelPresentedNewRoundFormula ↔
      (⟨godelPresentationValue (constructibleHierarchy α) p,
        godelPresentationValue (constructibleHierarchy α) q⟩ₖ : V) ∈
        godelOrderingHullOrder R (constructibleHierarchy α ∪ {constructibleHierarchy α}) :=
  (evalInSet_godelPresentedNewRoundFormula_of_advance_nine_subset hα hω hM hBound hk hT hp hq).trans
    (godelPresentedNewRoundLt_iff_hullOrder hk hR hPull hp hq hx hy)

end LO.FirstOrder.SetTheory
