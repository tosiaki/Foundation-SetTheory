module

public import Foundation.FirstOrder.SetTheory.InternalGodelFullOutputEqualityCollection
public import Foundation.FirstOrder.SetTheory.BoundedSetCodeExpr
public import Foundation.FirstOrder.SetTheory.InternalGodelLocalEvaluation
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Literal pullback construction. Environment is
r,dv,d,var0,v,c,n,nc,z,A. No semantic predicate occurs in this graph. -/
def boundedInternalGodelSubsetQueryReduction : Semisentence ℒₛₑₜ 10 :=
  boundedKPairGraph #7 #6 #5 ⋏ boundedKPairGraph #8 #7 #4 ⋏
    boundedSetCodeExprGraph (.pair .empty .empty) #3 ⋏
    boundedGodelBinaryConstructor (4 : Fin 5) #2 #5 #3 ⋏
    boundedKPairGraph #1 #2 #4 ⋏ boundedKPairGraph #0 #7 #1

theorem boundedInternalGodelSubsetQueryReduction_membershipBounded :
    IsMembershipBounded boundedInternalGodelSubsetQueryReduction :=
  .and (boundedKPairGraph_membershipBounded _ _ _)
    (.and (boundedKPairGraph_membershipBounded _ _ _)
      (.and (boundedSetCodeExprGraph_membershipBounded _ _)
        (.and (boundedGodelBinaryConstructor_membershipBounded _ _ _ _)
          (.and (boundedKPairGraph_membershipBounded _ _ _)
            (boundedKPairGraph_membershipBounded _ _ _)))))

/-- z,A: construct the comparison c = c intersection Var0 and invoke
the guarded local equality-query checker. It does not use the collected
equality relation as a parameter of a later stage. -/
def internalGodelFullOutputSubsetQueryFormula : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰
    (boundedInternalGodelSubsetQueryReduction ⋏
      internalGodelFullOutputEqualityQueryFormula.subst ![#0,#9])

theorem internalGodelFullOutputSubsetQueryFormula_sigmaOne :
    IsLevyFormula 𝚺 1 internalGodelFullOutputSubsetQueryFormula :=
  (((IsLevyFormula.of_bounded 𝚺 boundedInternalGodelSubsetQueryReduction_membershipBounded).of_zero).and
    (internalGodelFullOutputEqualityQueryFormula_sigmaOne.rew (Rew.subst ![#0,#9]))).exs.exs.exs.exs.exs.exs.exs.exs

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def internalGodelSubsetQuery (n c v : V) : V := ⟨⟨n,c⟩ₖ,v⟩ₖ

instance internalGodelSubsetQuery.definable : ℒₛₑₜ-function₃[V] internalGodelSubsetQuery := by
  unfold internalGodelSubsetQuery
  exact Language.DefinableFunction₂.comp (F := kpair)
    (Language.DefinableFunction₂.comp (F := kpair) (.projection 0) (.projection 1)) (.projection 2)

/-- Grammar and the actual original assignment are part of the query,
not inferred from truth or from an arbitrary row code. -/
def IsInternalGodelFullOutputSubsetQuery (A z : V) : Prop :=
  ∃ n c v : V, z = internalGodelSubsetQuery n c v ∧
    IsInternalGodelExpression (succ n) c ∧ IsInternalAssignment A n v ∧
      internalGodelEval (internalGodelInputAssignment A n v) c ⊆ A

instance IsInternalGodelFullOutputSubsetQuery.definable :
    ℒₛₑₜ-relation[V] (IsInternalGodelFullOutputSubsetQuery (V := V)) := by
  unfold IsInternalGodelFullOutputSubsetQuery
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.exs
  have hRow : Language.Definable ℒₛₑₜ (fun w : Fin 5 → V ↦
      w 4 = internalGodelSubsetQuery (w 2) (w 1) (w 0)) :=
    Language.DefinableRel.comp (P := Eq) (.projection 4)
      (Language.DefinableFunction₃.comp (F := internalGodelSubsetQuery)
        (.projection 2) (.projection 1) (.projection 0))
  have hC : Language.Definable ℒₛₑₜ (fun w : Fin 5 → V ↦
      IsInternalGodelExpression (succ (w 2)) (w 1)) :=
    Language.DefinableRel.comp (P := IsInternalGodelExpression)
      (Language.DefinableFunction₁.comp (F := succ) (.projection 2)) (.projection 1)
  have hv : Language.Definable ℒₛₑₜ (fun w : Fin 5 → V ↦
      IsInternalAssignment (w 3) (w 2) (w 0)) := by definability
  have hInput : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 5 → V ↦
      internalGodelInputAssignment (w 3) (w 2) (w 0)) :=
    Language.DefinableFunction₃.comp (F := internalGodelInputAssignment)
      (.projection 3) (.projection 2) (.projection 0)
  have hSub := Language.DefinableRel.comp (P := fun a b : V ↦ a ⊆ b)
    (Language.DefinableFunction₂.comp (F := internalGodelEval) hInput (.projection 1))
    (.projection 3)
  exact hRow.and (hC.and (hv.and hSub))

/-- The whole relation is bounded by HF syntax paired with actual
native finite assignments. The predicate is an ambient definable set
predicate; its local interpretation is proved by the literal checker. -/
noncomputable def internalGodelFullOutputSubsetQueries (A : V) : V :=
  sep (cumulativeHierarchy (ω : V) ×ˢ internalFiniteAssignments A)
    (IsInternalGodelFullOutputSubsetQuery A) (by definability)

theorem mem_internalGodelFullOutputSubsetQueries_iff {A z : V} :
    z ∈ internalGodelFullOutputSubsetQueries A ↔ IsInternalGodelFullOutputSubsetQuery A z := by
  rw [internalGodelFullOutputSubsetQueries,mem_sep_iff]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_,h⟩
    obtain ⟨n,c,v,rfl,hc,hv,_hSub⟩ := h
    exact mem_prod_iff.mpr ⟨⟨n,c⟩ₖ,
      isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        (mem_cumulativeHierarchy_omega_of_mem_omega hv.1)
        (internalGodelExpression_mem_cumulativeHierarchy_omega hc),
      v,hv.mem_internalFiniteAssignments,rfl⟩

instance internalGodelFullOutputSubsetQueries.membership_definable :
    ℒₛₑₜ-relation[V] (fun z A : V ↦ z ∈ internalGodelFullOutputSubsetQueries A) := by
  have h := Language.DefinableRel.comp (L := ℒₛₑₜ) (P := IsInternalGodelFullOutputSubsetQuery (V := V))
    (.projection (1 : Fin 2)) (.projection 0)
  apply h.of_iff
  intro e
  exact mem_internalGodelFullOutputSubsetQueries_iff

instance internalGodelFullOutputSubsetQueries.definable :
    ℒₛₑₜ-function₁[V] internalGodelFullOutputSubsetQueries := by
  letI : ℒₛₑₜ-relation[V] (fun a b : V ↦ a ∈ b) := by definability
  have h : ℒₛₑₜ-relation[V] (fun S A : V ↦
      ∀ z, z ∈ S ↔ IsInternalGodelFullOutputSubsetQuery A z) := by definability
  apply h.of_iff
  intro e
  simp only [mem_ext_iff,mem_internalGodelFullOutputSubsetQueries_iff]
  rfl

theorem internalGodelSubsetQuery_mem_iff {A n c v : V} :
    internalGodelSubsetQuery n c v ∈ internalGodelFullOutputSubsetQueries A ↔
      IsInternalGodelExpression (succ n) c ∧ IsInternalAssignment A n v ∧
        internalGodelEval (internalGodelInputAssignment A n v) c ⊆ A := by
  rw [mem_internalGodelFullOutputSubsetQueries_iff]
  constructor
  · rintro ⟨n',c',v',he,hc,hv,hSub⟩
    have hCodes : n = n' ∧ c = c' ∧ v = v' := by
      simpa only [internalGodelSubsetQuery,kpair_iff,and_assoc] using he
    obtain ⟨hn,hc',hv'⟩ := hCodes
    subst n'
    subst c'
    subst v'
    exact ⟨hc,hv,hSub⟩
  · rintro ⟨hc,hv,hSub⟩
    exact ⟨n,c,v,rfl,hc,hv,hSub⟩

private theorem subsetQuery_compare_iff {A n c v : V} (hv : IsInternalAssignment A n v) :
    internalGodelEval (internalGodelInputAssignment A n v) c =
      internalGodelEval (internalGodelInputAssignment A n v) (internalGodelBinary 4 c (internalGodelVar 0)) ↔
        internalGodelEval (internalGodelInputAssignment A n v) c ⊆ A := by
  rw [internalGodelEval_binary,internalGodelBinaryValue_four,internalGodelEval_var,
    internalGodelInputAssignment_zero hv]
  constructor
  · intro he x hx
    rw [he] at hx
    exact (mem_inter_iff.mp hx).2
  · intro hSub
    apply mem_ext
    intro x
    exact ⟨fun hx ↦ mem_inter_iff.mpr ⟨hx,hSub x hx⟩,fun hx ↦ (mem_inter_iff.mp hx).1⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalGodelSubsetQueryReduction_iff (e : Fin 10 → V) :
    V ⊧/e boundedInternalGodelSubsetQueryReduction ↔
      e 7 = ⟨e 6,e 5⟩ₖ ∧ e 8 = ⟨e 7,e 4⟩ₖ ∧ e 3 = internalGodelVar 0 ∧
        e 2 = internalGodelBinary 4 (e 5) (e 3) ∧
          e 1 = ⟨e 2,e 4⟩ₖ ∧ e 0 = ⟨e 7,e 1⟩ₖ := by
  have hVar : (SetCodeExpr.pair .empty .empty).value (V := V) = internalGodelVar 0 := by
    simp only [SetCodeExpr.value,internalGodelVar,zero_def]
  simp only [boundedInternalGodelSubsetQueryReduction,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,eval_boundedKPairGraph_iff,eval_boundedSetCodeExprGraph_iff,
    eval_boundedGodelBinaryConstructor,Semiterm.val_bvar,hVar]
  rfl

/-- The full guarded subset relation is locally exact at the same
eight-stage bound as full equality. M is only transitive, not a model of
ZF and not assumed closed under the primitive operations. -/
theorem evalInSet_internalGodelFullOutputSubsetQueryFormula_of_advance_eight_subset
    {α M z : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M) (hz : z ∈ M) :
    evalInSet M ![z,constructibleHierarchy α] Empty.elim internalGodelFullOutputSubsetQueryFormula ↔
      IsInternalGodelFullOutputSubsetQuery (constructibleHierarchy α) z := by
  let A := constructibleHierarchy α
  have hUp {k : ℕ} (hk : k ≤ 8) :
      constructibleHierarchy (constructibleStageAdvance α k) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hk) hBound
  have hHF : cumulativeHierarchy (ω : V) ⊆ M :=
    subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
      (hUp (show 0 ≤ 8 by decide))
  have hAM : A ∈ M := hUp (show 1 ≤ 8 by decide) _ (constructibleHierarchy_mem_succ hα)
  have hLeaf (nc n c v a d dv r : V)
      (hnc : nc ∈ M) (hn : n ∈ M) (hc : c ∈ M) (hv : v ∈ M)
      (ha : a ∈ M) (hd : d ∈ M) (hdv : dv ∈ M) (hr : r ∈ M) :
      evalInSet M (r :> dv :> d :> a :> v :> c :> n :> nc :> ![z,A]) Empty.elim
        (boundedInternalGodelSubsetQueryReduction ⋏
          internalGodelFullOutputEqualityQueryFormula.subst ![#0,#9]) ↔
        (nc = ⟨n,c⟩ₖ ∧ z = ⟨nc,v⟩ₖ ∧ a = internalGodelVar 0 ∧
          d = internalGodelBinary 4 c a ∧ dv = ⟨d,v⟩ₖ ∧ r = ⟨nc,dv⟩ₖ) ∧
            IsInternalGodelFullOutputEqualityQuery A r := by
    let e : Fin 10 → V := r :> dv :> d :> a :> v :> c :> n :> nc :> ![z,A]
    have he : ∀ i, e i ∈ M := Fin.cases hr (Fin.cases hdv (Fin.cases hd (Fin.cases ha
      (Fin.cases hv (Fin.cases hc (Fin.cases hn (Fin.cases hnc
        (Fin.cases hz (Fin.cases hAM (fun i ↦ Fin.elim0 i))))))))))
    have hGraph := boundedInternalGodelSubsetQueryReduction_membershipBounded.evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦ nomatch i)
    have hGraph' := hGraph.trans (eval_boundedInternalGodelSubsetQueryReduction_iff e)
    let σ : Fin 2 → Semiterm ℒₛₑₜ Empty 10 := ![#0,#9]
    have hArgs : (fun i ↦ (σ i).valm V e Empty.elim) = ![r,A] := by
      funext i
      fin_cases i <;> rfl
    have hSub := evalInSet_closed_subst M internalGodelFullOutputEqualityQueryFormula σ e he
    rw [hArgs] at hSub
    have hQuery := hSub.trans
      (evalInSet_internalGodelFullOutputEqualityQueryFormula_of_advance_eight_subset
        hα hω hM hBound hr)
    exact (evalInSet_and_iff M e Empty.elim _ _).trans (and_congr hGraph' hQuery)
  simp only [internalGodelFullOutputSubsetQueryFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨nc,hnc,n,hn,c,hc,v,hv,a,ha,d,hd,dv,hdv,r,hr,h⟩
    obtain ⟨⟨rfl,hz',rfl,rfl,rfl,rfl⟩,hQuery⟩ :=
      (hLeaf nc n c v a d dv r hnc hn hc hv ha hd hdv hr).mp h
    obtain ⟨n',c',d',v',he,hc',_hd',hv',hEq⟩ := hQuery
    have hCodes : n = n' ∧ c = c' ∧
        internalGodelBinary 4 c (internalGodelVar 0) = d' ∧ v = v' := by
      simpa only [internalGodelEqualityQuery,kpair_iff,and_assoc] using he
    obtain ⟨hn',hc'',hd'',hv''⟩ := hCodes
    subst n'
    subst c'
    subst d'
    subst v'
    exact ⟨n,c,v,hz',hc',hv',(subsetQuery_compare_iff hv').mp hEq⟩
  · rintro ⟨n,c,v,rfl,hc,hv,hSub⟩
    have hnHF := mem_cumulativeHierarchy_omega_of_mem_omega hv.1
    have hcHF := internalGodelExpression_mem_cumulativeHierarchy_omega hc
    have hncHF := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hnHF hcHF
    have h0 : (0 : V) ∈ succ n := by
      letI := IsOrdinal.nat hv.1
      simpa only [zero_def] using
        (IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩ : (∅ : V) ∈ succ n)
    have hVar := isInternalGodelExpression_var_iff.mpr ⟨hc.arity_mem_omega,h0⟩
    have hTag : (4 : V) ∈ (5 : V) :=
      (mem_natCast_iff_exists_fin 5 _).mpr ⟨(4 : Fin 5),rfl⟩
    have hD := isInternalGodelExpression_binary_iff.mpr ⟨hTag,hc,hVar⟩
    let a : V := internalGodelVar 0
    let d := internalGodelBinary 4 c a
    let nc := ⟨n,c⟩ₖ
    let dv := ⟨d,v⟩ₖ
    let r := internalGodelEqualityQuery n c d v
    have haHF : a ∈ cumulativeHierarchy (ω : V) :=
      internalGodelExpression_mem_cumulativeHierarchy_omega hVar
    have hdHF : d ∈ cumulativeHierarchy (ω : V) :=
      internalGodelExpression_mem_cumulativeHierarchy_omega hD
    have hA_HF := cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω
    have hv3 := hv.mem_constructibleHierarchy_advance_three hα hω (subset_refl A)
    have hdv5 : dv ∈ constructibleHierarchy (constructibleStageAdvance α 5) := by
      simpa only [constructibleStageAdvance] using
        kpair_mem_constructibleHierarchy_advance_two (constructibleStageAdvance_isOrdinal hα 3)
          (constructibleHierarchy_advance_mono hα (show 0 ≤ 3 by decide) _ (hA_HF d hdHF)) hv3
    have hr7 : r ∈ constructibleHierarchy (constructibleStageAdvance α 7) := by
      simpa only [r,internalGodelEqualityQuery,dv,nc,constructibleStageAdvance] using
        kpair_mem_constructibleHierarchy_advance_two (constructibleStageAdvance_isOrdinal hα 5)
          (constructibleHierarchy_advance_mono hα (show 0 ≤ 5 by decide) _ (hA_HF nc hncHF)) hdv5
    have hQuery : IsInternalGodelFullOutputEqualityQuery A r :=
      ⟨n,c,d,v,rfl,hc,hD,hv,(subsetQuery_compare_iff hv).mpr hSub⟩
    refine ⟨nc,hHF _ hncHF,n,hHF _ hnHF,c,hHF _ hcHF,v,hUp (show 3 ≤ 8 by decide) _ hv3,
      a,hHF _ haHF,d,hHF _ hdHF,dv,hUp (show 5 ≤ 8 by decide) _ hdv5,
      r,hUp (show 7 ≤ 8 by decide) _ hr7,?_⟩
    exact (hLeaf nc n c v a d dv r (hHF _ hncHF) (hHF _ hnHF) (hHF _ hcHF)
      (hUp (show 3 ≤ 8 by decide) _ hv3) (hHF _ haHF) (hHF _ hdHF)
      (hUp (show 5 ≤ 8 by decide) _ hdv5) (hUp (show 7 ≤ 8 by decide) _ hr7)).mpr
      ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,hQuery⟩

/-- The whole guarded subset-query relation is actually present at
advance nine. Rows have an explicit advance-five support bound; the
local equality pullback uses advance eight, with no collected equality
relation parameter and no extra successor-stage cost. -/
theorem internalGodelFullOutputSubsetQueries_mem_constructibleHierarchy_advance_nine
    {α : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    internalGodelFullOutputSubsetQueries (constructibleHierarchy α) ∈
      constructibleHierarchy (constructibleStageAdvance α 9) := by
  change internalGodelFullOutputSubsetQueries (constructibleHierarchy α) ∈
    constructibleHierarchy (succ (constructibleStageAdvance α 8))
  rw [constructibleHierarchy_succ (constructibleStageAdvance_isOrdinal hα 8)]
  apply mem_definablePowerSet_of_evalInSet internalGodelFullOutputSubsetQueryFormula
    ![constructibleHierarchy α]
  · intro i
    fin_cases i
    exact constructibleHierarchy_advance_mono hα (show 1 ≤ 8 by decide) _
      (constructibleHierarchy_mem_succ hα)
  · intro z hz
    obtain ⟨n,c,v,rfl,hc,hv,_hSub⟩ := mem_internalGodelFullOutputSubsetQueries_iff.mp hz
    have hnc : (⟨n,c⟩ₖ : V) ∈ constructibleHierarchy α :=
      cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω _
        (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega hv.1)
          (internalGodelExpression_mem_cumulativeHierarchy_omega hc))
    have hv3 := hv.mem_constructibleHierarchy_advance_three hα hω (subset_refl _)
    have hz5 : internalGodelSubsetQuery n c v ∈
        constructibleHierarchy (constructibleStageAdvance α 5) := by
      simpa only [internalGodelSubsetQuery,constructibleStageAdvance] using
        kpair_mem_constructibleHierarchy_advance_two (constructibleStageAdvance_isOrdinal hα 3)
          (constructibleHierarchy_advance_mono hα (show 0 ≤ 3 by decide) _ hnc) hv3
    exact constructibleHierarchy_advance_mono hα (show 5 ≤ 8 by decide) _ hz5
  · intro z hz
    exact mem_internalGodelFullOutputSubsetQueries_iff.trans
      (evalInSet_internalGodelFullOutputSubsetQueryFormula_of_advance_eight_subset hα hω
        (constructibleHierarchy_isTransitive (constructibleStageAdvance_isOrdinal hα 8))
        (subset_refl _) hz).symm

end LO.FirstOrder.SetTheory

