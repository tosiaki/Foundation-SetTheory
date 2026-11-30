module

public import Foundation.FirstOrder.SetTheory.InternalGodelFullOutputEqualityLocal
public import Foundation.FirstOrder.SetTheory.InternalGodelLocalEvaluation
public import Foundation.FirstOrder.SetTheory.RankStageFunctionBounds
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A literal grammar certificate uses the existing sparse evaluation
checker with a checked empty raw environment. Only actual finite graphs
are needed; no whole syntax checker or local ZF assumption occurs. -/
def internalGodelExpressionGrammarFormula : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰
    (boundedNumeralGraph 0 #4 ⋏ boundedInternalGodelEvaluationWitness #3 #4 #5 #6 #2 #1 #0)

theorem internalGodelExpressionGrammarFormula_sigmaOne :
    IsLevyFormula 𝚺 1 internalGodelExpressionGrammarFormula :=
  (IsLevyFormula.of_bounded 𝚷
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedInternalGodelEvaluationWitness_membershipBounded _ _ _ _ _ _ _))).sigma.exs.exs.exs.exs

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem query_empty_value (i : V) : (∅ : V) ‘ i = ∅ := by
  apply subset_antisymm ?_ (empty_subset _)
  intro x hx
  unfold value at hx
  obtain ⟨_,y,_,hy⟩ := mem_sep_iff.mp hx
  exact (not_mem_empty hy).elim

/-- Exact grammar checking in any transitive local carrier containing
HF. Closure is used only in HF to produce actual finite witnesses, not
asserted of the local carrier M. -/
theorem evalInSet_internalGodelExpressionGrammarFormula_of_hf_subset {M : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalGodelExpressionGrammarFormula ↔
      IsInternalGodelExpression (e 0) (e 1) := by
  let φ : Semisentence ℒₛₑₜ 7 :=
    boundedNumeralGraph 0 #4 ⋏ boundedInternalGodelEvaluationWitness #3 #4 #5 #6 #2 #1 #0
  have hφ : IsMembershipBounded φ :=
    .and (boundedNumeralGraph_membershipBounded _ _)
      (boundedInternalGodelEvaluationWitness_membershipBounded _ _ _ _ _ _ _)
  have hAt (z y D B f : V) (hz : z ∈ M) (hy : y ∈ M)
      (hD : D ∈ M) (hB : B ∈ M) (hf : f ∈ M) :
      evalInSet M (f :> B :> D :> y :> z :> e) Empty.elim φ ↔
        V ⊧/(f :> B :> D :> y :> z :> e) φ :=
    hφ.evalInSet_iff (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim
      (Fin.cases hf (Fin.cases hB (Fin.cases hD (Fin.cases hy (Fin.cases hz he)))))
      (fun i ↦ nomatch i)
  simp only [internalGodelExpressionGrammarFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨z,hz,y,hy,D,hD,B,hB,f,hf,h⟩
    have hActual := (hAt z y D B f hz hy hD hB hf).mp h
    simp only [φ,LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq] at hActual
    exact (boundedInternalGodelEvaluationWitness_sound #3 #4 #5 #6 #2 #1 #0
      (f :> B :> D :> y :> z :> e) Empty.elim hActual.2).1
  · intro hc
    have hClosed : IsClosedUnderGodelOperations
        (fun x : V ↦ x ∈ cumulativeHierarchy (ω : V)) := by
      simpa only [constructibleHierarchy_omega_eq_cumulativeHierarchy] using
        (constructibleHierarchy_limit_godelClosed (V := V) isLimitOrdinal_omega)
    have hEmpty : (∅ : V) ∈ cumulativeHierarchy (ω : V) :=
      isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
    obtain ⟨f,hf,_hFin,hGraph,hPair⟩ :=
      hc.exists_finite_evaluationGraph_mem hClosed hEmpty
        (fun i _hi ↦ query_empty_value i ▸ hEmpty)
    have hD := IsOrdinal.ω.domain_mem_cumulativeHierarchy hf
    have hB := IsOrdinal.ω.range_mem_cumulativeHierarchy hf
    have hy : internalGodelEval (∅ : V) (e 1) ∈ cumulativeHierarchy (ω : V) := by
      have hPairHF := (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive f hf _ hPair
      simpa only [kpair.π₂_kpair] using IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hPairHF
    refine ⟨∅,hHF _ hEmpty,internalGodelEval ∅ (e 1),hHF _ hy,
      domain f,hHF _ hD,range f,hHF _ hB,f,hHF _ hf,?_⟩
    apply (hAt _ _ _ _ _ (hHF _ hEmpty) (hHF _ hy) (hHF _ hD) (hHF _ hB) (hHF _ hf)).mpr
    simp only [φ,LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
      eval_boundedNumeralGraph_iff,eval_boundedInternalGodelEvaluationWitness,Semiterm.val_bvar,
      Matrix.cons_val]
    exact ⟨rfl,mem_domain_of_kpair_mem hPair,hGraph.2.1.mem_function,hGraph,hPair⟩
/-- Homogeneous query rows use two native pairs. This layout puts every
valid row in seven stages, even when the assignment values are infinite. -/
noncomputable def internalGodelEqualityQuery (n c d v : V) : V := ⟨⟨n,c⟩ₖ,⟨d,v⟩ₖ⟩ₖ

instance internalGodelEqualityQuery.definable :
    ℒₛₑₜ-function₄[V] internalGodelEqualityQuery := by
  unfold internalGodelEqualityQuery
  exact Language.DefinableFunction₂.comp (F := kpair)
    (Language.DefinableFunction₂.comp (F := kpair) (.projection 0) (.projection 1))
    (Language.DefinableFunction₂.comp (F := kpair) (.projection 2) (.projection 3))

/-- Full ambient output equality, with native code and assignment guards.
This predicate is false on malformed raw rows. -/
def IsInternalGodelFullOutputEqualityQuery (A z : V) : Prop :=
  ∃ n c d v, z = internalGodelEqualityQuery n c d v ∧
    IsInternalGodelExpression (succ n) c ∧ IsInternalGodelExpression (succ n) d ∧
    IsInternalAssignment A n v ∧
      internalGodelEval (internalGodelInputAssignment A n v) c =
        internalGodelEval (internalGodelInputAssignment A n v) d

instance IsInternalGodelFullOutputEqualityQuery.definable :
    ℒₛₑₜ-relation[V] IsInternalGodelFullOutputEqualityQuery := by
  unfold IsInternalGodelFullOutputEqualityQuery
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.exs
  have hRow : Language.Definable ℒₛₑₜ (fun w : Fin 6 → V ↦
      w 5 = internalGodelEqualityQuery (w 3) (w 2) (w 1) (w 0)) :=
    Language.DefinableRel.comp (P := Eq) (.projection 5)
      (Language.DefinableFunction₄.comp (F := internalGodelEqualityQuery)
        (.projection 3) (.projection 2) (.projection 1) (.projection 0))
  have hC : Language.Definable ℒₛₑₜ (fun w : Fin 6 → V ↦
      IsInternalGodelExpression (succ (w 3)) (w 2)) :=
    Language.DefinableRel.comp (P := IsInternalGodelExpression)
      (Language.DefinableFunction₁.comp (F := succ) (.projection 3)) (.projection 2)
  have hD : Language.Definable ℒₛₑₜ (fun w : Fin 6 → V ↦
      IsInternalGodelExpression (succ (w 3)) (w 1)) :=
    Language.DefinableRel.comp (P := IsInternalGodelExpression)
      (Language.DefinableFunction₁.comp (F := succ) (.projection 3)) (.projection 1)
  have hv : Language.Definable ℒₛₑₜ (fun w : Fin 6 → V ↦
      IsInternalAssignment (w 4) (w 3) (w 0)) := by definability
  have hInput : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 6 → V ↦
      internalGodelInputAssignment (w 4) (w 3) (w 0)) :=
    Language.DefinableFunction₃.comp (F := internalGodelInputAssignment)
      (.projection 4) (.projection 3) (.projection 0)
  have hEq := Language.DefinableRel.comp (P := Eq)
    (Language.DefinableFunction₂.comp (F := internalGodelEval) hInput (.projection 2))
    (Language.DefinableFunction₂.comp (F := internalGodelEval) hInput (.projection 1))
  exact hRow.and (hC.and (hD.and (hv.and hEq)))

def boundedInternalGodelEqualityQueryGuard : Semisentence ℒₛₑₜ 9 :=
  boundedKPairGraph #7 #1 #0 ⋏
    (boundedKPairGraph #1 #6 #5 ⋏
      (boundedKPairGraph #0 #4 #3 ⋏
        (boundedInsertGraph #2 #6 #6 ⋏
          (boundedNaturalGraph #6 ⋏ boundedFunctionGraph #3 #6 #8))))

theorem boundedInternalGodelEqualityQueryGuard_membershipBounded :
    IsMembershipBounded boundedInternalGodelEqualityQueryGuard :=
  .and (boundedKPairGraph_membershipBounded _ _ _)
    (.and (boundedKPairGraph_membershipBounded _ _ _)
      (.and (boundedKPairGraph_membershipBounded _ _ _)
        (.and (boundedInsertGraph_membershipBounded _ _ _)
          (.and (boundedNaturalGraph_membershipBounded _) (boundedFunctionGraph_membershipBounded _ _ _)))))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalGodelEqualityQueryGuard_iff (e : Fin 9 → V) :
    V ⊧/e boundedInternalGodelEqualityQueryGuard ↔
      e 7 = ⟨e 1,e 0⟩ₖ ∧ e 1 = ⟨e 6,e 5⟩ₖ ∧ e 0 = ⟨e 4,e 3⟩ₖ ∧
        e 2 = succ (e 6) ∧ e 6 ∈ (ω : V) ∧ e 3 ∈ (e 8) ^ (e 6) := by
  simp only [boundedInternalGodelEqualityQueryGuard,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,eval_boundedKPairGraph_iff,eval_boundedInsertGraph_iff,
    eval_boundedNaturalGraph_iff,eval_boundedFunctionGraph_iff,Semiterm.val_bvar,succ]

/-- Membership formula on arbitrary raw rows. Native expression and
assignment guards precede the pointwise full-output truth query. The
seven witnesses are n,c,d,v,N,u,w, where u,w are the two component pairs. -/
def internalGodelFullOutputEqualityQueryFormula : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰
    (boundedInternalGodelEqualityQueryGuard ⋏
      (internalGodelExpressionGrammarFormula.subst ![#2,#5] ⋏
        (internalGodelExpressionGrammarFormula.subst ![#2,#4] ⋏
          internalGodelFullOutputEqualityFormula.subst ![#8,#6,#5,#4,#3])))

theorem internalGodelFullOutputEqualityQueryFormula_sigmaOne :
    IsLevyFormula 𝚺 1 internalGodelFullOutputEqualityQueryFormula :=
  (((IsLevyFormula.of_bounded 𝚺 boundedInternalGodelEqualityQueryGuard_membershipBounded).of_zero).and
    ((internalGodelExpressionGrammarFormula_sigmaOne.rew (Rew.subst ![#2,#5])).and
      ((internalGodelExpressionGrammarFormula_sigmaOne.rew (Rew.subst ![#2,#4])).and
        (internalGodelFullOutputEqualityFormula_sigmaOne.rew (Rew.subst ![#8,#6,#5,#4,#3]))))).exs.exs.exs.exs.exs.exs.exs

/-- Full local membership equivalence, including malformed rows. No
external grammar premise is needed: both native code guards are checked
by literal HF computation certificates inside the formula. -/
theorem evalInSet_internalGodelFullOutputEqualityQueryFormula_of_advance_eight_subset
    {α M z : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hz : z ∈ M) :
    evalInSet M ![z,constructibleHierarchy α] Empty.elim
      internalGodelFullOutputEqualityQueryFormula ↔
        IsInternalGodelFullOutputEqualityQuery (constructibleHierarchy α) z := by
  let A := constructibleHierarchy α
  have hHF : cumulativeHierarchy (ω : V) ⊆ M :=
    subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
      (subset_trans (constructibleHierarchy_advance_mono hα (show 0 ≤ 8 by decide)) hBound)
  have hA : A ∈ M :=
    hBound _ (constructibleHierarchy_advance_mono hα (show 1 ≤ 8 by decide) _
      (constructibleHierarchy_mem_succ hα))
  let σC : Fin 2 → Semiterm ℒₛₑₜ Empty 9 := ![#2,#5]
  let σD : Fin 2 → Semiterm ℒₛₑₜ Empty 9 := ![#2,#4]
  let τ : Fin 5 → Semiterm ℒₛₑₜ Empty 9 := ![#8,#6,#5,#4,#3]

  have hRead (n c d v N u w : V) (hn : n ∈ M) (hc : c ∈ M) (hd : d ∈ M)
      (hv : v ∈ M) (hN : N ∈ M) (hu : u ∈ M) (hw : w ∈ M) :
      evalInSet M (w :> u :> N :> v :> d :> c :> n :> ![z,A]) Empty.elim
        (boundedInternalGodelEqualityQueryGuard ⋏
          (internalGodelExpressionGrammarFormula.subst σC ⋏
            (internalGodelExpressionGrammarFormula.subst σD ⋏
              internalGodelFullOutputEqualityFormula.subst τ))) ↔
      z = ⟨u,w⟩ₖ ∧ u = ⟨n,c⟩ₖ ∧ w = ⟨d,v⟩ₖ ∧ N = succ n ∧
        IsInternalGodelExpression (succ n) c ∧ IsInternalGodelExpression (succ n) d ∧
        IsInternalAssignment A n v ∧
          internalGodelEval (internalGodelInputAssignment A n v) c =
            internalGodelEval (internalGodelInputAssignment A n v) d := by
    let e : Fin 9 → V := w :> u :> N :> v :> d :> c :> n :> ![z,A]
    have he : ∀ i, e i ∈ M :=
      Fin.cases hw (Fin.cases hu (Fin.cases hN (Fin.cases hv (Fin.cases hd
        (Fin.cases hc (Fin.cases hn (Fin.cases hz (Fin.cases hA (fun i ↦ Fin.elim0 i)))))))))
    have hGuard := (boundedInternalGodelEqualityQueryGuard_membershipBounded.evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦ nomatch i)).trans
      (eval_boundedInternalGodelEqualityQueryGuard_iff e)
    have hEnvC : (fun i ↦ (σC i).valm V e Empty.elim) = ![N,c] := by
      funext i
      fin_cases i <;> rfl
    have hEnvD : (fun i ↦ (σD i).valm V e Empty.elim) = ![N,d] := by
      funext i
      fin_cases i <;> rfl
    have hEnvT : (fun i ↦ (τ i).valm V e Empty.elim) = ![A,n,c,d,v] := by
      funext i
      fin_cases i <;> rfl
    have hC := evalInSet_closed_subst M internalGodelExpressionGrammarFormula σC e he
    have hD := evalInSet_closed_subst M internalGodelExpressionGrammarFormula σD e he
    have hT := evalInSet_closed_subst M internalGodelFullOutputEqualityFormula τ e he
    rw [hEnvC] at hC
    rw [hEnvD] at hD
    rw [hEnvT] at hT
    have hCE := hC.trans (evalInSet_internalGodelExpressionGrammarFormula_of_hf_subset hM hHF
      ![N,c] (Fin.cases hN (Fin.cases hc (fun i ↦ Fin.elim0 i))))
    have hDE := hD.trans (evalInSet_internalGodelExpressionGrammarFormula_of_hf_subset hM hHF
      ![N,d] (Fin.cases hN (Fin.cases hd (fun i ↦ Fin.elim0 i))))
    have hPrefix :
        evalInSet M e Empty.elim
          (boundedInternalGodelEqualityQueryGuard ⋏
            (internalGodelExpressionGrammarFormula.subst σC ⋏
              (internalGodelExpressionGrammarFormula.subst σD ⋏
                internalGodelFullOutputEqualityFormula.subst τ))) ↔
        (z = ⟨u,w⟩ₖ ∧ u = ⟨n,c⟩ₖ ∧ w = ⟨d,v⟩ₖ ∧ N = succ n ∧
          n ∈ (ω : V) ∧ v ∈ A ^ n) ∧
          IsInternalGodelExpression N c ∧ IsInternalGodelExpression N d ∧
            evalInSet M ![A,n,c,d,v] Empty.elim internalGodelFullOutputEqualityFormula := by
      simp only [evalInSet_and_iff,hGuard,hCE,hDE,hT]
      rfl
    rw [hPrefix]
    constructor
    · rintro ⟨⟨hZ,hU,hW,hSucc,hnω,hvFn⟩,hC,hD,hTruth⟩
      have hCG : IsInternalGodelExpression (succ n) c := hSucc ▸ hC
      have hDG : IsInternalGodelExpression (succ n) d := hSucc ▸ hD
      have hvG : IsInternalAssignment A n v := ⟨hnω,hvFn⟩
      exact ⟨hZ,hU,hW,hSucc,hCG,hDG,hvG,
        (evalInSet_internalGodelFullOutputEqualityFormula_of_advance_eight_subset
          hα hω hM hBound hCG hDG hvG).mp hTruth⟩
    · rintro ⟨hZ,hU,hW,hSucc,hC,hD,hvG,hEq⟩
      exact ⟨⟨hZ,hU,hW,hSucc,hvG.1,hvG.2⟩,hSucc.symm ▸ hC,hSucc.symm ▸ hD,
        (evalInSet_internalGodelFullOutputEqualityFormula_of_advance_eight_subset
          hα hω hM hBound hC hD hvG).mpr hEq⟩
  simp only [internalGodelFullOutputEqualityQueryFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨n,hn,c,hc,d,hd,v,hv,N,hN,u,hu,w,hw,hCheck⟩
    obtain ⟨hZ,hU,hW,_hSucc,hC,hD,hvG,hEq⟩ := (hRead n c d v N u w hn hc hd hv hN hu hw).mp hCheck
    exact ⟨n,c,d,v,by simpa only [internalGodelEqualityQuery,hU,hW] using hZ,hC,hD,hvG,hEq⟩
  · rintro ⟨n,c,d,v,hZ,hC,hD,hvG,hEq⟩
    have hPair {a b : V} (h : (⟨a,b⟩ₖ : V) ∈ M) : a ∈ M ∧ b ∈ M :=
      kpair_components_mem_of_mem_transitive (U := fun x : V ↦ x ∈ M)
        (fun a ha b hb ↦ hM.transitive a ha b hb) h
    have hRecord : internalGodelEqualityQuery n c d v ∈ M := hZ ▸ hz
    have hParts := hPair (show (⟨⟨n,c⟩ₖ,⟨d,v⟩ₖ⟩ₖ : V) ∈ M from hRecord)
    have hNC := hPair hParts.1
    have hDV := hPair hParts.2
    have hN : succ n ∈ M := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hvG.1))
    exact ⟨n,hNC.1,c,hNC.2,d,hDV.1,v,hDV.2,succ n,hN,⟨n,c⟩ₖ,hParts.1,⟨d,v⟩ₖ,hParts.2,
      (hRead n c d v (succ n) ⟨n,c⟩ₖ ⟨d,v⟩ₖ hNC.1 hNC.2 hDV.1 hDV.2 hN hParts.1 hParts.2).mpr
        ⟨hZ,rfl,rfl,rfl,hC,hD,hvG,hEq⟩⟩

/-- The whole relation is separated from a genuine set-sized pool. The
pool is only an ambient construction device, not a local parameter. -/
noncomputable def internalGodelFullOutputEqualityQueries (A : V) : V :=
  sep (((cumulativeHierarchy (ω : V)) ×ˢ (cumulativeHierarchy (ω : V))) ×ˢ
      ((cumulativeHierarchy (ω : V)) ×ˢ internalFiniteAssignments A))
    (IsInternalGodelFullOutputEqualityQuery A)
    (Language.DefinableRel.comp (P := IsInternalGodelFullOutputEqualityQuery)
      (.const A) (.projection 0))

theorem mem_internalGodelFullOutputEqualityQueries_iff {A z : V} :
    z ∈ internalGodelFullOutputEqualityQueries A ↔ IsInternalGodelFullOutputEqualityQuery A z := by
  rw [internalGodelFullOutputEqualityQueries,mem_sep_iff]
  constructor
  · exact And.right
  · intro h
    obtain ⟨n,c,d,v,rfl,hc,hd,hv,hEq⟩ := h
    refine ⟨?_,n,c,d,v,rfl,hc,hd,hv,hEq⟩
    exact kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr
      ⟨mem_cumulativeHierarchy_omega_of_mem_omega hv.1,
        internalGodelExpression_mem_cumulativeHierarchy_omega hc⟩,
      kpair_mem_iff.mpr ⟨internalGodelExpression_mem_cumulativeHierarchy_omega hd,
        hv.mem_internalFiniteAssignments⟩⟩

instance internalGodelFullOutputEqualityQueries.membership_definable :
    ℒₛₑₜ-relation[V] (fun z A : V ↦ z ∈ internalGodelFullOutputEqualityQueries A) := by
  have h := Language.DefinableRel.comp (L := ℒₛₑₜ) (P := IsInternalGodelFullOutputEqualityQuery (V := V))
    (.projection (1 : Fin 2)) (.projection 0)
  apply h.of_iff
  intro e
  exact mem_internalGodelFullOutputEqualityQueries_iff

instance internalGodelFullOutputEqualityQueries.definable :
    ℒₛₑₜ-function₁[V] internalGodelFullOutputEqualityQueries := by
  letI : ℒₛₑₜ-relation[V] (fun a b : V ↦ a ∈ b) := by definability
  have h : ℒₛₑₜ-relation[V] (fun S A : V ↦
      ∀ z, z ∈ S ↔ IsInternalGodelFullOutputEqualityQuery A z) := by definability
  apply h.of_iff
  intro e
  simp only [mem_ext_iff,mem_internalGodelFullOutputEqualityQueries_iff]
  rfl

theorem internalGodelEqualityQuery_mem_iff {A n c d v : V} :
    internalGodelEqualityQuery n c d v ∈ internalGodelFullOutputEqualityQueries A ↔
      IsInternalGodelExpression (succ n) c ∧ IsInternalGodelExpression (succ n) d ∧
      IsInternalAssignment A n v ∧
        internalGodelEval (internalGodelInputAssignment A n v) c =
          internalGodelEval (internalGodelInputAssignment A n v) d := by
  rw [mem_internalGodelFullOutputEqualityQueries_iff]
  constructor
  · rintro ⟨n',c',d',v',hRow,hc,hd,hv,hEq⟩
    change (⟨⟨n,c⟩ₖ,⟨d,v⟩ₖ⟩ₖ : V) = ⟨⟨n',c'⟩ₖ,⟨d',v'⟩ₖ⟩ₖ at hRow
    obtain ⟨hNC,hDV⟩ := kpair_iff.mp hRow
    obtain ⟨rfl,rfl⟩ := kpair_iff.mp hNC
    obtain ⟨rfl,rfl⟩ := kpair_iff.mp hDV
    exact ⟨hc,hd,hv,hEq⟩
  · rintro ⟨hc,hd,hv,hEq⟩
    exact ⟨n,c,d,v,rfl,hc,hd,hv,hEq⟩

/-- The actual row bound is seven successors: the syntax pair is HF,
the assignment is at +3, its pair with d is at +5, and the outer pair
is at +7. No whole assignment universe is needed for this bound. -/
theorem internalGodelEqualityQuery_mem_constructibleHierarchy_advance_seven
    {α n c d v : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hc : IsInternalGodelExpression (succ n) c) (hd : IsInternalGodelExpression (succ n) d)
    (hv : IsInternalAssignment (constructibleHierarchy α) n v) :
    internalGodelEqualityQuery n c d v ∈ constructibleHierarchy (constructibleStageAdvance α 7) := by
  have hHF := cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω
  have hNC : (⟨n,c⟩ₖ : V) ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega hv.1)
      (internalGodelExpression_mem_cumulativeHierarchy_omega hc)
  have hV := hv.mem_constructibleHierarchy_advance_three hα hω (subset_refl _)
  have hDV : (⟨d,v⟩ₖ : V) ∈ constructibleHierarchy (constructibleStageAdvance α 5) := by
    simpa only [constructibleStageAdvance] using
      kpair_mem_constructibleHierarchy_advance_two (constructibleStageAdvance_isOrdinal hα 3)
        (constructibleHierarchy_advance_mono hα (show 0 ≤ 3 by decide) _
          (hHF _ (internalGodelExpression_mem_cumulativeHierarchy_omega hd))) hV
  simpa only [internalGodelEqualityQuery,constructibleStageAdvance] using
    kpair_mem_constructibleHierarchy_advance_two (constructibleStageAdvance_isOrdinal hα 5)
      (constructibleHierarchy_advance_mono hα (show 0 ≤ 5 by decide) _ (hHF _ hNC)) hDV

/-- Whole equality-query collection is admitted at +9 by one Def step
over +8. The membership formula is exact on every raw row in that stage;
the satisfaction relation is not used as a parameter. -/
theorem internalGodelFullOutputEqualityQueries_mem_constructibleHierarchy_advance_nine
    {α : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    internalGodelFullOutputEqualityQueries (constructibleHierarchy α) ∈
      constructibleHierarchy (constructibleStageAdvance α 9) := by
  change internalGodelFullOutputEqualityQueries (constructibleHierarchy α) ∈
    constructibleHierarchy (succ (constructibleStageAdvance α 8))
  rw [constructibleHierarchy_succ (constructibleStageAdvance_isOrdinal hα 8)]
  apply mem_definablePowerSet_of_evalInSet internalGodelFullOutputEqualityQueryFormula
    ![constructibleHierarchy α]
  · intro i
    fin_cases i
    exact constructibleHierarchy_advance_mono hα (show 1 ≤ 8 by decide) _
      (constructibleHierarchy_mem_succ hα)
  · intro z hz
    obtain ⟨n,c,d,v,rfl,hc,hd,hv,_hEq⟩ := mem_internalGodelFullOutputEqualityQueries_iff.mp hz
    exact constructibleHierarchy_advance_mono hα (show 7 ≤ 8 by decide) _
      (internalGodelEqualityQuery_mem_constructibleHierarchy_advance_seven hα hω hc hd hv)
  · intro z hz
    exact mem_internalGodelFullOutputEqualityQueries_iff.trans
      (evalInSet_internalGodelFullOutputEqualityQueryFormula_of_advance_eight_subset hα hω
        (constructibleHierarchy_isTransitive (constructibleStageAdvance_isOrdinal hα 8))
        (subset_refl _) hz).symm

end LO.FirstOrder.SetTheory
