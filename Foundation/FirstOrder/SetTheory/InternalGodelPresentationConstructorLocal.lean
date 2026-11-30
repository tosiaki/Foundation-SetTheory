module

public import Foundation.FirstOrder.SetTheory.InternalGodelPresentationPoolLocal
public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionNativeConstructors
public import Foundation.FirstOrder.SetTheory.GodelWellOrderStep
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory
open scoped Classical

def boundedGodelPrimitiveOperationIndex {ξ : Type*} {j : ℕ} (o : Semiterm ℒₛₑₜ ξ j) :
    Semiformula ℒₛₑₜ ξ j :=
  boundedNumeralGraph 0 o ⋎ (boundedNumeralGraph 1 o ⋎ (boundedNumeralGraph 2 o ⋎
    (boundedNumeralGraph 3 o ⋎ boundedNumeralGraph 4 o)))

theorem boundedGodelPrimitiveOperationIndex_membershipBounded {ξ : Type*} {j : ℕ}
    (o : Semiterm ℒₛₑₜ ξ j) : IsMembershipBounded (boundedGodelPrimitiveOperationIndex o) :=
  .or (boundedNumeralGraph_membershipBounded _ _) (.or (boundedNumeralGraph_membershipBounded _ _)
    (.or (boundedNumeralGraph_membershipBounded _ _) (.or (boundedNumeralGraph_membershipBounded _ _)
      (boundedNumeralGraph_membershipBounded _ _))))

def boundedGodelPresentationCodeGraph {ξ : Type*} {j : ℕ}
    (p n c v : Semiterm ℒₛₑₜ ξ j) : Semiformula ℒₛₑₜ ξ j :=
  boundedPairComponents p (boundedKPairGraph #0 (boundedLiftTerm 2 n) (boundedLiftTerm 2 c) ⋏
    .rel Language.Set.Rel.eq ![#1,boundedLiftTerm 2 v])

theorem boundedGodelPresentationCodeGraph_membershipBounded {ξ : Type*} {j : ℕ}
    (p n c v : Semiterm ℒₛₑₜ ξ j) : IsMembershipBounded (boundedGodelPresentationCodeGraph p n c v) :=
  boundedPairComponents_membershipBounded _ (.and (boundedKPairGraph_membershipBounded _ _ _) (.rel _ _))

def boundedGodelPresentationPrimitiveExpressionGraph {ξ : Type*} {j : ℕ}
    (l z c d : Semiterm ℒₛₑₜ ξ j) : Semiformula ℒₛₑₜ ξ j :=
  boundedPairComponents l (boundedGodelPrimitiveOperationIndex #0 ⋏
    ((boundedNumeralGraph 0 #1 ⋏ boundedGodelNativeBinaryConstructor (boundedLiftTerm 2 z) #0
        (boundedLiftTerm 2 c) (boundedLiftTerm 2 d)) ⋎
      (boundedNumeralGraph 1 #1 ⋏ boundedGodelNativeUnaryConstructor (boundedLiftTerm 2 z) #0
        (boundedLiftTerm 2 c))))

theorem boundedGodelPresentationPrimitiveExpressionGraph_membershipBounded {ξ : Type*} {j : ℕ}
    (l z c d : Semiterm ℒₛₑₜ ξ j) :
    IsMembershipBounded (boundedGodelPresentationPrimitiveExpressionGraph l z c d) :=
  boundedPairComponents_membershipBounded _ (.and (boundedGodelPrimitiveOperationIndex_membershipBounded _)
    (.or (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedGodelNativeBinaryConstructor_membershipBounded _ _ _ _))
      (.and (boundedNumeralGraph_membershipBounded _ _)
        (boundedGodelNativeUnaryConstructor_membershipBounded _ _ _))))

/-- Raw same-context constructor check; child grammar is deliberately not folded into it.
Environment e,v,d,c,n,l,p,q,t. -/
def boundedGodelPresentationPrimitiveOperationWitness : Semisentence ℒₛₑₜ 9 :=
  boundedGodelPresentationCodeGraph #6 #4 #3 #1 ⋏
    (boundedGodelPresentationCodeGraph #7 #4 #2 #1 ⋏
      (boundedGodelPresentationCodeGraph #8 #4 #0 #1 ⋏
        boundedGodelPresentationPrimitiveExpressionGraph #5 #0 #3 #2))

theorem boundedGodelPresentationPrimitiveOperationWitness_membershipBounded :
    IsMembershipBounded boundedGodelPresentationPrimitiveOperationWitness :=
  .and (boundedGodelPresentationCodeGraph_membershipBounded _ _ _ _)
    (.and (boundedGodelPresentationCodeGraph_membershipBounded _ _ _ _)
      (.and (boundedGodelPresentationCodeGraph_membershipBounded _ _ _ _)
        (boundedGodelPresentationPrimitiveExpressionGraph_membershipBounded _ _ _ _)))

def godelPresentationPrimitiveOperationFormula : Semisentence ℒₛₑₜ 4 :=
  ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ boundedGodelPresentationPrimitiveOperationWitness

theorem godelPresentationPrimitiveOperationFormula_sigmaOne :
    IsLevyFormula 𝚺 1 godelPresentationPrimitiveOperationFormula :=
  (IsLevyFormula.of_bounded 𝚷 boundedGodelPresentationPrimitiveOperationWitness_membershipBounded).sigma.exs.exs.exs.exs

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def godelPresentationPrimitiveExpression (l c d : V) : V :=
  if kpair.π₂ l = (0 : V) then internalGodelBinary (kpair.π₁ l) c d
    else internalGodelUnary (kpair.π₁ l) c

instance godelPresentationPrimitiveExpression.definable :
    ℒₛₑₜ-function₃[V] godelPresentationPrimitiveExpression := by
  have h : ℒₛₑₜ-relation₄[V] (fun z l c d : V ↦
      (kpair.π₂ l = (0 : V) ∧ z = internalGodelBinary (kpair.π₁ l) c d) ∨
        (kpair.π₂ l ≠ (0 : V) ∧ z = internalGodelUnary (kpair.π₁ l) c)) := by definability
  apply h.of_iff
  intro w
  change (w 0 = godelPresentationPrimitiveExpression (w 1) (w 2) (w 3)) ↔ _
  unfold godelPresentationPrimitiveExpression
  split_ifs <;> simp_all

theorem eval_boundedGodelPrimitiveOperationIndex {ξ : Type*} {j : ℕ}
    (o : Semiterm ℒₛₑₜ ξ j) (e : Fin j → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelPrimitiveOperationIndex o) ↔ o.valm V e ε ∈ (5 : V) := by
  simp only [boundedGodelPrimitiveOperationIndex,LogicalConnective.HomClass.map_or,
    LogicalConnective.Prop.or_eq,eval_boundedNumeralGraph_iff]
  constructor
  · intro h
    rcases h with h | h | h | h | h
    · rw [h]; exact (mem_natCast_iff_exists_fin 5 _).mpr ⟨(0 : Fin 5),rfl⟩
    · rw [h]; exact (mem_natCast_iff_exists_fin 5 _).mpr ⟨(1 : Fin 5),rfl⟩
    · rw [h]; exact (mem_natCast_iff_exists_fin 5 _).mpr ⟨(2 : Fin 5),rfl⟩
    · rw [h]; exact (mem_natCast_iff_exists_fin 5 _).mpr ⟨(3 : Fin 5),rfl⟩
    · rw [h]; exact (mem_natCast_iff_exists_fin 5 _).mpr ⟨(4 : Fin 5),rfl⟩
  · intro h
    obtain ⟨i,hi⟩ := (mem_natCast_iff_exists_fin 5 _).mp h
    rw [hi]
    fin_cases i <;> simp

theorem eval_boundedGodelPresentationCodeGraph {ξ : Type*} {j : ℕ}
    (p n c v : Semiterm ℒₛₑₜ ξ j) (e : Fin j → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelPresentationCodeGraph p n c v) ↔
      p.valm V e ε = internalGodelPresentationCode (n.valm V e ε) (c.valm V e ε) (v.valm V e ε) := by
  have hLift (a b : V) (t : Semiterm ℒₛₑₜ ξ j) :
      (boundedLiftTerm 2 t).valm V (a :> b :> e) ε = t.valm V e ε :=
    eval_boundedLiftTerm 2 ![a,b] e ε t
  simp only [boundedGodelPresentationCodeGraph,eval_boundedPairComponents,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,eval_boundedKPairGraph_iff,
    Semiformula.eval_rel₂,Semiterm.val_bvar,Matrix.cons_val,hLift]
  change (∃ a b : V,p.valm V e ε = ⟨a,b⟩ₖ ∧
    a = ⟨n.valm V e ε,c.valm V e ε⟩ₖ ∧ b = v.valm V e ε) ↔ _
  constructor
  · rintro ⟨a,b,hP,rfl,rfl⟩
    exact hP
  · intro h
    exact ⟨_,_,h,rfl,rfl⟩

theorem eval_boundedGodelPresentationPrimitiveExpressionGraph {ξ : Type*} {j : ℕ}
    (l z c d : Semiterm ℒₛₑₜ ξ j) (e : Fin j → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelPresentationPrimitiveExpressionGraph l z c d) ↔
      l.valm V e ε ∈ (godelOrderingLabelDomain : V) ∧
        z.valm V e ε = godelPresentationPrimitiveExpression (l.valm V e ε) (c.valm V e ε) (d.valm V e ε) := by
  have hLift (a b : V) (t : Semiterm ℒₛₑₜ ξ j) :
      (boundedLiftTerm 2 t).valm V (a :> b :> e) ε = t.valm V e ε :=
    eval_boundedLiftTerm 2 ![a,b] e ε t
  have hEval : Semiformula.Evalm V e ε (boundedGodelPresentationPrimitiveExpressionGraph l z c d) ↔
      ∃ o b : V, l.valm V e ε = ⟨o,b⟩ₖ ∧ o ∈ (5 : V) ∧
        ((b = (0 : V) ∧ z.valm V e ε = internalGodelBinary o (c.valm V e ε) (d.valm V e ε)) ∨
          (b = (1 : V) ∧ z.valm V e ε = internalGodelUnary o (c.valm V e ε))) := by
    simp only [boundedGodelPresentationPrimitiveExpressionGraph,eval_boundedPairComponents,
      LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
      LogicalConnective.HomClass.map_or,LogicalConnective.Prop.or_eq,eval_boundedGodelPrimitiveOperationIndex,
      eval_boundedNumeralGraph_iff,eval_boundedGodelNativeBinaryConstructor,
      eval_boundedGodelNativeUnaryConstructor,Semiterm.val_bvar,Matrix.cons_val,hLift,cast_zero_def,cast_one_def]
  rw [hEval]
  constructor
  · rintro ⟨o,b,hL,ho,h⟩
    rcases h with ⟨rfl,hZ⟩ | ⟨rfl,hZ⟩
    · refine ⟨mem_prod_iff.mpr ⟨o,ho,0,?_,hL⟩,?_⟩
      · exact (mem_natCast_iff_exists_fin 2 _).mpr ⟨(0 : Fin 2),rfl⟩
      · simpa only [hL,godelPresentationPrimitiveExpression,kpair.π₁_kpair,kpair.π₂_kpair,if_pos rfl] using hZ
    · refine ⟨mem_prod_iff.mpr ⟨o,ho,1,?_,hL⟩,?_⟩
      · exact (mem_natCast_iff_exists_fin 2 _).mpr ⟨(1 : Fin 2),rfl⟩
      · simpa only [hL,godelPresentationPrimitiveExpression,kpair.π₁_kpair,kpair.π₂_kpair,if_neg one_ne_zero] using hZ
  · rintro ⟨hL,hZ⟩
    obtain ⟨o,ho,b,hb,hL⟩ := mem_prod_iff.mp hL
    obtain ⟨i,hi⟩ := (mem_natCast_iff_exists_fin 2 _).mp hb
    subst b
    refine ⟨o,_,hL,ho,?_⟩
    fin_cases i
    · left
      refine ⟨rfl,?_⟩
      simpa only [hL,godelPresentationPrimitiveExpression,kpair.π₁_kpair,kpair.π₂_kpair,cast_zero_def,if_pos rfl] using hZ
    · right
      refine ⟨rfl,?_⟩
      simpa only [hL,godelPresentationPrimitiveExpression,kpair.π₁_kpair,kpair.π₂_kpair,cast_one_def,if_neg one_ne_zero] using hZ

def IsGodelPresentationPrimitiveOperation (l p q t : V) : Prop :=
  ∃ n c d v : V, p = internalGodelPresentationCode n c v ∧ q = internalGodelPresentationCode n d v ∧
    l ∈ (godelOrderingLabelDomain : V) ∧ t = internalGodelPresentationCode n (godelPresentationPrimitiveExpression l c d) v

theorem isGodelPresentationPrimitiveOperation_code_iff {l n c d v t : V} :
    IsGodelPresentationPrimitiveOperation l (internalGodelPresentationCode n c v)
      (internalGodelPresentationCode n d v) t ↔
      l ∈ (godelOrderingLabelDomain : V) ∧ t = internalGodelPresentationCode n (godelPresentationPrimitiveExpression l c d) v := by
  constructor
  · rintro ⟨m,a,b,w,hP,hQ,hl,ht⟩
    obtain ⟨rfl,rfl,rfl⟩ := internalGodelPresentationCode_eq_iff.mp hP
    have hd : d = b := (internalGodelPresentationCode_eq_iff.mp hQ).2.1
    exact ⟨hl,hd.symm ▸ ht⟩
  · rintro ⟨hl,ht⟩
    exact ⟨n,c,d,v,rfl,rfl,hl,ht⟩

private theorem primitive_witness_eval (e : Fin 9 → V) :
    V ⊧/e boundedGodelPresentationPrimitiveOperationWitness ↔
      e 6 = internalGodelPresentationCode (e 4) (e 3) (e 1) ∧
        e 7 = internalGodelPresentationCode (e 4) (e 2) (e 1) ∧
        e 8 = internalGodelPresentationCode (e 4) (e 0) (e 1) ∧
        e 5 ∈ (godelOrderingLabelDomain : V) ∧ e 0 = godelPresentationPrimitiveExpression (e 5) (e 3) (e 2) := by
  simp only [boundedGodelPresentationPrimitiveOperationWitness,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,eval_boundedGodelPresentationCodeGraph,
    eval_boundedGodelPresentationPrimitiveExpressionGraph,Semiterm.val_bvar]

private theorem primitive_pair_coordinates {M x y : V} (hM : IsTransitive M)
    (hp : (⟨x,y⟩ₖ : V) ∈ M) : x ∈ M ∧ y ∈ M := by
  have hxy : doubleton x y ∈ M := hM.transitive _ hp _ (by simp [SetTheory.kpair,← pair_eq_doubleton])
  exact ⟨hM.transitive _ hxy _ (by simp),hM.transitive _ hxy _ (by simp)⟩

theorem evalInSet_godelPresentationPrimitiveOperationFormula {M l p q t : V}
    (hM : IsTransitive M) (_hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (hl : l ∈ M) (hp : p ∈ M) (hq : q ∈ M) (ht : t ∈ M) :
    evalInSet M ![l,p,q,t] Empty.elim godelPresentationPrimitiveOperationFormula ↔
      IsGodelPresentationPrimitiveOperation l p q t := by
  have hAt (n c d v a : V) (hn : n ∈ M) (hc : c ∈ M) (hd : d ∈ M) (hv : v ∈ M) (ha : a ∈ M) :
      evalInSet M (a :> v :> d :> c :> n :> ![l,p,q,t]) Empty.elim
        boundedGodelPresentationPrimitiveOperationWitness ↔
      p = internalGodelPresentationCode n c v ∧ q = internalGodelPresentationCode n d v ∧
        t = internalGodelPresentationCode n a v ∧ l ∈ (godelOrderingLabelDomain : V) ∧
          a = godelPresentationPrimitiveExpression l c d := by
    let e : Fin 9 → V := a :> v :> d :> c :> n :> ![l,p,q,t]
    have he : ∀ i,e i ∈ M := Fin.cases ha (Fin.cases hv (Fin.cases hd (Fin.cases hc
      (Fin.cases hn (Fin.cases hl (Fin.cases hp (Fin.cases hq (Fin.cases ht (fun i ↦ Fin.elim0 i)))))))))
    exact (boundedGodelPresentationPrimitiveOperationWitness_membershipBounded.evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦ nomatch i)).trans (primitive_witness_eval e)
  simp only [godelPresentationPrimitiveOperationFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨n,hn,c,hc,d,hd,v,hv,a,ha,h⟩
    obtain ⟨hP,hQ,hT,hL,rfl⟩ := (hAt n c d v a hn hc hd hv ha).mp h
    exact ⟨n,c,d,v,hP,hQ,hL,hT⟩
  · rintro ⟨n,c,d,v,hP,hQ,hL,hT⟩
    have hP0 : internalGodelPresentationCode n c v ∈ M := hP ▸ hp
    have hQ0 : internalGodelPresentationCode n d v ∈ M := hQ ▸ hq
    have hT0 : internalGodelPresentationCode n (godelPresentationPrimitiveExpression l c d) v ∈ M := hT ▸ ht
    have hpc : (⟨⟨n,c⟩ₖ,v⟩ₖ : V) ∈ M := by simpa only [internalGodelPresentationCode,internalGodelSubsetQuery] using hP0
    have hqc : (⟨⟨n,d⟩ₖ,v⟩ₖ : V) ∈ M := by simpa only [internalGodelPresentationCode,internalGodelSubsetQuery] using hQ0
    have htc : (⟨⟨n,godelPresentationPrimitiveExpression l c d⟩ₖ,v⟩ₖ : V) ∈ M := by
      simpa only [internalGodelPresentationCode,internalGodelSubsetQuery] using hT0
    obtain ⟨hNC,hv⟩ := primitive_pair_coordinates hM hpc
    obtain ⟨hn,hc⟩ := primitive_pair_coordinates hM hNC
    have hd := (primitive_pair_coordinates hM (primitive_pair_coordinates hM hqc).1).2
    have ha := (primitive_pair_coordinates hM (primitive_pair_coordinates hM htc).1).2
    exact ⟨n,hn,c,hc,d,hd,v,hv,_,ha,(hAt n c d v _ hn hc hd hv ha).mpr ⟨hP,hQ,hT,hL,rfl⟩⟩

variable [V ⊧ₘ* 𝗭𝗙]

theorem eval_godelPresentationPrimitiveExpression (e l c d : V) :
    internalGodelEval e (godelPresentationPrimitiveExpression l c d) =
      godelOrderingLabelValue l (internalGodelEval e c) (internalGodelEval e d) := by
  unfold godelPresentationPrimitiveExpression godelOrderingLabelValue
  split_ifs <;> simp only [internalGodelEval_binary,internalGodelEval_unary]

theorem godelPresentationPrimitiveExpression_isExpression {l N c d : V}
    (hl : l ∈ (godelOrderingLabelDomain : V))
    (hc : IsInternalGodelExpression N c) (hd : IsInternalGodelExpression N d) :
    IsInternalGodelExpression N (godelPresentationPrimitiveExpression l c d) := by
  obtain ⟨o,ho,b,hb,rfl⟩ := mem_prod_iff.mp hl
  obtain ⟨i,hi⟩ := (mem_natCast_iff_exists_fin 2 _).mp hb
  subst b
  fin_cases i
  · simpa only [godelPresentationPrimitiveExpression,kpair.π₁_kpair,kpair.π₂_kpair,
      cast_zero_def,if_pos rfl] using isInternalGodelExpression_binary_iff.mpr ⟨ho,hc,hd⟩
  · simpa only [godelPresentationPrimitiveExpression,kpair.π₁_kpair,kpair.π₂_kpair,
      cast_one_def,if_neg one_ne_zero] using isInternalGodelExpression_unary_iff.mpr ⟨ho,hc⟩

theorem IsGodelPresentationPrimitiveOperation.output_mem_pool {A l p q t : V}
    (h : IsGodelPresentationPrimitiveOperation l p q t)
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A) :
    t ∈ internalGodelPresentationPool A := by
  obtain ⟨n,c,d,v,rfl,rfl,hl,rfl⟩ := h
  obtain ⟨hc,hv⟩ := internalGodelPresentationCode_mem_pool_iff.mp hp
  have hd := (internalGodelPresentationCode_mem_pool_iff.mp hq).1
  exact internalGodelPresentationCode_mem_pool_iff.mpr
    ⟨godelPresentationPrimitiveExpression_isExpression hl hc hd,hv⟩

theorem IsGodelPresentationPrimitiveOperation.output_mem_constructibleHierarchy_advance_five
    {α l p q t : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (h : IsGodelPresentationPrimitiveOperation l p q t)
    (hp : p ∈ internalGodelPresentationPool (constructibleHierarchy α))
    (hq : q ∈ internalGodelPresentationPool (constructibleHierarchy α)) :
    t ∈ constructibleHierarchy (constructibleStageAdvance α 5) :=
  internalGodelPresentationPool_subset_constructibleHierarchy_advance_five hα hω _ (h.output_mem_pool hp hq)

end LO.FirstOrder.SetTheory
