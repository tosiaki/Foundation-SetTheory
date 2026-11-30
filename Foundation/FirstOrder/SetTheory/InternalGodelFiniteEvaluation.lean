module

public import Foundation.FirstOrder.SetTheory.InternalGodelGeneration
public import Foundation.FirstOrder.SetTheory.GodelFiniteSupport
public import Foundation.FirstOrder.SetTheory.RankRecursionCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetHFFunctionBounds
public import Foundation.FirstOrder.SetTheory.InternalSetSyntaxRankBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- One sparse computation row. Grammar and evaluation are certified
together. Only genuine variable, binary, and unary constructors are
accepted; every actual child must belong to the supplied domain. -/
def InternalGodelEvaluationRow (n e D f c y : V) : Prop :=
  (∃ i ∈ n, c = internalGodelVar i ∧ y = e ‘ i) ∨
  (∃ o ∈ (5 : V), ∃ p ∈ D, ∃ q ∈ D,
    c = internalGodelBinary o p q ∧
      y = internalGodelBinaryValue o (f ‘ p) (f ‘ q)) ∨
  (∃ o ∈ (5 : V), ∃ p ∈ D, c = internalGodelUnary o p ∧
    y = internalGodelUnaryValue o (f ‘ p))

instance InternalGodelEvaluationRow.definable :
    Language.Definable ℒₛₑₜ (fun w : Fin 6 → V ↦
      InternalGodelEvaluationRow (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)) := by
  unfold InternalGodelEvaluationRow
  definability

/-- A rank-free native graph predicate for a sparse finite expression
computation. Finiteness is needed for local witness existence, not for
soundness; malformed constructor rows cannot satisfy this predicate. -/
def IsInternalGodelEvaluationGraph (n e f : V) : Prop :=
  n ∈ (ω : V) ∧ IsFunction f ∧
    ∀ c ∈ domain f, InternalGodelEvaluationRow n e (domain f) f c (f ‘ c)

instance IsInternalGodelEvaluationGraph.definable :
    ℒₛₑₜ-relation₃[V] IsInternalGodelEvaluationGraph := by
  unfold IsInternalGodelEvaluationGraph
  definability

/-- Every valid native expression is hereditarily finite, including
expressions of internally nonstandard finite arity and depth. -/
theorem IsInternalGodelExpression.mem_cumulativeHierarchy_omega {n c : V}
    (hc : IsInternalGodelExpression n c) : c ∈ cumulativeHierarchy (ω : V) := by
  apply IsInternalGodelExpression.induction
    (fun _ c ↦ c ∈ cumulativeHierarchy (ω : V)) (by definability) ?_ ?_ ?_ hc
  · intro n i hn hi
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
      (mem_cumulativeHierarchy_omega_of_mem_omega (IsOrdinal.ω.transitive n hn i hi))
  · intro n o p q ho _hp _hq ihp ihq
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega one_mem_ω)
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        (mem_cumulativeHierarchy_omega_of_mem_omega
          (IsOrdinal.ω.transitive (5 : V) (ofNat_mem_ω 5) o ho))
        (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy ihp ihq))
  · intro n o p ho _hp ihp
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega two_mem_ω)
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        (mem_cumulativeHierarchy_omega_of_mem_omega
          (IsOrdinal.ω.transitive (5 : V) (ofNat_mem_ω 5) o ho)) ihp)

/-- Every row of a sparse native graph has the genuine native grammar
and evaluates to the unchanged global evaluator. Native rank induction,
not external well-foundedness or standardness, proves soundness. -/
theorem IsInternalGodelEvaluationGraph.correct {n e f c : V}
    (hf : IsInternalGodelEvaluationGraph n e f) (hc : c ∈ domain f) :
    IsInternalGodelExpression n c ∧ f ‘ c = internalGodelEval e c := by
  have hAll : ∀ c : V, True → ∀ n e f, IsInternalGodelEvaluationGraph n e f →
      c ∈ domain f → IsInternalGodelExpression n c ∧ f ‘ c = internalGodelEval e c := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ ∀ n e f, IsInternalGodelEvaluationGraph n e f → c ∈ domain f →
        IsInternalGodelExpression n c ∧ f ‘ c = internalGodelEval e c) (by definability)
    intro c _ ih n e f hf hc
    rcases hf.2.2 c hc with ⟨i,hi,rfl,hy⟩ |
      ⟨o,ho,p,hp,q,hq,rfl,hy⟩ | ⟨o,ho,p,hp,rfl,hy⟩
    · exact ⟨isInternalGodelExpression_var_iff.mpr ⟨hf.1,hi⟩,
        hy.trans (internalGodelEval_var e i).symm⟩
    · obtain ⟨hpg,hpv⟩ := ih p trivial (rank_lt_internalGodelBinary_left o p q) n e f hf hp
      obtain ⟨hqg,hqv⟩ := ih q trivial (rank_lt_internalGodelBinary_right o p q) n e f hf hq
      refine ⟨isInternalGodelExpression_binary_iff.mpr ⟨ho,hpg,hqg⟩,?_⟩
      rw [hy,hpv,hqv,internalGodelEval_binary]
    · obtain ⟨hpg,hpv⟩ := ih p trivial (rank_lt_internalGodelUnary o p) n e f hf hp
      refine ⟨isInternalGodelExpression_unary_iff.mpr ⟨ho,hpg⟩,?_⟩
      rw [hy,hpv,internalGodelEval_unary]
  exact hAll c trivial n e f hf hc

theorem IsInternalGodelEvaluationGraph.pair_correct {n e f c y : V}
    (hf : IsInternalGodelEvaluationGraph n e f) (hcy : ⟨c,y⟩ₖ ∈ f) :
    IsInternalGodelExpression n c ∧ y = internalGodelEval e c := by
  obtain ⟨hg,hv⟩ := hf.correct (mem_domain_of_kpair_mem hcy)
  exact ⟨hg,(value_eq_of_kpair_mem hf.2.1.mem_function hcy).symm.trans hv⟩

/-- A fixed native finite support: all valid expressions in one finite
rank stage. The actual evaluator is only restricted, never redefined. -/
noncomputable def internalGodelEvaluationSupport (n c : V) : V :=
  {p ∈ cumulativeHierarchy (succ (rank c)); IsInternalGodelExpression n p}

instance internalGodelEvaluationSupport.definable :
    ℒₛₑₜ-function₂[V] internalGodelEvaluationSupport := by
  have hd : ℒₛₑₜ-relation₃[V] (fun D n c ↦ ∀ p,
      p ∈ D ↔ p ∈ cumulativeHierarchy (succ (rank c)) ∧ IsInternalGodelExpression n p) := by
    definability
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff,internalGodelEvaluationSupport,mem_sep_iff]
  rfl

theorem mem_internalGodelEvaluationSupport {n c p : V} :
    p ∈ internalGodelEvaluationSupport n c ↔
      p ∈ cumulativeHierarchy (succ (rank c)) ∧ IsInternalGodelExpression n p :=
  mem_sep_iff

theorem internalGodelEvaluationSupport_finite {n c : V}
    (hc : c ∈ cumulativeHierarchy (ω : V)) : IsFinite (internalGodelEvaluationSupport n c) :=
  IsFinite.of_subset sep_subset (isFinite_of_mem_cumulativeHierarchy_omega
    (cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega
      (ω_succ_closed (rank_mem_omega_of_mem_cumulativeHierarchy_omega hc))))

/-- Restricting the existing evaluator to this support supplies all
constructor dependencies. No unrelated truth-assignment sets occur. -/
theorem internalGodelEvaluationSupport_graph {n c : V}
    (hc : IsInternalGodelExpression n c) (e : V) :
    IsInternalGodelEvaluationGraph n e
      (classFunctionRestriction (internalGodelEval e) (by definability)
        (internalGodelEvaluationSupport n c)) := by
  let D := internalGodelEvaluationSupport n c
  let f := classFunctionRestriction (internalGodelEval e) (by definability) D
  letI := rank_isOrdinal c
  have hDom : domain f = D := domain_classFunctionRestriction _ _ _
  have hValue {p : V} (hp : p ∈ D) : f ‘ p = internalGodelEval e p :=
    value_eq_of_kpair_mem (IsFunction.mem_function f)
      (kpair_mem_classFunctionRestriction.mpr ⟨hp,rfl⟩)
  have hDown {p q : V} (hp : p ∈ D) (hq : IsInternalGodelExpression n q)
      (hRank : rank q ∈ rank p) : q ∈ D := by
    apply mem_internalGodelEvaluationSupport.mpr
    exact ⟨cumulativeHierarchy_rank_closed (IsOrdinal.succ (α := rank c)) p
      (mem_internalGodelEvaluationSupport.mp hp).1 q
      ((mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mpr hRank),hq⟩
  refine ⟨hc.1,inferInstance,?_⟩
  intro p hp
  have hpD : p ∈ D := hDom ▸ hp
  have hpg := (mem_internalGodelEvaluationSupport.mp hpD).2
  change InternalGodelEvaluationRow n e (domain f) f p (f ‘ p)
  rw [hDom,hValue hpD]
  rcases hpg.cases with ⟨i,hi,rfl⟩ | ⟨o,ho,a,b,rfl,ha,hb⟩ | ⟨o,ho,a,rfl,ha⟩
  · exact Or.inl ⟨i,hi,rfl,internalGodelEval_var e i⟩
  · have haD := hDown hpD ha (rank_lt_internalGodelBinary_left o a b)
    have hbD := hDown hpD hb (rank_lt_internalGodelBinary_right o a b)
    exact Or.inr (Or.inl ⟨o,ho,a,haD,b,hbD,rfl,by
      rw [hValue haD,hValue hbD,internalGodelEval_binary]⟩)
  · have haD := hDown hpD ha (rank_lt_internalGodelUnary o a)
    exact Or.inr (Or.inr ⟨o,ho,a,haD,rfl,by
      rw [hValue haD,internalGodelEval_unary]⟩)

/-- On an HF native code, the sparse evaluator graph is internally
finite even when the evaluated sets are infinite. -/
theorem internalGodelEvaluationSupport_graph_finite {n c : V}
    (hc : c ∈ cumulativeHierarchy (ω : V)) (e : V) :
    IsFinite (classFunctionRestriction (internalGodelEval e) (by definability)
      (internalGodelEvaluationSupport n c)) := by
  apply IsFunction.finite_of_finite_domain
  simpa only [domain_classFunctionRestriction] using internalGodelEvaluationSupport_finite (n := n) hc

/-- A genuine native finite computation graph is a member of a closed
set. Only its individual values are required to belong to that set;
the set need not satisfy ZF or contain a whole omega-stage hull. -/
theorem exists_internalGodelEvaluationGraph_mem {M n c e : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M)) (hEmpty : (∅ : V) ∈ M)
    (hc : IsInternalGodelExpression n c) (hcHF : c ∈ cumulativeHierarchy (ω : V))
    (he : ∀ i ∈ n, e ‘ i ∈ M) :
    ∃ f ∈ M, IsFinite f ∧ IsInternalGodelEvaluationGraph n e f ∧
      ⟨c,internalGodelEval e c⟩ₖ ∈ f := by
  let D := internalGodelEvaluationSupport n c
  let f := classFunctionRestriction (internalGodelEval e) (by definability) D
  have hfFin : IsFinite f := internalGodelEvaluationSupport_graph_finite hcHF e
  have hSub : f ⊆ M := by
    intro row hrow
    obtain ⟨p,hp,rfl⟩ := mem_classFunctionRestriction.mp hrow
    have hpM : p ∈ M := hM.hf_subset hEmpty p
      ((cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive
        (cumulativeHierarchy (succ (rank c)))
        (cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega
          (ω_succ_closed (rank_mem_omega_of_mem_cumulativeHierarchy_omega hcHF)))
        p (mem_internalGodelEvaluationSupport.mp hp).1)
    exact hM.kpair hpM
      ((mem_internalGodelEvaluationSupport.mp hp).2.eval_mem_definableClass
        (by definability) hM e he)
  refine ⟨f,hM.finite_subset_mem hEmpty hfFin hSub,hfFin,
    internalGodelEvaluationSupport_graph hc e,?_⟩
  exact kpair_mem_classFunctionRestriction.mpr
    ⟨mem_internalGodelEvaluationSupport.mpr ⟨mem_cumulativeHierarchy_succ_rank c,hc⟩,rfl⟩

theorem IsInternalGodelExpression.exists_finite_evaluationGraph_mem {M n c e : V}
    (hc : IsInternalGodelExpression n c)
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M)) (hEmpty : (∅ : V) ∈ M)
    (he : ∀ i ∈ n, e ‘ i ∈ M) :
    ∃ f ∈ M, IsFinite f ∧ IsInternalGodelEvaluationGraph n e f ∧
      ⟨c,internalGodelEval e c⟩ₖ ∈ f :=
  exists_internalGodelEvaluationGraph_mem hM hEmpty hc hc.mem_cumulativeHierarchy_omega he

end LO.FirstOrder.SetTheory
