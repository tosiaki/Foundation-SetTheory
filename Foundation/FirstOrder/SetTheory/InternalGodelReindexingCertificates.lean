module

public import Foundation.FirstOrder.SetTheory.InternalGodelReindexing
public import Foundation.FirstOrder.SetTheory.InternalGodelFiniteEvaluation
public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionNativeConstructors
public import Foundation.FirstOrder.SetTheory.InternalGodelLocalGeneration
public import Foundation.FirstOrder.SetTheory.RankStageFunctionBounds
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A sparse syntax-rebuilding row. Source children are actual graph
keys; variable payloads use the unchanged total raw map lookup. -/
def InternalGodelReindexRow (σ D f c y : V) : Prop :=
  (∃ i, c = internalGodelVar i ∧ y = internalGodelVar (σ ‘ i)) ∨
  (∃ o ∈ (5 : V), ∃ a ∈ D, ∃ b ∈ D,
    c = internalGodelBinary o a b ∧ y = internalGodelBinary o (f ‘ a) (f ‘ b)) ∨
  (∃ o ∈ (5 : V), ∃ a ∈ D,
    c = internalGodelUnary o a ∧ y = internalGodelUnary o (f ‘ a))

instance InternalGodelReindexRow.definable :
    ℒₛₑₜ-relation₅[V] InternalGodelReindexRow := by
  unfold InternalGodelReindexRow
  definability

def IsInternalGodelReindexGraph (σ f : V) : Prop :=
  IsFunction f ∧ ∀ c ∈ domain f, InternalGodelReindexRow σ (domain f) f c (f ‘ c)

instance IsInternalGodelReindexGraph.definable :
    ℒₛₑₜ-relation[V] IsInternalGodelReindexGraph := by
  unfold IsInternalGodelReindexGraph
  definability

/-- Rank induction is native to the ambient model. Histories need not
be externally finite and no arity or grammar premise is needed for soundness. -/
theorem internalGodelReindexGraph_correct {σ f c : V}
    (hf : IsInternalGodelReindexGraph σ f) (hc : c ∈ domain f) :
    f ‘ c = internalGodelReindex σ c := by
  have hAll : ∀ c : V, True → ∀ σ f, IsInternalGodelReindexGraph σ f →
      c ∈ domain f → f ‘ c = internalGodelReindex σ c := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ ∀ σ f, IsInternalGodelReindexGraph σ f →
        c ∈ domain f → f ‘ c = internalGodelReindex σ c) (by definability)
    intro c _ ih σ f hf hc
    rcases hf.2 c hc with ⟨i,rfl,hy⟩ | ⟨o,_ho,a,ha,b,hb,rfl,hy⟩ | ⟨o,_ho,a,ha,rfl,hy⟩
    · exact hy.trans (internalGodelReindex_var σ i).symm
    · rw [hy,ih a trivial (rank_lt_internalGodelBinary_left o a b) σ f hf ha,
        ih b trivial (rank_lt_internalGodelBinary_right o a b) σ f hf hb,internalGodelReindex_binary]
    · rw [hy,ih a trivial (rank_lt_internalGodelUnary o a) σ f hf ha,internalGodelReindex_unary]
  exact hAll c trivial σ f hf hc

theorem internalGodelReindexGraph_pair_correct {σ f c y : V}
    (hf : IsInternalGodelReindexGraph σ f) (hPair : (⟨c,y⟩ₖ : V) ∈ f) :
    y = internalGodelReindex σ c :=
  (value_eq_of_kpair_mem hf.1.mem_function hPair).symm.trans
    (internalGodelReindexGraph_correct hf (mem_domain_of_kpair_mem hPair))

/-- HF of the raw reindexing map suffices for output HF. Its entries
need not themselves be natural numbers; target grammar is a separate fact. -/
theorem internalGodelReindex_mem_cumulativeHierarchy_omega_of_hf {n c σ : V}
    (hc : IsInternalGodelExpression n c) (hσ : σ ∈ cumulativeHierarchy (ω : V)) :
    internalGodelReindex σ c ∈ cumulativeHierarchy (ω : V) := by
  have hAll : ∀ n c : V, IsInternalGodelExpression n c → ∀ σ,
      σ ∈ cumulativeHierarchy (ω : V) → internalGodelReindex σ c ∈ cumulativeHierarchy (ω : V) := by
    intro n c hc
    apply IsInternalGodelExpression.induction
      (fun n c ↦ ∀ σ, σ ∈ cumulativeHierarchy (ω : V) →
        internalGodelReindex σ c ∈ cumulativeHierarchy (ω : V)) (by definability) ?_ ?_ ?_ hc
    · intro n i _hn _hi σ hσ
      rw [internalGodelReindex_var]
      exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
        (IsOrdinal.ω.value_mem_cumulativeHierarchy hσ i)
    · intro n o a b ho _ha _hb ihA ihB σ hσ
      rw [internalGodelReindex_binary]
      exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        (mem_cumulativeHierarchy_omega_of_mem_omega one_mem_ω)
        (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega
            (IsOrdinal.ω.transitive (5 : V) (ofNat_mem_ω 5) o ho))
          (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy (ihA σ hσ) (ihB σ hσ)))
    · intro n o a ho _ha ih σ hσ
      rw [internalGodelReindex_unary]
      exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        (mem_cumulativeHierarchy_omega_of_mem_omega two_mem_ω)
        (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega
            (IsOrdinal.ω.transitive (5 : V) (ofNat_mem_ω 5) o ho)) (ih σ hσ))
  exact hAll n c hc σ hσ

theorem internalGodelReindexMap_mem_cumulativeHierarchy_omega {n m σ : V}
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V)) (hσ : σ ∈ m ^ n) :
    σ ∈ cumulativeHierarchy (ω : V) := by
  apply (IsFunction.of_mem hσ).mem_cumulativeHierarchy_of_finite_domain isLimitOrdinal_omega
  · rw [domain_eq_of_mem_function hσ]
    exact mem_cumulativeHierarchy_omega_of_mem_omega hn
  · rw [domain_eq_of_mem_function hσ]
    exact IsFinite.of_mem_ω hn
  · intro i hi
    have hi' : i ∈ n := domain_eq_of_mem_function hσ ▸ hi
    exact mem_cumulativeHierarchy_omega_of_mem_omega
      (IsOrdinal.ω.transitive m hm _ (range_subset_of_mem_function hσ _ (value_mem_range hσ hi')))
/-- The existing finite source support is reused. This graph stores only
one actual reindexed value per source subexpression, never a whole table. -/
noncomputable def internalGodelReindexFiniteGraph (σ n c : V) : V :=
  classFunctionRestriction (internalGodelReindex σ) (by definability) (internalGodelEvaluationSupport n c)

theorem internalGodelReindexFiniteGraph_isGraph {σ n c : V}
    (_hc : IsInternalGodelExpression n c) :
    IsInternalGodelReindexGraph σ (internalGodelReindexFiniteGraph σ n c) := by
  let D := internalGodelEvaluationSupport n c
  let f := internalGodelReindexFiniteGraph σ n c
  letI := rank_isOrdinal c
  have hDom : domain f = D := domain_classFunctionRestriction _ _ _
  have hValue {a : V} (ha : a ∈ D) : f ‘ a = internalGodelReindex σ a :=
    value_eq_of_kpair_mem (classFunctionRestriction.isFunction _ _ _).mem_function
      (kpair_mem_classFunctionRestriction.mpr ⟨ha,rfl⟩)
  have hDown {a b : V} (ha : a ∈ D) (hb : IsInternalGodelExpression n b)
      (hRank : rank b ∈ rank a) : b ∈ D :=
    mem_internalGodelEvaluationSupport.mpr
      ⟨cumulativeHierarchy_rank_closed (IsOrdinal.succ (α := rank c)) a
        (mem_internalGodelEvaluationSupport.mp ha).1 b
        ((mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal a)).mpr hRank),hb⟩
  refine ⟨classFunctionRestriction.isFunction _ _ _,?_⟩
  intro a ha
  have haD : a ∈ D := hDom ▸ ha
  have hAG := (mem_internalGodelEvaluationSupport.mp haD).2
  change InternalGodelReindexRow σ (domain f) f a (f ‘ a)
  rw [hDom,hValue haD]
  rcases hAG.cases with ⟨i,_hi,rfl⟩ | ⟨o,ho,b,d,rfl,hb,hd⟩ | ⟨o,ho,b,rfl,hb⟩
  · exact .inl ⟨i,rfl,internalGodelReindex_var σ i⟩
  · have hB := hDown haD hb (rank_lt_internalGodelBinary_left o b d)
    have hD := hDown haD hd (rank_lt_internalGodelBinary_right o b d)
    exact .inr (.inl ⟨o,ho,b,hB,d,hD,rfl,by
      rw [hValue hB,hValue hD,internalGodelReindex_binary]⟩)
  · have hB := hDown haD hb (rank_lt_internalGodelUnary o b)
    exact .inr (.inr ⟨o,ho,b,hB,rfl,by rw [hValue hB,internalGodelReindex_unary]⟩)

theorem internalGodelReindexFiniteGraph_mem_cumulativeHierarchy_omega {σ n c : V}
    (hc : IsInternalGodelExpression n c) (hσ : σ ∈ cumulativeHierarchy (ω : V)) :
    internalGodelReindexFiniteGraph σ n c ∈ cumulativeHierarchy (ω : V) := by
  have hStage := cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega
    (ω_succ_closed (rank_mem_omega_of_mem_cumulativeHierarchy_omega hc.mem_cumulativeHierarchy_omega))
  have hD : internalGodelEvaluationSupport n c ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset hStage sep_subset
  apply classFunctionRestriction_mem_cumulativeHierarchy_omega _ _ hD
  intro a ha
  exact internalGodelReindex_mem_cumulativeHierarchy_omega_of_hf
    (mem_internalGodelEvaluationSupport.mp ha).2 hσ

theorem internalGodelReindexFiniteGraph_pair {σ n c : V}
    (hc : IsInternalGodelExpression n c) :
    (⟨c,internalGodelReindex σ c⟩ₖ : V) ∈ internalGodelReindexFiniteGraph σ n c :=
  kpair_mem_classFunctionRestriction.mpr
    ⟨mem_internalGodelEvaluationSupport.mpr ⟨mem_cumulativeHierarchy_succ_rank c,hc⟩,rfl⟩

def boundedInternalGodelReindexVariableRow (y c σ : Semiterm ℒₛₑₜ ξ k) :
    Semiformula ℒₛₑₜ ξ k :=
  boundedPairComponents c (boundedNumeralGraph 0 #0 ⋏
    boundedPairComponents (boundedLiftTerm 2 y) (boundedNumeralGraph 0 #0 ⋏
      boundedValueGraph #1 (boundedLiftTerm 4 σ) #3))

theorem boundedInternalGodelReindexVariableRow_membershipBounded
    (y c σ : Semiterm ℒₛₑₜ ξ k) :
    IsMembershipBounded (boundedInternalGodelReindexVariableRow y c σ) :=
  boundedPairComponents_membershipBounded c
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedPairComponents_membershipBounded _
        (.and (boundedNumeralGraph_membershipBounded _ _) (boundedValueGraph_membershipBounded _ _ _))))

private theorem reindex_disj_bounded (φ : Fin m → Semiformula ℒₛₑₜ ξ k)
    (hφ : ∀ i, IsMembershipBounded (φ i)) : IsMembershipBounded (Matrix.disj φ) := by
  induction m with
  | zero => exact .falsum
  | succ m ih => exact .or (hφ 0) (ih (fun i ↦ φ i.succ) (fun i ↦ hφ i.succ))

def boundedInternalGodelReindexRow (y c σ D f B : Semiterm ℒₛₑₜ ξ k) :
    Semiformula ℒₛₑₜ ξ k :=
  boundedInternalGodelReindexVariableRow y c σ ⋎
    ((Matrix.disj fun j : Fin 5 ↦ membershipBex D (membershipBex (Rew.bShift D)
      (membershipBex (boundedLiftTerm 2 B) (membershipBex (boundedLiftTerm 3 B)
        (boundedGodelBinaryConstructor j (boundedLiftTerm 4 c) #3 #2 ⋏
          (boundedPairMemGraph (boundedLiftTerm 4 f) #3 #1 ⋏
            (boundedPairMemGraph (boundedLiftTerm 4 f) #2 #0 ⋏
              boundedGodelBinaryConstructor j (boundedLiftTerm 4 y) #1 #0))))))) ⋎
      (Matrix.disj fun j : Fin 5 ↦ membershipBex D (membershipBex (Rew.bShift B)
        (boundedGodelUnaryConstructor j (boundedLiftTerm 2 c) #1 ⋏
          (boundedPairMemGraph (boundedLiftTerm 2 f) #1 #0 ⋏
            boundedGodelUnaryConstructor j (boundedLiftTerm 2 y) #0)))))

theorem boundedInternalGodelReindexRow_membershipBounded
    (y c σ D f B : Semiterm ℒₛₑₜ ξ k) :
    IsMembershipBounded (boundedInternalGodelReindexRow y c σ D f B) :=
  .or (boundedInternalGodelReindexVariableRow_membershipBounded _ _ _)
    (.or (reindex_disj_bounded _ (fun _j ↦ .bex D (.bex _ (.bex _ (.bex _
      (.and (boundedGodelBinaryConstructor_membershipBounded _ _ _ _)
        (.and (boundedPairMemGraph_membershipBounded _ _ _)
          (.and (boundedPairMemGraph_membershipBounded _ _ _)
            (boundedGodelBinaryConstructor_membershipBounded _ _ _ _)))))))))
      (reindex_disj_bounded _ (fun _j ↦ .bex D (.bex _
        (.and (boundedGodelUnaryConstructor_membershipBounded _ _ _)
          (.and (boundedPairMemGraph_membershipBounded _ _ _)
            (boundedGodelUnaryConstructor_membershipBounded _ _ _)))))))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalGodelReindexVariableRow
    (y c σ : Semiterm ℒₛₑₜ ξ k) (w : Fin k → V) (ε : ξ → V) :
    Semiformula.Evalm V w ε (boundedInternalGodelReindexVariableRow y c σ) ↔
      ∃ i, c.valm V w ε = internalGodelVar i ∧
        y.valm V w ε = internalGodelVar ((σ.valm V w ε) ‘ i) := by
  have hLift2 (a b : V) :
      (boundedLiftTerm 2 y).valm V (a :> b :> w) ε = y.valm V w ε :=
    eval_boundedLiftTerm 2 ![a,b] w ε y
  have hLift4 (a b d r : V) :
      (boundedLiftTerm 4 σ).valm V (a :> b :> d :> r :> w) ε = σ.valm V w ε :=
    eval_boundedLiftTerm 4 ![a,b,d,r] w ε σ
  simp [-Defined.eval_iff,boundedInternalGodelReindexVariableRow,eval_boundedPairComponents,
    eval_boundedNumeralGraph_iff,eval_boundedValueGraph_iff,hLift2,hLift4,internalGodelVar]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem reindex_row_fin (σ D f c y : V) :
    InternalGodelReindexRow σ D f c y ↔
      (∃ i, c = internalGodelVar i ∧ y = internalGodelVar (σ ‘ i)) ∨
      (∃ j : Fin 5, ∃ a ∈ D, ∃ b ∈ D,
        c = internalGodelBinary (j.val : V) a b ∧
          y = internalGodelBinary (j.val : V) (f ‘ a) (f ‘ b)) ∨
      (∃ j : Fin 5, ∃ a ∈ D,
        c = internalGodelUnary (j.val : V) a ∧ y = internalGodelUnary (j.val : V) (f ‘ a)) := by
  constructor
  · rintro (h | ⟨o,ho,a,ha,b,hb,hc,hy⟩ | ⟨o,ho,a,ha,hc,hy⟩)
    · exact .inl h
    · obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
      exact .inr (.inl ⟨j,a,ha,b,hb,hc,hy⟩)
    · obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
      exact .inr (.inr ⟨j,a,ha,hc,hy⟩)
  · rintro (h | ⟨j,a,ha,b,hb,hc,hy⟩ | ⟨j,a,ha,hc,hy⟩)
    · exact .inl h
    · exact .inr (.inl ⟨(j.val : V),(mem_natCast_iff_exists_fin 5 _).mpr ⟨j,rfl⟩,a,ha,b,hb,hc,hy⟩)
    · exact .inr (.inr ⟨(j.val : V),(mem_natCast_iff_exists_fin 5 _).mpr ⟨j,rfl⟩,a,ha,hc,hy⟩)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalGodelReindexRow
    (y c σ D f B : Semiterm ℒₛₑₜ ξ k) (w : Fin k → V) (ε : ξ → V)
    (hf : f.valm V w ε ∈ B.valm V w ε ^ D.valm V w ε) :
    Semiformula.Evalm V w ε (boundedInternalGodelReindexRow y c σ D f B) ↔
      InternalGodelReindexRow (σ.valm V w ε) (D.valm V w ε) (f.valm V w ε)
        (c.valm V w ε) (y.valm V w ε) := by
  have hLift2 (a b : V) (t : Semiterm ℒₛₑₜ ξ k) :
      (boundedLiftTerm 2 t).valm V (a :> b :> w) ε = t.valm V w ε :=
    eval_boundedLiftTerm 2 ![a,b] w ε t
  have hLift3 (a b d : V) (t : Semiterm ℒₛₑₜ ξ k) :
      (boundedLiftTerm 3 t).valm V (a :> b :> d :> w) ε = t.valm V w ε :=
    eval_boundedLiftTerm 3 ![a,b,d] w ε t
  have hLift4 (a b d r : V) (t : Semiterm ℒₛₑₜ ξ k) :
      (boundedLiftTerm 4 t).valm V (a :> b :> d :> r :> w) ε = t.valm V w ε :=
    eval_boundedLiftTerm 4 ![a,b,d,r] w ε t
  have hRaw : Semiformula.Evalm V w ε (boundedInternalGodelReindexRow y c σ D f B) ↔
      (∃ i, c.valm V w ε = internalGodelVar i ∧
        y.valm V w ε = internalGodelVar ((σ.valm V w ε) ‘ i)) ∨
      (∃ j : Fin 5, ∃ a ∈ D.valm V w ε, ∃ b ∈ D.valm V w ε,
        ∃ u ∈ B.valm V w ε, ∃ v ∈ B.valm V w ε,
          c.valm V w ε = internalGodelBinary (j.val : V) a b ∧
          ⟨a,u⟩ₖ ∈ f.valm V w ε ∧ ⟨b,v⟩ₖ ∈ f.valm V w ε ∧
          y.valm V w ε = internalGodelBinary (j.val : V) u v) ∨
      (∃ j : Fin 5, ∃ a ∈ D.valm V w ε, ∃ u ∈ B.valm V w ε,
        c.valm V w ε = internalGodelUnary (j.val : V) a ∧
          ⟨a,u⟩ₖ ∈ f.valm V w ε ∧ y.valm V w ε = internalGodelUnary (j.val : V) u) := by
    simp only [boundedInternalGodelReindexRow,LogicalConnective.HomClass.map_or,
      LogicalConnective.HomClass.map_and,Matrix.disj_hom_prop,eval_membershipBex,
      eval_boundedInternalGodelReindexVariableRow,eval_boundedGodelBinaryConstructor,
      eval_boundedGodelUnaryConstructor,eval_boundedPairMemGraph_iff,
      hLift2,hLift3,hLift4,Semiterm.val_bShift,Semiterm.val_bvar]
    rfl
  rw [hRaw,reindex_row_fin]
  constructor
  · rintro (h | ⟨j,a,ha,b,hb,u,_hu,v,_hv,hc,hau,hbv,hy⟩ | ⟨j,a,ha,u,_hu,hc,hau,hy⟩)
    · exact .inl h
    · exact .inr (.inl ⟨j,a,ha,b,hb,hc,by
        rwa [value_eq_of_kpair_mem hf hau,value_eq_of_kpair_mem hf hbv]⟩)
    · exact .inr (.inr ⟨j,a,ha,hc,by rwa [value_eq_of_kpair_mem hf hau]⟩)
  · rintro (h | ⟨j,a,ha,b,hb,hc,hy⟩ | ⟨j,a,ha,hc,hy⟩)
    · exact .inl h
    · obtain ⟨u,hu,hau⟩ := exists_of_mem_function hf a ha
      obtain ⟨v,hv,hbv⟩ := exists_of_mem_function hf b hb
      exact .inr (.inl ⟨j,a,ha,b,hb,u,hu,v,hv,hc,hau,hbv,by
        simpa only [value_eq_of_kpair_mem hf hau,value_eq_of_kpair_mem hf hbv] using hy⟩)
    · obtain ⟨u,hu,hau⟩ := exists_of_mem_function hf a ha
      exact .inr (.inr ⟨j,a,ha,u,hu,hc,hau,by
        simpa only [value_eq_of_kpair_mem hf hau] using hy⟩)

def boundedInternalGodelReindexCertificate (σ D B f : Semiterm ℒₛₑₜ ξ k) :
    Semiformula ℒₛₑₜ ξ k :=
  boundedFunctionGraph f D B ⋏ membershipBall D (membershipBall (Rew.bShift B)
    (boundedPairMemGraph (boundedLiftTerm 2 f) #1 #0 ➝
      boundedInternalGodelReindexRow #0 #1 (boundedLiftTerm 2 σ)
        (boundedLiftTerm 2 D) (boundedLiftTerm 2 f) (boundedLiftTerm 2 B)))

theorem boundedInternalGodelReindexCertificate_membershipBounded
    (σ D B f : Semiterm ℒₛₑₜ ξ k) :
    IsMembershipBounded (boundedInternalGodelReindexCertificate σ D B f) :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.ball D (.ball _ ((boundedPairMemGraph_membershipBounded _ _ _).imp
      (boundedInternalGodelReindexRow_membershipBounded _ _ _ _ _ _))))

def boundedInternalGodelReindexWitnessGraph (y σ c D B f : Semiterm ℒₛₑₜ ξ k) :
    Semiformula ℒₛₑₜ ξ k :=
  .rel Language.Set.Rel.mem ![c,D] ⋏
    (boundedInternalGodelReindexCertificate σ D B f ⋏ boundedPairMemGraph f c y)

theorem boundedInternalGodelReindexWitnessGraph_membershipBounded
    (y σ c D B f : Semiterm ℒₛₑₜ ξ k) :
    IsMembershipBounded (boundedInternalGodelReindexWitnessGraph y σ c D B f) :=
  .and (.rel _ _) (.and (boundedInternalGodelReindexCertificate_membershipBounded _ _ _ _)
    (boundedPairMemGraph_membershipBounded _ _ _))

def boundedInternalGodelReindexWitness : Semisentence ℒₛₑₜ 6 :=
  boundedInternalGodelReindexWitnessGraph #0 #1 #2 #3 #4 #5

theorem boundedInternalGodelReindexWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelReindexWitness :=
  boundedInternalGodelReindexWitnessGraph_membershipBounded _ _ _ _ _ _

/-- The unrestricted witnesses are D,B,f, not a complete recursive table. -/
def internalGodelReindexVerifier : Semisentence ℒₛₑₜ 3 :=
  ∃⁰ ∃⁰ ∃⁰ boundedInternalGodelReindexWitnessGraph #3 #4 #5 #2 #1 #0

theorem internalGodelReindexVerifier_sigmaOne : IsLevyFormula 𝚺 1 internalGodelReindexVerifier :=
  (IsLevyFormula.of_bounded 𝚷
    (boundedInternalGodelReindexWitnessGraph_membershipBounded _ _ _ _ _ _)).sigma.exs.exs

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalGodelReindexCertificate
    (σ D B f : Semiterm ℒₛₑₜ ξ k) (w : Fin k → V) (ε : ξ → V) :
    Semiformula.Evalm V w ε (boundedInternalGodelReindexCertificate σ D B f) ↔
      f.valm V w ε ∈ B.valm V w ε ^ D.valm V w ε ∧
        IsInternalGodelReindexGraph (σ.valm V w ε) (f.valm V w ε) := by
  have hLift (c y : V) (t : Semiterm ℒₛₑₜ ξ k) :
      (boundedLiftTerm 2 t).valm V (y :> c :> w) ε = t.valm V w ε :=
    eval_boundedLiftTerm 2 ![y,c] w ε t
  have hRow (c y : V) (hf : f.valm V w ε ∈ B.valm V w ε ^ D.valm V w ε) :
      Semiformula.Evalm V (y :> c :> w) ε
        (boundedInternalGodelReindexRow #0 #1 (boundedLiftTerm 2 σ)
          (boundedLiftTerm 2 D) (boundedLiftTerm 2 f) (boundedLiftTerm 2 B)) ↔
        InternalGodelReindexRow (σ.valm V w ε) (D.valm V w ε) (f.valm V w ε) c y := by
    have hf' : (boundedLiftTerm 2 f).valm V (y :> c :> w) ε ∈
        (boundedLiftTerm 2 B).valm V (y :> c :> w) ε ^
          (boundedLiftTerm 2 D).valm V (y :> c :> w) ε := by simpa only [hLift] using hf
    simpa only [hLift,Semiterm.val_bvar,Matrix.cons_val_zero,Matrix.cons_val_one] using
      eval_boundedInternalGodelReindexRow #0 #1 (boundedLiftTerm 2 σ)
        (boundedLiftTerm 2 D) (boundedLiftTerm 2 f) (boundedLiftTerm 2 B) (y :> c :> w) ε hf'
  simp only [boundedInternalGodelReindexCertificate,LogicalConnective.HomClass.map_and,
    eval_boundedFunctionGraph_iff,eval_membershipBall,LogicalConnective.HomClass.map_imply,
    eval_boundedPairMemGraph_iff,hLift,Semiterm.val_bShift,Semiterm.val_bvar]
  constructor
  · rintro ⟨hf,hRows⟩
    refine ⟨hf,IsFunction.of_mem hf,?_⟩
    intro c hc
    have hcD : c ∈ D.valm V w ε := domain_eq_of_mem_function hf ▸ hc
    obtain ⟨y,hy,hcy⟩ := exists_of_mem_function hf c hcD
    have h := (hRow c y hf).mp (hRows c hcD y hy hcy)
    simpa only [domain_eq_of_mem_function hf,value_eq_of_kpair_mem hf hcy] using h
  · rintro ⟨hf,_hFunction,hRows⟩
    refine ⟨hf,?_⟩
    intro c hc y _hy hcy
    change ⟨c,y⟩ₖ ∈ f.valm V w ε at hcy
    apply (hRow c y hf).mpr
    have h := hRows c ((domain_eq_of_mem_function hf).symm ▸ hc)
    rw [domain_eq_of_mem_function hf,value_eq_of_kpair_mem hf hcy] at h
    exact h

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalGodelReindexWitnessGraph
    (y σ c D B f : Semiterm ℒₛₑₜ ξ k) (w : Fin k → V) (ε : ξ → V) :
    Semiformula.Evalm V w ε (boundedInternalGodelReindexWitnessGraph y σ c D B f) ↔
      c.valm V w ε ∈ D.valm V w ε ∧ f.valm V w ε ∈ B.valm V w ε ^ D.valm V w ε ∧
      IsInternalGodelReindexGraph (σ.valm V w ε) (f.valm V w ε) ∧
      (⟨c.valm V w ε,y.valm V w ε⟩ₖ : V) ∈ f.valm V w ε := by
  rw [boundedInternalGodelReindexWitnessGraph,LogicalConnective.HomClass.map_and,
    LogicalConnective.HomClass.map_and,eval_boundedInternalGodelReindexCertificate,
    eval_boundedPairMemGraph_iff]
  change (_ ∧ (_ ∧ _) ∧ _) ↔ _
  tauto

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalGodelReindexWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalGodelReindexWitness ↔
      e 2 ∈ e 3 ∧ e 5 ∈ (e 4) ^ (e 3) ∧ IsInternalGodelReindexGraph (e 1) (e 5) ∧
      (⟨e 2,e 0⟩ₖ : V) ∈ e 5 :=
  eval_boundedInternalGodelReindexWitnessGraph #0 #1 #2 #3 #4 #5 e Empty.elim

theorem boundedInternalGodelReindexWitness_sound {y σ c D B f : V}
    (h : V ⊧/![y,σ,c,D,B,f] boundedInternalGodelReindexWitness) :
    y = internalGodelReindex σ c := by
  obtain ⟨_hc,_hf,hGraph,hPair⟩ := (eval_boundedInternalGodelReindexWitness_iff _).mp h
  exact internalGodelReindexGraph_pair_correct hGraph hPair

theorem exists_hf_boundedInternalGodelReindexWitness {n c σ : V}
    (hc : IsInternalGodelExpression n c) (hσ : σ ∈ cumulativeHierarchy (ω : V)) :
    ∃ D ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
      ∃ f ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelReindex σ c,σ,c,D,B,f] boundedInternalGodelReindexWitness := by
  let f := internalGodelReindexFiniteGraph σ n c
  have hf := internalGodelReindexFiniteGraph_mem_cumulativeHierarchy_omega hc hσ
  have hGraph := internalGodelReindexFiniteGraph_isGraph (σ := σ) hc
  have hPair := internalGodelReindexFiniteGraph_pair (σ := σ) hc
  refine ⟨domain f,IsOrdinal.ω.domain_mem_cumulativeHierarchy hf,
    range f,IsOrdinal.ω.range_mem_cumulativeHierarchy hf,f,hf,?_⟩
  exact (eval_boundedInternalGodelReindexWitness_iff _).mpr
    ⟨mem_domain_of_kpair_mem hPair,hGraph.1.mem_function,hGraph,hPair⟩

theorem internalGodelReindex_eq_iff_hf_bounded_certificate {n c σ : V}
    (hc : IsInternalGodelExpression n c) (hσ : σ ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalGodelReindex σ c ↔
      ∃ D ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
        ∃ f ∈ cumulativeHierarchy (ω : V),
          V ⊧/![y,σ,c,D,B,f] boundedInternalGodelReindexWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalGodelReindexWitness hc hσ
  · rintro ⟨D,_hD,B,_hB,f,_hf,h⟩
    exact boundedInternalGodelReindexWitness_sound h

omit [V ⊧ₘ* 𝗭𝗙] in
theorem evalInSet_internalGodelReindexVerifier_iff {M : V}
    (hM : IsTransitive M) (e : Fin 3 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalGodelReindexVerifier ↔
      ∃ D ∈ M, ∃ B ∈ M, ∃ f ∈ M,
        V ⊧/![e 0,e 1,e 2,D,B,f] boundedInternalGodelReindexWitness := by
  have hAt (D B f : V) (hD : D ∈ M) (hB : B ∈ M) (hf : f ∈ M) :
      evalInSet M (f :> B :> D :> e) Empty.elim
        (boundedInternalGodelReindexWitnessGraph #3 #4 #5 #2 #1 #0) ↔
      V ⊧/![e 0,e 1,e 2,D,B,f] boundedInternalGodelReindexWitness := by
    have hEnv : ∀ i, (f :> B :> D :> e) i ∈ M :=
      Fin.cases hf (Fin.cases hB (Fin.cases hD he))
    have h := (boundedInternalGodelReindexWitnessGraph_membershipBounded
      (#3 : Semiterm ℒₛₑₜ Empty 6) #4 #5 #2 #1 #0).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)
    exact h.trans ((eval_boundedInternalGodelReindexWitnessGraph #3 #4 #5 #2 #1 #0
      (f :> B :> D :> e) Empty.elim).trans
        (eval_boundedInternalGodelReindexWitness_iff (![e 0,e 1,e 2,D,B,f] : Fin 6 → V)).symm)
  simp only [internalGodelReindexVerifier,evalInSet_exs_iff]
  exact exists_congr (fun D ↦ and_congr_right (fun hD ↦ exists_congr (fun B ↦
    and_congr_right (fun hB ↦ exists_congr (fun f ↦ and_congr_right (fun hf ↦ hAt D B f hD hB hf))))))

theorem evalInSet_internalGodelReindexVerifier_sound {M : V}
    (hM : IsTransitive M) (e : Fin 3 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalGodelReindexVerifier →
      e 0 = internalGodelReindex (e 1) (e 2) := by
  intro h
  obtain ⟨D,_hD,B,_hB,f,_hf,hCheck⟩ := (evalInSet_internalGodelReindexVerifier_iff hM e he).mp h
  exact boundedInternalGodelReindexWitness_sound hCheck

/-- Local exactness needs transitivity and HF witnesses, not any model
axioms or operation closure inside M. Ordinary source and map codes stay
unchanged; all equality is to the full actual raw reindexed syntax. -/
theorem evalInSet_internalGodelReindexVerifier_of_hf_subset {M n : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ M)
    (hc : IsInternalGodelExpression n (e 2)) (hσ : e 1 ∈ cumulativeHierarchy (ω : V)) :
    evalInSet M e Empty.elim internalGodelReindexVerifier ↔
      e 0 = internalGodelReindex (e 1) (e 2) := by
  constructor
  · exact evalInSet_internalGodelReindexVerifier_sound hM e he
  · intro hEq
    obtain ⟨D,hD,B,hB,f,hf,hCheck⟩ := (internalGodelReindex_eq_iff_hf_bounded_certificate hc hσ _).mp hEq
    exact (evalInSet_internalGodelReindexVerifier_iff hM e he).mpr
      ⟨D,hHF _ hD,B,hHF _ hB,f,hHF _ hf,hCheck⟩

theorem evalInSet_internalGodelReindexVerifier_of_mem_function {M n m : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ M)
    (hc : IsInternalGodelExpression n (e 2)) (hm : m ∈ (ω : V)) (hσ : e 1 ∈ m ^ n) :
    evalInSet M e Empty.elim internalGodelReindexVerifier ↔
      e 0 = internalGodelReindex (e 1) (e 2) :=
  evalInSet_internalGodelReindexVerifier_of_hf_subset hM hHF e he hc
    (internalGodelReindexMap_mem_cumulativeHierarchy_omega hc.arity_mem_omega hm hσ)

end LO.FirstOrder.SetTheory
