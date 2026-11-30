module

public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionDepth
public import Foundation.FirstOrder.SetTheory.InternalGodelReindexingCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetLeastFreeBoundSyntax

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Native depth rows rebuild the actual rank-recursive depth, not a
chosen code or a bound on that depth. -/
def InternalGodelDepthRow (D f c y : V) : Prop :=
  (∃ i, c = internalGodelVar i ∧ y = 0) ∨
  (∃ o ∈ (5 : V), ∃ a ∈ D, ∃ b ∈ D,
    c = internalGodelBinary o a b ∧ y = succ ((f ‘ a) ∪ (f ‘ b))) ∨
  (∃ o ∈ (5 : V), ∃ a ∈ D, c = internalGodelUnary o a ∧ y = succ (f ‘ a))

instance InternalGodelDepthRow.definable : ℒₛₑₜ-relation₄[V] InternalGodelDepthRow := by
  unfold InternalGodelDepthRow
  definability

def IsInternalGodelDepthGraph (f : V) : Prop :=
  IsFunction f ∧ ∀ c ∈ domain f, InternalGodelDepthRow (domain f) f c (f ‘ c)

instance IsInternalGodelDepthGraph.definable : ℒₛₑₜ-predicate[V] IsInternalGodelDepthGraph := by
  unfold IsInternalGodelDepthGraph
  definability

/-- Soundness uses native rank induction and does not assume external
finiteness or a typed root. Only genuine source constructors are accepted. -/
theorem internalGodelDepthGraph_correct {f c : V}
    (hf : IsInternalGodelDepthGraph f) (hc : c ∈ domain f) :
    f ‘ c = internalGodelExpressionDepth c := by
  have hAll : ∀ c : V, True → ∀ f, IsInternalGodelDepthGraph f →
      c ∈ domain f → f ‘ c = internalGodelExpressionDepth c := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ ∀ f, IsInternalGodelDepthGraph f →
        c ∈ domain f → f ‘ c = internalGodelExpressionDepth c) (by definability)
    intro c _ ih f hf hc
    rcases hf.2 c hc with ⟨i,rfl,hy⟩ | ⟨o,_ho,a,ha,b,hb,rfl,hy⟩ | ⟨o,_ho,a,ha,rfl,hy⟩
    · exact hy.trans (internalGodelExpressionDepth_var i).symm
    · rw [hy,ih a trivial (rank_lt_internalGodelBinary_left o a b) f hf ha,
        ih b trivial (rank_lt_internalGodelBinary_right o a b) f hf hb,internalGodelExpressionDepth_binary]
    · rw [hy,ih a trivial (rank_lt_internalGodelUnary o a) f hf ha,internalGodelExpressionDepth_unary]
  exact hAll c trivial f hf hc

theorem internalGodelDepthGraph_pair_correct {f c y : V}
    (hf : IsInternalGodelDepthGraph f) (hPair : (⟨c,y⟩ₖ : V) ∈ f) :
    y = internalGodelExpressionDepth c :=
  (value_eq_of_kpair_mem hf.1.mem_function hPair).symm.trans
    (internalGodelDepthGraph_correct hf (mem_domain_of_kpair_mem hPair))

/-- The same finite source-support construction as the native reindex
certificate, restricted to the unchanged native depth function. -/
noncomputable def internalGodelDepthFiniteGraph (n c : V) : V :=
  classFunctionRestriction internalGodelExpressionDepth (by definability) (internalGodelEvaluationSupport n c)

theorem internalGodelDepthFiniteGraph_isGraph (n c : V) :
    IsInternalGodelDepthGraph (internalGodelDepthFiniteGraph n c) := by
  let D := internalGodelEvaluationSupport n c
  let f := internalGodelDepthFiniteGraph n c
  letI := rank_isOrdinal c
  have hDom : domain f = D := domain_classFunctionRestriction _ _ _
  have hValue {a : V} (ha : a ∈ D) : f ‘ a = internalGodelExpressionDepth a :=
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
  change InternalGodelDepthRow (domain f) f a (f ‘ a)
  rw [hDom,hValue haD]
  rcases hAG.cases with ⟨i,_hi,rfl⟩ | ⟨o,ho,b,d,rfl,hb,hd⟩ | ⟨o,ho,b,rfl,hb⟩
  · exact .inl ⟨i,rfl,internalGodelExpressionDepth_var i⟩
  · have hB := hDown haD hb (rank_lt_internalGodelBinary_left o b d)
    have hD := hDown haD hd (rank_lt_internalGodelBinary_right o b d)
    exact .inr (.inl ⟨o,ho,b,hB,d,hD,rfl,by
      rw [hValue hB,hValue hD,internalGodelExpressionDepth_binary]⟩)
  · have hB := hDown haD hb (rank_lt_internalGodelUnary o b)
    exact .inr (.inr ⟨o,ho,b,hB,rfl,by rw [hValue hB,internalGodelExpressionDepth_unary]⟩)

theorem internalGodelDepthFiniteGraph_mem_cumulativeHierarchy_omega {n c : V}
    (hc : IsInternalGodelExpression n c) :
    internalGodelDepthFiniteGraph n c ∈ cumulativeHierarchy (ω : V) := by
  have hStage := cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega
    (ω_succ_closed (rank_mem_omega_of_mem_cumulativeHierarchy_omega hc.mem_cumulativeHierarchy_omega))
  have hD : internalGodelEvaluationSupport n c ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset hStage sep_subset
  apply classFunctionRestriction_mem_cumulativeHierarchy_omega _ _ hD
  intro a ha
  exact mem_cumulativeHierarchy_omega_of_mem_omega
    (internalGodelExpressionDepth_mem_omega (mem_internalGodelEvaluationSupport.mp ha).2)

theorem internalGodelDepthFiniteGraph_pair {n c : V} (hc : IsInternalGodelExpression n c) :
    (⟨c,internalGodelExpressionDepth c⟩ₖ : V) ∈ internalGodelDepthFiniteGraph n c :=
  kpair_mem_classFunctionRestriction.mpr
    ⟨mem_internalGodelEvaluationSupport.mpr ⟨mem_cumulativeHierarchy_succ_rank c,hc⟩,rfl⟩

/-- The union witness is bounded intrinsically by the successor output.
Thus no extra closure requirement on the supplied value carrier is needed. -/
def boundedInternalGodelDepthBinaryGraph (y u v : Semiterm ℒₛₑₜ ξ k) :
    Semiformula ℒₛₑₜ ξ k :=
  membershipBex y (boundedBinaryUnionGraph #0 (Rew.bShift u) (Rew.bShift v) ⋏
    boundedInsertGraph (Rew.bShift y) #0 #0)

theorem boundedInternalGodelDepthBinaryGraph_membershipBounded (y u v : Semiterm ℒₛₑₜ ξ k) :
    IsMembershipBounded (boundedInternalGodelDepthBinaryGraph y u v) :=
  .bex y (.and (boundedBinaryUnionGraph_membershipBounded _ _ _) (boundedInsertGraph_membershipBounded _ _ _))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalGodelDepthBinaryGraph (y u v : Semiterm ℒₛₑₜ ξ k)
    (w : Fin k → V) (ε : ξ → V) :
    Semiformula.Evalm V w ε (boundedInternalGodelDepthBinaryGraph y u v) ↔
      y.valm V w ε = succ (u.valm V w ε ∪ v.valm V w ε) := by
  simp only [boundedInternalGodelDepthBinaryGraph,eval_membershipBex,
    LogicalConnective.HomClass.map_and,eval_boundedBinaryUnionGraph_iff,
    eval_boundedInsertGraph_iff,Semiterm.val_bvar,Semiterm.val_bShift]
  constructor
  · rintro ⟨s,_hs,rfl,hy⟩
    exact hy
  · intro hy
    exact ⟨u.valm V w ε ∪ v.valm V w ε,hy ▸ mem_succ_self _,rfl,hy⟩

def boundedInternalGodelDepthVariableRow (y c : Semiterm ℒₛₑₜ ξ k) :
    Semiformula ℒₛₑₜ ξ k :=
  boundedPairComponents c (boundedNumeralGraph 0 #0 ⋏ boundedNumeralGraph 0 (boundedLiftTerm 2 y))

theorem boundedInternalGodelDepthVariableRow_membershipBounded (y c : Semiterm ℒₛₑₜ ξ k) :
    IsMembershipBounded (boundedInternalGodelDepthVariableRow y c) :=
  boundedPairComponents_membershipBounded c (.and (boundedNumeralGraph_membershipBounded _ _)
    (boundedNumeralGraph_membershipBounded _ _))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalGodelDepthVariableRow (y c : Semiterm ℒₛₑₜ ξ k)
    (w : Fin k → V) (ε : ξ → V) :
    Semiformula.Evalm V w ε (boundedInternalGodelDepthVariableRow y c) ↔
      ∃ i, c.valm V w ε = internalGodelVar i ∧ y.valm V w ε = 0 := by
  have hLift (a b : V) : (boundedLiftTerm 2 y).valm V (a :> b :> w) ε = y.valm V w ε :=
    eval_boundedLiftTerm 2 ![a,b] w ε y
  simp [-Defined.eval_iff,boundedInternalGodelDepthVariableRow,eval_boundedPairComponents,
    eval_boundedNumeralGraph_iff,hLift,internalGodelVar]

private theorem depth_disj_bounded (φ : Fin m → Semiformula ℒₛₑₜ ξ k)
    (hφ : ∀ i, IsMembershipBounded (φ i)) : IsMembershipBounded (Matrix.disj φ) := by
  induction m with
  | zero => exact .falsum
  | succ m ih => exact .or (hφ 0) (ih (fun i ↦ φ i.succ) (fun i ↦ hφ i.succ))

def boundedInternalGodelDepthRow (y c D f B : Semiterm ℒₛₑₜ ξ k) :
    Semiformula ℒₛₑₜ ξ k :=
  boundedInternalGodelDepthVariableRow y c ⋎
    ((Matrix.disj fun j : Fin 5 ↦ membershipBex D (membershipBex (Rew.bShift D)
      (membershipBex (boundedLiftTerm 2 B) (membershipBex (boundedLiftTerm 3 B)
        (boundedGodelBinaryConstructor j (boundedLiftTerm 4 c) #3 #2 ⋏
          (boundedPairMemGraph (boundedLiftTerm 4 f) #3 #1 ⋏
            (boundedPairMemGraph (boundedLiftTerm 4 f) #2 #0 ⋏
              boundedInternalGodelDepthBinaryGraph (boundedLiftTerm 4 y) #1 #0))))))) ⋎
      (Matrix.disj fun j : Fin 5 ↦ membershipBex D (membershipBex (Rew.bShift B)
        (boundedGodelUnaryConstructor j (boundedLiftTerm 2 c) #1 ⋏
          (boundedPairMemGraph (boundedLiftTerm 2 f) #1 #0 ⋏
            boundedInsertGraph (boundedLiftTerm 2 y) #0 #0)))))

theorem boundedInternalGodelDepthRow_membershipBounded (y c D f B : Semiterm ℒₛₑₜ ξ k) :
    IsMembershipBounded (boundedInternalGodelDepthRow y c D f B) :=
  .or (boundedInternalGodelDepthVariableRow_membershipBounded _ _)
    (.or (depth_disj_bounded _ (fun _j ↦ .bex D (.bex _ (.bex _ (.bex _
      (.and (boundedGodelBinaryConstructor_membershipBounded _ _ _ _)
        (.and (boundedPairMemGraph_membershipBounded _ _ _)
          (.and (boundedPairMemGraph_membershipBounded _ _ _)
            (boundedInternalGodelDepthBinaryGraph_membershipBounded _ _ _)))))))))
      (depth_disj_bounded _ (fun _j ↦ .bex D (.bex _
        (.and (boundedGodelUnaryConstructor_membershipBounded _ _ _)
          (.and (boundedPairMemGraph_membershipBounded _ _ _)
            (boundedInsertGraph_membershipBounded _ _ _)))))))

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem depth_row_fin (D f c y : V) :
    InternalGodelDepthRow D f c y ↔
      (∃ i, c = internalGodelVar i ∧ y = 0) ∨
      (∃ j : Fin 5, ∃ a ∈ D, ∃ b ∈ D, c = internalGodelBinary (j.val : V) a b ∧
        y = succ ((f ‘ a) ∪ (f ‘ b))) ∨
      (∃ j : Fin 5, ∃ a ∈ D, c = internalGodelUnary (j.val : V) a ∧ y = succ (f ‘ a)) := by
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
theorem eval_boundedInternalGodelDepthRow (y c D f B : Semiterm ℒₛₑₜ ξ k)
    (w : Fin k → V) (ε : ξ → V) (hf : f.valm V w ε ∈ B.valm V w ε ^ D.valm V w ε) :
    Semiformula.Evalm V w ε (boundedInternalGodelDepthRow y c D f B) ↔
      InternalGodelDepthRow (D.valm V w ε) (f.valm V w ε) (c.valm V w ε) (y.valm V w ε) := by
  have hLift2 (a b : V) (t : Semiterm ℒₛₑₜ ξ k) :
      (boundedLiftTerm 2 t).valm V (a :> b :> w) ε = t.valm V w ε :=
    eval_boundedLiftTerm 2 ![a,b] w ε t
  have hLift3 (a b d : V) (t : Semiterm ℒₛₑₜ ξ k) :
      (boundedLiftTerm 3 t).valm V (a :> b :> d :> w) ε = t.valm V w ε :=
    eval_boundedLiftTerm 3 ![a,b,d] w ε t
  have hLift4 (a b d r : V) (t : Semiterm ℒₛₑₜ ξ k) :
      (boundedLiftTerm 4 t).valm V (a :> b :> d :> r :> w) ε = t.valm V w ε :=
    eval_boundedLiftTerm 4 ![a,b,d,r] w ε t
  have hRaw : Semiformula.Evalm V w ε (boundedInternalGodelDepthRow y c D f B) ↔
      (∃ i, c.valm V w ε = internalGodelVar i ∧ y.valm V w ε = 0) ∨
      (∃ j : Fin 5, ∃ a ∈ D.valm V w ε, ∃ b ∈ D.valm V w ε,
        ∃ u ∈ B.valm V w ε, ∃ v ∈ B.valm V w ε,
          c.valm V w ε = internalGodelBinary (j.val : V) a b ∧
          ⟨a,u⟩ₖ ∈ f.valm V w ε ∧ ⟨b,v⟩ₖ ∈ f.valm V w ε ∧
          y.valm V w ε = succ (u ∪ v)) ∨
      (∃ j : Fin 5, ∃ a ∈ D.valm V w ε, ∃ u ∈ B.valm V w ε,
        c.valm V w ε = internalGodelUnary (j.val : V) a ∧
          ⟨a,u⟩ₖ ∈ f.valm V w ε ∧ y.valm V w ε = succ u) := by
    simp only [boundedInternalGodelDepthRow,LogicalConnective.HomClass.map_or,
      LogicalConnective.HomClass.map_and,Matrix.disj_hom_prop,eval_membershipBex,
      eval_boundedInternalGodelDepthVariableRow,eval_boundedGodelBinaryConstructor,
      eval_boundedGodelUnaryConstructor,eval_boundedPairMemGraph_iff,
      eval_boundedInternalGodelDepthBinaryGraph,eval_boundedInsertGraph_iff,
      hLift2,hLift3,hLift4,Semiterm.val_bShift,Semiterm.val_bvar]
    rfl
  rw [hRaw,depth_row_fin]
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

def boundedInternalGodelDepthCertificate (D B f : Semiterm ℒₛₑₜ ξ k) :
    Semiformula ℒₛₑₜ ξ k :=
  boundedFunctionGraph f D B ⋏ membershipBall D (membershipBall (Rew.bShift B)
    (boundedPairMemGraph (boundedLiftTerm 2 f) #1 #0 ➝
      boundedInternalGodelDepthRow #0 #1 (boundedLiftTerm 2 D) (boundedLiftTerm 2 f) (boundedLiftTerm 2 B)))

theorem boundedInternalGodelDepthCertificate_membershipBounded (D B f : Semiterm ℒₛₑₜ ξ k) :
    IsMembershipBounded (boundedInternalGodelDepthCertificate D B f) :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.ball D (.ball _ ((boundedPairMemGraph_membershipBounded _ _ _).imp
      (boundedInternalGodelDepthRow_membershipBounded _ _ _ _ _))))

def boundedInternalGodelDepthWitnessGraph (y c D B f : Semiterm ℒₛₑₜ ξ k) :
    Semiformula ℒₛₑₜ ξ k :=
  .rel Language.Set.Rel.mem ![c,D] ⋏
    (boundedInternalGodelDepthCertificate D B f ⋏ boundedPairMemGraph f c y)

theorem boundedInternalGodelDepthWitnessGraph_membershipBounded (y c D B f : Semiterm ℒₛₑₜ ξ k) :
    IsMembershipBounded (boundedInternalGodelDepthWitnessGraph y c D B f) :=
  .and (.rel _ _) (.and (boundedInternalGodelDepthCertificate_membershipBounded _ _ _)
    (boundedPairMemGraph_membershipBounded _ _ _))

def boundedInternalGodelDepthWitness : Semisentence ℒₛₑₜ 5 :=
  boundedInternalGodelDepthWitnessGraph #0 #1 #2 #3 #4

theorem boundedInternalGodelDepthWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelDepthWitness :=
  boundedInternalGodelDepthWitnessGraph_membershipBounded _ _ _ _ _

/-- Exact local depth graph with parameters [depth,code]. -/
def internalGodelExpressionDepthVerifier : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ ∃⁰ ∃⁰ boundedInternalGodelDepthWitnessGraph #3 #4 #2 #1 #0

theorem internalGodelExpressionDepthVerifier_sigmaOne :
    IsLevyFormula 𝚺 1 internalGodelExpressionDepthVerifier :=
  (IsLevyFormula.of_bounded 𝚷
    (boundedInternalGodelDepthWitnessGraph_membershipBounded _ _ _ _ _)).sigma.exs.exs

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalGodelDepthCertificate (D B f : Semiterm ℒₛₑₜ ξ k)
    (w : Fin k → V) (ε : ξ → V) :
    Semiformula.Evalm V w ε (boundedInternalGodelDepthCertificate D B f) ↔
      f.valm V w ε ∈ B.valm V w ε ^ D.valm V w ε ∧ IsInternalGodelDepthGraph (f.valm V w ε) := by
  have hLift (c y : V) (t : Semiterm ℒₛₑₜ ξ k) :
      (boundedLiftTerm 2 t).valm V (y :> c :> w) ε = t.valm V w ε :=
    eval_boundedLiftTerm 2 ![y,c] w ε t
  have hRow (c y : V) (hf : f.valm V w ε ∈ B.valm V w ε ^ D.valm V w ε) :
      Semiformula.Evalm V (y :> c :> w) ε
        (boundedInternalGodelDepthRow #0 #1 (boundedLiftTerm 2 D) (boundedLiftTerm 2 f) (boundedLiftTerm 2 B)) ↔
        InternalGodelDepthRow (D.valm V w ε) (f.valm V w ε) c y := by
    have hf' : (boundedLiftTerm 2 f).valm V (y :> c :> w) ε ∈
        (boundedLiftTerm 2 B).valm V (y :> c :> w) ε ^ (boundedLiftTerm 2 D).valm V (y :> c :> w) ε := by
      simpa only [hLift] using hf
    simpa only [hLift,Semiterm.val_bvar,Matrix.cons_val_zero,Matrix.cons_val_one] using
      eval_boundedInternalGodelDepthRow #0 #1 (boundedLiftTerm 2 D)
        (boundedLiftTerm 2 f) (boundedLiftTerm 2 B) (y :> c :> w) ε hf'
  simp only [boundedInternalGodelDepthCertificate,LogicalConnective.HomClass.map_and,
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
theorem eval_boundedInternalGodelDepthWitnessGraph (y c D B f : Semiterm ℒₛₑₜ ξ k)
    (w : Fin k → V) (ε : ξ → V) :
    Semiformula.Evalm V w ε (boundedInternalGodelDepthWitnessGraph y c D B f) ↔
      c.valm V w ε ∈ D.valm V w ε ∧ f.valm V w ε ∈ B.valm V w ε ^ D.valm V w ε ∧
      IsInternalGodelDepthGraph (f.valm V w ε) ∧ (⟨c.valm V w ε,y.valm V w ε⟩ₖ : V) ∈ f.valm V w ε := by
  rw [boundedInternalGodelDepthWitnessGraph,LogicalConnective.HomClass.map_and,
    LogicalConnective.HomClass.map_and,eval_boundedInternalGodelDepthCertificate,eval_boundedPairMemGraph_iff]
  change (_ ∧ (_ ∧ _) ∧ _) ↔ _
  tauto

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalGodelDepthWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalGodelDepthWitness ↔
      e 1 ∈ e 2 ∧ e 4 ∈ (e 3) ^ (e 2) ∧ IsInternalGodelDepthGraph (e 4) ∧ (⟨e 1,e 0⟩ₖ : V) ∈ e 4 :=
  eval_boundedInternalGodelDepthWitnessGraph #0 #1 #2 #3 #4 e Empty.elim

theorem boundedInternalGodelDepthWitness_sound {y c D B f : V}
    (h : V ⊧/![y,c,D,B,f] boundedInternalGodelDepthWitness) : y = internalGodelExpressionDepth c := by
  obtain ⟨_hc,_hf,hGraph,hPair⟩ := (eval_boundedInternalGodelDepthWitness_iff _).mp h
  exact internalGodelDepthGraph_pair_correct hGraph hPair

theorem exists_hf_boundedInternalGodelDepthWitness {n c : V} (hc : IsInternalGodelExpression n c) :
    ∃ D ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
      ∃ f ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelExpressionDepth c,c,D,B,f] boundedInternalGodelDepthWitness := by
  let f := internalGodelDepthFiniteGraph n c
  have hf := internalGodelDepthFiniteGraph_mem_cumulativeHierarchy_omega hc
  have hGraph := internalGodelDepthFiniteGraph_isGraph (V := V) n c
  have hPair := internalGodelDepthFiniteGraph_pair hc
  refine ⟨domain f,IsOrdinal.ω.domain_mem_cumulativeHierarchy hf,
    range f,IsOrdinal.ω.range_mem_cumulativeHierarchy hf,f,hf,?_⟩
  exact (eval_boundedInternalGodelDepthWitness_iff _).mpr
    ⟨mem_domain_of_kpair_mem hPair,hGraph.1.mem_function,hGraph,hPair⟩

theorem internalGodelExpressionDepth_eq_iff_hf_bounded_certificate {n c : V}
    (hc : IsInternalGodelExpression n c) (y : V) :
    y = internalGodelExpressionDepth c ↔ ∃ D ∈ cumulativeHierarchy (ω : V),
      ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,c,D,B,f] boundedInternalGodelDepthWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalGodelDepthWitness hc
  · rintro ⟨D,_hD,B,_hB,f,_hf,h⟩
    exact boundedInternalGodelDepthWitness_sound h

omit [V ⊧ₘ* 𝗭𝗙] in
theorem evalInSet_internalGodelExpressionDepthVerifier_iff {M : V}
    (hM : IsTransitive M) (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalGodelExpressionDepthVerifier ↔
      ∃ D ∈ M, ∃ B ∈ M, ∃ f ∈ M, V ⊧/![e 0,e 1,D,B,f] boundedInternalGodelDepthWitness := by
  have hAt (D B f : V) (hD : D ∈ M) (hB : B ∈ M) (hf : f ∈ M) :
      evalInSet M (f :> B :> D :> e) Empty.elim (boundedInternalGodelDepthWitnessGraph #3 #4 #2 #1 #0) ↔
      V ⊧/![e 0,e 1,D,B,f] boundedInternalGodelDepthWitness := by
    have hEnv : ∀ i, (f :> B :> D :> e) i ∈ M :=
      Fin.cases hf (Fin.cases hB (Fin.cases hD he))
    have h := (boundedInternalGodelDepthWitnessGraph_membershipBounded
      (#3 : Semiterm ℒₛₑₜ Empty 5) #4 #2 #1 #0).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)
    exact h.trans ((eval_boundedInternalGodelDepthWitnessGraph #3 #4 #2 #1 #0
      (f :> B :> D :> e) Empty.elim).trans
        (eval_boundedInternalGodelDepthWitness_iff (![e 0,e 1,D,B,f] : Fin 5 → V)).symm)
  simp only [internalGodelExpressionDepthVerifier,evalInSet_exs_iff]
  exact exists_congr (fun D ↦ and_congr_right (fun hD ↦ exists_congr (fun B ↦
    and_congr_right (fun hB ↦ exists_congr (fun f ↦ and_congr_right (fun hf ↦ hAt D B f hD hB hf))))))

theorem evalInSet_internalGodelExpressionDepthVerifier_sound {M : V}
    (hM : IsTransitive M) (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalGodelExpressionDepthVerifier → e 0 = internalGodelExpressionDepth (e 1) := by
  intro h
  obtain ⟨D,_hD,B,_hB,f,_hf,hCheck⟩ := (evalInSet_internalGodelExpressionDepthVerifier_iff hM e he).mp h
  exact boundedInternalGodelDepthWitness_sound hCheck

/-- Local exactness uses only transitivity and HF witnesses. Neither
local ZF nor local closure under any Gödel operation is assumed. -/
theorem evalInSet_internalGodelExpressionDepthVerifier_of_hf_subset {M n : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ M) (hc : IsInternalGodelExpression n (e 1)) :
    evalInSet M e Empty.elim internalGodelExpressionDepthVerifier ↔ e 0 = internalGodelExpressionDepth (e 1) := by
  constructor
  · exact evalInSet_internalGodelExpressionDepthVerifier_sound hM e he
  · intro hEq
    obtain ⟨D,hD,B,hB,f,hf,hCheck⟩ := (internalGodelExpressionDepth_eq_iff_hf_bounded_certificate hc _).mp hEq
    exact (evalInSet_internalGodelExpressionDepthVerifier_iff hM e he).mpr
      ⟨D,hHF _ hD,B,hHF _ hB,f,hHF _ hf,hCheck⟩

end LO.FirstOrder.SetTheory
