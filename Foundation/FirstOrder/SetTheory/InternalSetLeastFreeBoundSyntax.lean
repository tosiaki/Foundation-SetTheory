module

public import Foundation.FirstOrder.SetTheory.InternalSetFormulaConstructorsBounded
public import Foundation.FirstOrder.SetTheory.BoundedSetFunctions
public import Foundation.FirstOrder.SetTheory.BoundedSetOperations

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Binary union by two bounded inclusions, without auxiliary supports. -/
def boundedBinaryUnionGraph (z x y : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall z (Semiformula.rel Language.Set.Rel.mem ![#0,Rew.bShift x] ⋎
    Semiformula.rel Language.Set.Rel.mem ![#0,Rew.bShift y]) ⋏
    (membershipBall x (Semiformula.rel Language.Set.Rel.mem ![#0,Rew.bShift z]) ⋏
      membershipBall y (Semiformula.rel Language.Set.Rel.mem ![#0,Rew.bShift z]))

theorem boundedBinaryUnionGraph_membershipBounded (z x y : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedBinaryUnionGraph z x y) :=
  .and (.ball z (.or (.rel _ _) (.rel _ _))) (.and (.ball x (.rel _ _)) (.ball y (.rel _ _)))

/-- Intrinsic recognition of an actual labeled row ⟨⟨n,p⟩,k⟩ in C.
The intermediate left component is bounded by the row itself, so this
test does not require its own auxiliary support. -/
def boundedInternalSetLeastFreeBoundRowGraph (C n p k : Semiterm ℒₛₑₜ ξ l) :
    Semiformula ℒₛₑₜ ξ l :=
  membershipBex C (membershipBex #0 (membershipBex #0
    (boundedKPairGraph #2 #0 (Rew.bShift (Rew.bShift (Rew.bShift k))) ⋏
      boundedKPairGraph #0 (Rew.bShift (Rew.bShift (Rew.bShift n)))
        (Rew.bShift (Rew.bShift (Rew.bShift p))))))

theorem boundedInternalSetLeastFreeBoundRowGraph_membershipBounded
    (C n p k : Semiterm ℒₛₑₜ ξ l) : IsMembershipBounded (boundedInternalSetLeastFreeBoundRowGraph C n p k) :=
  .bex C (.bex #0 (.bex #0 (.and (boundedKPairGraph_membershipBounded _ _ _)
    (boundedKPairGraph_membershipBounded _ _ _))))

/-- Direct least-free-bound term checking, in the order context,term,
least bound. The free-variable index is bounded by its alleged successor,
not by an infinite free-name context or a negated parser. -/
def boundedInternalSetTermLeastFreeBound : Semisentence ℒₛₑₜ 3 :=
  boundedNaturalGraph #0 ⋏ (boundedNaturalGraph #2 ⋏
    (membershipBex #0 (boundedTaggedKPairGraph 0 #2 #0 ⋏ boundedNumeralGraph 0 #3) ⋎
      membershipBex #2 (boundedTaggedKPairGraph 1 #2 #0 ⋏ boundedInsertGraph #3 #0 #0)))

theorem boundedInternalSetTermLeastFreeBound_membershipBounded :
    IsMembershipBounded boundedInternalSetTermLeastFreeBound :=
  .and (boundedNaturalGraph_membershipBounded _) (.and (boundedNaturalGraph_membershipBounded _)
    (.or (.bex #0 (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
      (boundedNumeralGraph_membershipBounded _ _)))
      (.bex #2 (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
        (boundedInsertGraph_membershipBounded _ _ _)))))

/-- Local atomic rows C,n,p,k,U. Actual relation, terms and term labels
are all bounded in U. Only the two fixed set-language relation codes are
accepted; term labels are checked positively by their constructors. -/
def boundedInternalSetLeastFreeBoundAtomClause (polarity : ℕ) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8
    ((boundedNumeralGraph 0 #4 ⋎ boundedNumeralGraph 1 #4) ⋏
      (boundedInternalSetAtomGraph polarity #7 #4 #3 #2 ⋏
        (boundedInternalSetTermLeastFreeBound.subst ![#6,#3,#1] ⋏
          (boundedInternalSetTermLeastFreeBound.subst ![#6,#2,#0] ⋏ boundedBinaryUnionGraph #8 #1 #0))))))))

theorem boundedInternalSetLeastFreeBoundAtomClause_membershipBounded (polarity : ℕ) :
    IsMembershipBounded (boundedInternalSetLeastFreeBoundAtomClause polarity) :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8
    (.and (.or (boundedNumeralGraph_membershipBounded _ _) (boundedNumeralGraph_membershipBounded _ _))
      (.and (boundedInternalSetAtomGraph_membershipBounded _ _ _ _ _)
        (.and (boundedInternalSetTermLeastFreeBound_membershipBounded.subst _)
          (.and (boundedInternalSetTermLeastFreeBound_membershipBounded.subst _)
            (boundedBinaryUnionGraph_membershipBounded _ _ _)))))))))

def boundedInternalSetLeastFreeBoundBinaryClause (tag : ℕ) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (boundedInternalSetBinaryGraph tag #6 #3 #2 ⋏
      (boundedInternalSetLeastFreeBoundRowGraph #4 #5 #3 #1 ⋏
        (boundedInternalSetLeastFreeBoundRowGraph #4 #5 #2 #0 ⋏ boundedBinaryUnionGraph #7 #1 #0))))))

theorem boundedInternalSetLeastFreeBoundBinaryClause_membershipBounded (tag : ℕ) :
    IsMembershipBounded (boundedInternalSetLeastFreeBoundBinaryClause tag) :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7
    (.and (boundedInternalSetBinaryGraph_membershipBounded _ _ _ _)
      (.and (boundedInternalSetLeastFreeBoundRowGraph_membershipBounded _ _ _ _)
        (.and (boundedInternalSetLeastFreeBoundRowGraph_membershipBounded _ _ _ _)
          (boundedBinaryUnionGraph_membershipBounded _ _ _)))))))

def boundedInternalSetLeastFreeBoundUnaryClause (tag : ℕ) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5
    (boundedTaggedKPairGraph tag #4 #1 ⋏
      (boundedInsertGraph #0 #3 #3 ⋏ boundedInternalSetLeastFreeBoundRowGraph #2 #0 #1 #5)))

theorem boundedInternalSetLeastFreeBoundUnaryClause_membershipBounded (tag : ℕ) :
    IsMembershipBounded (boundedInternalSetLeastFreeBoundUnaryClause tag) :=
  .bex #4 (.bex #5 (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
    (.and (boundedInsertGraph_membershipBounded _ _ _)
      (boundedInternalSetLeastFreeBoundRowGraph_membershipBounded _ _ _ _))))

/-- Exact local grammar and least-label equations. Arguments C,n,p,k,U. -/
def boundedInternalSetLeastFreeBoundClause : Semisentence ℒₛₑₜ 5 :=
  boundedNaturalGraph #1 ⋏ (boundedNaturalGraph #3 ⋏
    (boundedInternalSetLeastFreeBoundAtomClause 0 ⋎ boundedInternalSetLeastFreeBoundAtomClause 1 ⋎
      (boundedInternalSetVerumGraph #2 ⋏ boundedNumeralGraph 0 #3) ⋎
      (boundedInternalSetFalsumGraph #2 ⋏ boundedNumeralGraph 0 #3) ⋎
      boundedInternalSetLeastFreeBoundBinaryClause 4 ⋎ boundedInternalSetLeastFreeBoundBinaryClause 5 ⋎
      boundedInternalSetLeastFreeBoundUnaryClause 6 ⋎ boundedInternalSetLeastFreeBoundUnaryClause 7))

theorem boundedInternalSetLeastFreeBoundClause_membershipBounded :
    IsMembershipBounded boundedInternalSetLeastFreeBoundClause :=
  .and (boundedNaturalGraph_membershipBounded _) (.and (boundedNaturalGraph_membershipBounded _)
    (.or (boundedInternalSetLeastFreeBoundAtomClause_membershipBounded 0)
      (.or (boundedInternalSetLeastFreeBoundAtomClause_membershipBounded 1)
        (.or (.and (boundedInternalSetVerumGraph_membershipBounded _) (boundedNumeralGraph_membershipBounded _ _))
          (.or (.and (boundedInternalSetFalsumGraph_membershipBounded _) (boundedNumeralGraph_membershipBounded _ _))
            (.or (boundedInternalSetLeastFreeBoundBinaryClause_membershipBounded 4)
              (.or (boundedInternalSetLeastFreeBoundBinaryClause_membershipBounded 5)
                (.or (boundedInternalSetLeastFreeBoundUnaryClause_membershipBounded 6)
                  (boundedInternalSetLeastFreeBoundUnaryClause_membershipBounded 7)))))))))

/-- Every actual certificate member must be a genuine labeled row.
Arguments C,z,U. The key and all three labels are actual bounded objects. -/
def boundedInternalSetLeastFreeBoundRowClause : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4 (membershipBex #5
    (boundedKPairGraph #5 #0 #1 ⋏ (boundedKPairGraph #0 #3 #2 ⋏
      boundedInternalSetLeastFreeBoundClause.subst ![#4,#3,#2,#1,#6])))))

theorem boundedInternalSetLeastFreeBoundRowClause_membershipBounded :
    IsMembershipBounded boundedInternalSetLeastFreeBoundRowClause :=
  .bex #2 (.bex #3 (.bex #4 (.bex #5
    (.and (boundedKPairGraph_membershipBounded _ _ _) (.and (boundedKPairGraph_membershipBounded _ _ _)
      (boundedInternalSetLeastFreeBoundClause_membershipBounded.subst _))))))

def boundedInternalSetLeastFreeBoundCertificate : Semisentence ℒₛₑₜ 2 :=
  membershipBall #0 (boundedInternalSetLeastFreeBoundRowClause.subst ![#1,#0,#2])

theorem boundedInternalSetLeastFreeBoundCertificate_membershipBounded :
    IsMembershipBounded boundedInternalSetLeastFreeBoundCertificate :=
  .ball #0 (boundedInternalSetLeastFreeBoundRowClause_membershipBounded.subst _)

/-- Native input context,formula,least bound,common container. Only C,U
are selected from W; the root is an actual member of the labeled graph. -/
def boundedInternalSetLeastFreeBoundWitness : Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4
    (boundedInternalSetLeastFreeBoundCertificate.subst ![#1,#0] ⋏
      boundedInternalSetLeastFreeBoundRowGraph #1 #2 #3 #4))

theorem boundedInternalSetLeastFreeBoundWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetLeastFreeBoundWitness :=
  .bex #3 (.bex #4 (.and (boundedInternalSetLeastFreeBoundCertificate_membershipBounded.subst _)
    (boundedInternalSetLeastFreeBoundRowGraph_membershipBounded _ _ _ _)))

/-- The outer support existential is unrestricted, while the complete
checking matrix above is membership-bounded. -/
def internalSetLeastFreeBoundCertificateGraph : Semisentence ℒₛₑₜ 3 :=
  ∃⁰ boundedInternalSetLeastFreeBoundWitness.subst ![#1,#2,#3,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedBinaryUnionGraph_iff (z x y : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedBinaryUnionGraph z x y) ↔
      z.valm V e ε = x.valm V e ε ∪ y.valm V e ε := by
  have hEval : Semiformula.Evalm V e ε (boundedBinaryUnionGraph z x y) ↔
      (∀ w ∈ z.valm V e ε, w ∈ x.valm V e ε ∨ w ∈ y.valm V e ε) ∧
        (∀ w ∈ x.valm V e ε, w ∈ z.valm V e ε) ∧ ∀ w ∈ y.valm V e ε, w ∈ z.valm V e ε := by
    simp [-Defined.eval_iff,boundedBinaryUnionGraph]
    simp [standardStructure]
  rw [hEval]
  constructor
  · rintro ⟨hUpper,hLeft,hRight⟩
    apply mem_ext_iff.mpr
    intro w
    rw [mem_union_iff]
    exact ⟨hUpper w,fun h ↦ h.elim (hLeft w) (hRight w)⟩
  · intro hEq
    rw [hEq]
    exact ⟨fun w hw ↦ mem_union_iff.mp hw,
      fun w hw ↦ mem_union_iff.mpr (.inl hw),fun w hw ↦ mem_union_iff.mpr (.inr hw)⟩

theorem eval_boundedInternalSetLeastFreeBoundRowGraph_iff (C n p k : Semiterm ℒₛₑₜ ξ l)
    (e : Fin l → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetLeastFreeBoundRowGraph C n p k) ↔
      ⟨⟨n.valm V e ε,p.valm V e ε⟩ₖ,k.valm V e ε⟩ₖ ∈ C.valm V e ε := by
  have hEval : Semiformula.Evalm V e ε (boundedInternalSetLeastFreeBoundRowGraph C n p k) ↔
      ∃ z ∈ C.valm V e ε, ∃ v ∈ z, ∃ a ∈ v,
        z = ⟨a,k.valm V e ε⟩ₖ ∧ a = ⟨n.valm V e ε,p.valm V e ε⟩ₖ := by
    simp [-Defined.eval_iff,boundedInternalSetLeastFreeBoundRowGraph,eval_boundedKPairGraph_iff]
  rw [hEval]
  constructor
  · rintro ⟨z,hz,v,_hv,a,_ha,hzEq,haEq⟩
    simpa only [hzEq,haEq] using hz
  · intro hRow
    let a : V := ⟨n.valm V e ε,p.valm V e ε⟩ₖ
    refine ⟨⟨a,k.valm V e ε⟩ₖ,hRow,({a} : V),?_,a,by simp,rfl,rfl⟩
    simp [kpair]

theorem eval_boundedInternalSetTermLeastFreeBound_iff_raw (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetTermLeastFreeBound ↔ e 0 ∈ (ω : V) ∧ e 2 ∈ (ω : V) ∧
      ((∃ i ∈ e 0, e 1 = internalSetBvar i ∧ e 2 = (0 : V)) ∨
        ∃ i ∈ e 2, e 1 = internalSetFvar i ∧ e 2 = succ i) := by
  simp [-Defined.eval_iff,boundedInternalSetTermLeastFreeBound,eval_boundedNaturalGraph_iff,
    eval_boundedTaggedKPairGraph_iff,eval_boundedNumeralGraph_iff,
    eval_boundedInsertGraph_iff,internalSetBvar,internalSetFvar,succ,zero_def]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin k → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_nil (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

/-- Supported native local equations, retaining the actual positive
term-checker matrices. This predicate introduces no syntax decoding. -/
def internalSetLeastFreeBoundClauseWithSupport (C n p k U : V) : Prop :=
  n ∈ (ω : V) ∧ k ∈ (ω : V) ∧ (
    (∃ r ∈ U, ∃ t ∈ U, ∃ u ∈ U, ∃ a ∈ U, ∃ b ∈ U, r ∈ (2 : V) ∧
      p = internalSetRel r t u ∧ (V ⊧/![n,t,a] boundedInternalSetTermLeastFreeBound) ∧
        (V ⊧/![n,u,b] boundedInternalSetTermLeastFreeBound) ∧ k = a ∪ b) ∨
    (∃ r ∈ U, ∃ t ∈ U, ∃ u ∈ U, ∃ a ∈ U, ∃ b ∈ U, r ∈ (2 : V) ∧
      p = internalSetNRel r t u ∧ (V ⊧/![n,t,a] boundedInternalSetTermLeastFreeBound) ∧
        (V ⊧/![n,u,b] boundedInternalSetTermLeastFreeBound) ∧ k = a ∪ b) ∨
    (p = internalSetVerum ∧ k = (0 : V)) ∨ (p = internalSetFalsum ∧ k = (0 : V)) ∨
    (∃ a ∈ U, ∃ b ∈ U, ∃ l ∈ U, ∃ m ∈ U, p = internalSetAnd a b ∧
      ⟨⟨n,a⟩ₖ,l⟩ₖ ∈ C ∧ ⟨⟨n,b⟩ₖ,m⟩ₖ ∈ C ∧ k = l ∪ m) ∨
    (∃ a ∈ U, ∃ b ∈ U, ∃ l ∈ U, ∃ m ∈ U, p = internalSetOr a b ∧
      ⟨⟨n,a⟩ₖ,l⟩ₖ ∈ C ∧ ⟨⟨n,b⟩ₖ,m⟩ₖ ∈ C ∧ k = l ∪ m) ∨
    (∃ a ∈ U, succ n ∈ U ∧ p = internalSetAll a ∧ ⟨⟨succ n,a⟩ₖ,k⟩ₖ ∈ C) ∨
    (∃ a ∈ U, succ n ∈ U ∧ p = internalSetExs a ∧ ⟨⟨succ n,a⟩ₖ,k⟩ₖ ∈ C))

def IsSupportedInternalSetLeastFreeBoundCertificate (C U : V) : Prop :=
  ∀ z ∈ C, ∃ n ∈ U, ∃ p ∈ U, ∃ k ∈ U, ∃ x ∈ U,
    z = ⟨x,k⟩ₖ ∧ x = ⟨n,p⟩ₖ ∧ internalSetLeastFreeBoundClauseWithSupport C n p k U

private theorem eval_atom_clause (polarity : ℕ) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetLeastFreeBoundAtomClause polarity) ↔
      ∃ r ∈ e 4, ∃ t ∈ e 4, ∃ u ∈ e 4, ∃ a ∈ e 4, ∃ b ∈ e 4, r ∈ (2 : V) ∧
        e 2 = ⟨(polarity : V),⟨(2 : V),⟨r,⟨t,⟨u,(∅ : V)⟩ₖ⟩ₖ⟩ₖ⟩ₖ⟩ₖ ∧
          (V ⊧/![e 1,t,a] boundedInternalSetTermLeastFreeBound) ∧
          (V ⊧/![e 1,u,b] boundedInternalSetTermLeastFreeBound) ∧ e 3 = a ∪ b := by
  simp [-Defined.eval_iff,boundedInternalSetLeastFreeBoundAtomClause,eval_boundedNumeralGraph_iff,
    eval_boundedInternalSetAtomGraph_iff,eval_boundedBinaryUnionGraph_iff,
    Matrix.constant_eq_singleton]

private theorem eval_binary_clause (tag : ℕ) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetLeastFreeBoundBinaryClause tag) ↔
      ∃ a ∈ e 4, ∃ b ∈ e 4, ∃ l ∈ e 4, ∃ m ∈ e 4,
        e 2 = ⟨(tag : V),⟨a,b⟩ₖ⟩ₖ ∧ ⟨⟨e 1,a⟩ₖ,l⟩ₖ ∈ e 0 ∧
          ⟨⟨e 1,b⟩ₖ,m⟩ₖ ∈ e 0 ∧ e 3 = l ∪ m := by
  simp [-Defined.eval_iff,boundedInternalSetLeastFreeBoundBinaryClause,
    eval_boundedInternalSetBinaryGraph_iff,eval_boundedInternalSetLeastFreeBoundRowGraph_iff,
    eval_boundedBinaryUnionGraph_iff]

private theorem eval_unary_clause (tag : ℕ) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetLeastFreeBoundUnaryClause tag) ↔
      ∃ a ∈ e 4, succ (e 1) ∈ e 4 ∧ e 2 = ⟨(tag : V),a⟩ₖ ∧
        ⟨⟨succ (e 1),a⟩ₖ,e 3⟩ₖ ∈ e 0 := by
  simp [-Defined.eval_iff,boundedInternalSetLeastFreeBoundUnaryClause,
    eval_boundedTaggedKPairGraph_iff,eval_boundedInsertGraph_iff,
    eval_boundedInternalSetLeastFreeBoundRowGraph_iff,succ]

@[simp] theorem eval_boundedInternalSetLeastFreeBoundClause_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetLeastFreeBoundClause ↔
      internalSetLeastFreeBoundClauseWithSupport (e 0) (e 1) (e 2) (e 3) (e 4) := by
  simp [-Defined.eval_iff,boundedInternalSetLeastFreeBoundClause,
    internalSetLeastFreeBoundClauseWithSupport,eval_boundedNaturalGraph_iff,
    eval_atom_clause,eval_binary_clause,eval_unary_clause,
    eval_boundedInternalSetVerumGraph_iff,eval_boundedInternalSetFalsumGraph_iff,
    eval_boundedNumeralGraph_iff,internalSetRel,internalSetNRel,internalSetAnd,internalSetOr,
    internalSetAll,internalSetExs,zero_def]

@[simp] theorem eval_boundedInternalSetLeastFreeBoundRowClause_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetLeastFreeBoundRowClause ↔
      ∃ n ∈ e 2, ∃ p ∈ e 2, ∃ k ∈ e 2, ∃ x ∈ e 2,
        e 1 = ⟨x,k⟩ₖ ∧ x = ⟨n,p⟩ₖ ∧
          internalSetLeastFreeBoundClauseWithSupport (e 0) n p k (e 2) := by
  simp [-Defined.eval_iff,boundedInternalSetLeastFreeBoundRowClause,
    eval_boundedKPairGraph_iff,Matrix.constant_eq_singleton]

@[simp] theorem eval_boundedInternalSetLeastFreeBoundCertificate_iff (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetLeastFreeBoundCertificate ↔
      IsSupportedInternalSetLeastFreeBoundCertificate (e 0) (e 1) := by
  simp [-Defined.eval_iff,boundedInternalSetLeastFreeBoundCertificate,
    IsSupportedInternalSetLeastFreeBoundCertificate,Matrix.constant_eq_singleton]

theorem eval_boundedInternalSetLeastFreeBoundWitness_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetLeastFreeBoundWitness ↔
      ∃ C ∈ e 3, ∃ U ∈ e 3, IsSupportedInternalSetLeastFreeBoundCertificate C U ∧
        ⟨⟨e 0,e 1⟩ₖ,e 2⟩ₖ ∈ C := by
  simp [-Defined.eval_iff,boundedInternalSetLeastFreeBoundWitness,
    eval_boundedInternalSetLeastFreeBoundRowGraph_iff,Matrix.constant_eq_singleton]

theorem internalSetLeastFreeBoundClauseWithSupport_mono {C n p k U D : V}
    (hUD : U ⊆ D) (h : internalSetLeastFreeBoundClauseWithSupport C n p k U) :
    internalSetLeastFreeBoundClauseWithSupport C n p k D := by
  refine ⟨h.1,h.2.1,?_⟩
  rcases h.2.2 with h | h | h | h | h | h | h | h
  · obtain ⟨r,hr,t,ht,u,hu,a,ha,b,hb,hBody⟩ := h
    exact .inl ⟨r,hUD _ hr,t,hUD _ ht,u,hUD _ hu,a,hUD _ ha,b,hUD _ hb,hBody⟩
  · obtain ⟨r,hr,t,ht,u,hu,a,ha,b,hb,hBody⟩ := h
    exact .inr (.inl ⟨r,hUD _ hr,t,hUD _ ht,u,hUD _ hu,a,hUD _ ha,b,hUD _ hb,hBody⟩)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · obtain ⟨a,ha,b,hb,l,hl,m,hm,hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inl ⟨a,hUD _ ha,b,hUD _ hb,l,hUD _ hl,m,hUD _ hm,hBody⟩))))
  · obtain ⟨a,ha,b,hb,l,hl,m,hm,hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a,hUD _ ha,b,hUD _ hb,l,hUD _ hl,m,hUD _ hm,hBody⟩)))))
  · obtain ⟨a,ha,hn,hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a,hUD _ ha,hUD _ hn,hBody⟩))))))
  · obtain ⟨a,ha,hn,hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨a,hUD _ ha,hUD _ hn,hBody⟩))))))

theorem IsSupportedInternalSetLeastFreeBoundCertificate.mono_support {C U D : V}
    (hUD : U ⊆ D) (h : IsSupportedInternalSetLeastFreeBoundCertificate C U) :
    IsSupportedInternalSetLeastFreeBoundCertificate C D := by
  intro z hz
  obtain ⟨n,hn,p,hp,k,hk,x,hx,hRow,hKey,hLocal⟩ := h z hz
  exact ⟨n,hUD _ hn,p,hUD _ hp,k,hUD _ hk,x,hUD _ hx,hRow,hKey,
    internalSetLeastFreeBoundClauseWithSupport_mono hUD hLocal⟩

theorem boundedInternalSetLeastFreeBoundWitness_mono_support {n p k W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![n,p,k,W] boundedInternalSetLeastFreeBoundWitness) :
    V ⊧/![n,p,k,D] boundedInternalSetLeastFreeBoundWitness := by
  obtain ⟨C,hC,U,hU,hCert,hRoot⟩ :=
    (eval_boundedInternalSetLeastFreeBoundWitness_iff ![n,p,k,W]).mp h
  exact (eval_boundedInternalSetLeastFreeBoundWitness_iff ![n,p,k,D]).mpr
    ⟨C,hWD _ hC,U,hWD _ hU,hCert,hRoot⟩

end LO.FirstOrder.SetTheory
