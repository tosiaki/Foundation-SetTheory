module

public import Foundation.FirstOrder.SetTheory.NativeAssignmentTruthFamilies
public import Foundation.FirstOrder.SetTheory.BoundedPairEnumeration

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Raw lookup at a full native context/formula key. -/
def NativeAssignmentTruthLookup (H C n p S : V) : Prop :=
  (⟨n,p⟩ₖ : V) ∈ C ∧ (⟨(⟨n,p⟩ₖ : V),S⟩ₖ : V) ∈ H

/-- Both term indices are bounded by the context, not by the parsing
support. Negation affects only the atomic relation, never the reads. -/
def NativeAssignmentTruthAtomRead (negative : Bool) (r t u v A n : V) : Prop :=
  ∃ i ∈ n, ∃ j ∈ n, ∃ x ∈ A, ∃ y ∈ A,
    t = internalSetBvar i ∧ u = internalSetBvar j ∧
    (⟨i,x⟩ₖ : V) ∈ v ∧ (⟨j,y⟩ₖ : V) ∈ v ∧
    (if negative then ¬((r = (0 : V) ∧ x = y) ∨ (r = (1 : V) ∧ x ∈ y))
      else ((r = (0 : V) ∧ x = y) ∨ (r = (1 : V) ∧ x ∈ y)))

/-- All constructor witnesses and child truth sets are named by supplied
bounds. Quantified children use the successor context and the arbitrary
assignment pool T, not an assumed full assignment carrier. -/
def NativeAssignmentTruthClause (A C U T W H n p v : V) : Prop :=
  (∃ r ∈ U, ∃ t ∈ U, ∃ u ∈ U,
    p = internalSetRel r t u ∧ NativeAssignmentTruthAtomRead false r t u v A n) ∨
  (∃ r ∈ U, ∃ t ∈ U, ∃ u ∈ U,
    p = internalSetNRel r t u ∧ NativeAssignmentTruthAtomRead true r t u v A n) ∨
  p = internalSetVerum ∨
  (p = internalSetFalsum ∧ False) ∨
  (∃ a ∈ U, ∃ b ∈ U, ∃ S ∈ W, ∃ Q ∈ W,
    p = internalSetAnd a b ∧ NativeAssignmentTruthLookup H C n a S ∧
      NativeAssignmentTruthLookup H C n b Q ∧ v ∈ S ∧ v ∈ Q) ∨
  (∃ a ∈ U, ∃ b ∈ U, ∃ S ∈ W, ∃ Q ∈ W,
    p = internalSetOr a b ∧ NativeAssignmentTruthLookup H C n a S ∧
      NativeAssignmentTruthLookup H C n b Q ∧ (v ∈ S ∨ v ∈ Q)) ∨
  (∃ a ∈ U, ∃ N ∈ U, ∃ S ∈ W,
    p = internalSetAll a ∧ N = succ n ∧ NativeAssignmentTruthLookup H C N a S ∧
      ∀ x ∈ A, ∃ w ∈ T, w = assignmentPrepend A n x v ∧ w ∈ S) ∨
  (∃ a ∈ U, ∃ N ∈ U, ∃ S ∈ W,
    p = internalSetExs a ∧ N = succ n ∧ NativeAssignmentTruthLookup H C N a S ∧
      ∃ x ∈ A, ∃ w ∈ T, w = assignmentPrepend A n x v ∧ w ∈ S)

/-- Prepend coverage is checked independently of truth. The parsing
support bounds the child and successor context in each quantified row. -/
def NativeAssignmentTruthPoolCoverage (A U T n p : V) : Prop :=
  ∀ a ∈ U, ∀ N ∈ U,
    ((p = internalSetAll a ∨ p = internalSetExs a) ∧ N = succ n) →
      ∀ v ∈ T, v ∈ A ^ n →
        ∀ x ∈ A, assignmentPrepend A n x v ∈ T

/-- Exact raw certificate conditions. Slice containment rejects garbage
outside the pool, while coverage prevents missing assignments from
making a quantifier spuriously false. No HF or finiteness premise occurs. -/
def IsNativeAssignmentTruthFamilyCertificate (A C U T W H Z : V) : Prop :=
  Z = (∅ : V) ∧ IsSupportedInternalSetFormulaCertificate Z C U ∧ H ∈ W ^ C ∧
    ∀ n ∈ U, ∀ p ∈ U, ∀ S ∈ W, NativeAssignmentTruthLookup H C n p S →
      S ⊆ T ∧
        (∀ v ∈ T, v ∈ S ↔ v ∈ A ^ n ∧ NativeAssignmentTruthClause A C U T W H n p v) ∧
        NativeAssignmentTruthPoolCoverage A U T n p


/-- Literal bounded lookup. Argument order is H,C,n,p,S. -/
def boundedNativeAssignmentTruthLookup : Semisentence ℒₛₑₜ 5 :=
  membershipBex #1
    (boundedKPairGraph #0 #3 #4 ⋏ boundedPairMemGraph #1 #0 #5)

theorem boundedNativeAssignmentTruthLookup_membershipBounded :
    IsMembershipBounded boundedNativeAssignmentTruthLookup :=
  .bex #1 (.and (boundedKPairGraph_membershipBounded _ _ _)
    (boundedPairMemGraph_membershipBounded _ _ _))

@[simp] theorem eval_boundedNativeAssignmentTruthLookup_iff (e : Fin 5 → V) :
    V ⊧/e boundedNativeAssignmentTruthLookup ↔
      NativeAssignmentTruthLookup (e 0) (e 1) (e 2) (e 3) (e 4) := by
  simp [boundedNativeAssignmentTruthLookup,NativeAssignmentTruthLookup,
    eval_boundedKPairGraph_iff,eval_boundedPairMemGraph_iff]

def boundedNativeAssignmentTruthAtomRelation : Semisentence ℒₛₑₜ 3 :=
  (boundedNumeralGraph 0 #0 ⋏ .rel Language.Set.Rel.eq ![#1,#2]) ⋎
    (boundedNumeralGraph 1 #0 ⋏ .rel Language.Set.Rel.mem ![#1,#2])

private theorem boundedNativeAssignmentTruthAtomRelation_bounded : IsMembershipBounded boundedNativeAssignmentTruthAtomRelation :=
  .or (.and (boundedNumeralGraph_membershipBounded _ _) (.rel _ _))
    (.and (boundedNumeralGraph_membershipBounded _ _) (.rel _ _))

/-- Arguments r,t,u,v,A,n. All value witnesses are bounded by A. -/
def boundedNativeAssignmentTruthAtomRead (negative : Bool) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #6 (membershipBex #7
    (boundedTaggedKPairGraph 0 #5 #3 ⋏
      (boundedTaggedKPairGraph 0 #6 #2 ⋏
        (boundedPairMemGraph #7 #3 #1 ⋏
          (boundedPairMemGraph #7 #2 #0 ⋏
            (if negative then ∼ boundedNativeAssignmentTruthAtomRelation.subst ![#4,#1,#0]
              else boundedNativeAssignmentTruthAtomRelation.subst ![#4,#1,#0]))))))))

private theorem boundedNativeAssignmentTruthAtomRead_bounded (negative : Bool) :
    IsMembershipBounded (boundedNativeAssignmentTruthAtomRead negative) := by
  unfold boundedNativeAssignmentTruthAtomRead
  apply IsMembershipBounded.bex
  apply IsMembershipBounded.bex
  apply IsMembershipBounded.bex
  apply IsMembershipBounded.bex
  refine .and (boundedTaggedKPairGraph_membershipBounded _ _ _) ?_
  refine .and (boundedTaggedKPairGraph_membershipBounded _ _ _) ?_
  refine .and (boundedPairMemGraph_membershipBounded _ _ _) ?_
  refine .and (boundedPairMemGraph_membershipBounded _ _ _) ?_
  cases negative
  · exact boundedNativeAssignmentTruthAtomRelation_bounded.subst _
  · exact (boundedNativeAssignmentTruthAtomRelation_bounded.subst _).neg

@[simp] private theorem boundedNativeAssignmentTruthAtomRead_eval (negative : Bool) (e : Fin 6 → V) :
    V ⊧/e (boundedNativeAssignmentTruthAtomRead negative) ↔
      NativeAssignmentTruthAtomRead negative (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) := by
  cases negative <;>
    simp [boundedNativeAssignmentTruthAtomRead,boundedNativeAssignmentTruthAtomRelation,NativeAssignmentTruthAtomRead,
      eval_boundedTaggedKPairGraph_iff,eval_boundedPairMemGraph_iff,
      eval_boundedNumeralGraph_iff,Semiformula.eval_substs,closedSetTermIndex,
      Semiformula.eval_rel₂,internalSetBvar]
  all_goals simp [standardStructure,imp_iff_not_or]

/-- Common clause environment A,C,U,T,W,H,n,p,v. -/
def boundedNativeAssignmentTruthAtomClause (negative : Bool) : Semisentence ℒₛₑₜ 9 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4
    (boundedInternalSetAtomGraph (if negative then 1 else 0) #10 #2 #1 #0 ⋏
      (boundedNativeAssignmentTruthAtomRead negative).subst ![#2,#1,#0,#11,#3,#9])))

private theorem boundedNativeAssignmentTruthAtomClause_bounded (negative : Bool) :
    IsMembershipBounded (boundedNativeAssignmentTruthAtomClause negative) :=
  .bex #2 (.bex #3 (.bex #4 (.and (boundedInternalSetAtomGraph_membershipBounded _ _ _ _ _)
    ((boundedNativeAssignmentTruthAtomRead_bounded negative).subst _))))

@[simp] private theorem boundedNativeAssignmentTruthAtomClause_eval (negative : Bool) (e : Fin 9 → V) :
    V ⊧/e (boundedNativeAssignmentTruthAtomClause negative) ↔
      ∃ r ∈ e 2, ∃ t ∈ e 2, ∃ u ∈ e 2,
        (e 7 = (if negative then internalSetNRel r t u else internalSetRel r t u)) ∧
          NativeAssignmentTruthAtomRead negative r t u (e 8) (e 0) (e 6) := by
  cases negative <;>
    simp [boundedNativeAssignmentTruthAtomClause,eval_boundedInternalSetAtomGraph_iff,
      Semiformula.eval_substs,closedSetTermIndex,internalSetRel,internalSetNRel]

def boundedNativeAssignmentTruthBinaryClause (disj : Bool) : Semisentence ℒₛₑₜ 9 :=
  membershipBex #2 (membershipBex #3 (membershipBex #6 (membershipBex #7
    (boundedInternalSetBinaryGraph (if disj then 5 else 4) #11 #3 #2 ⋏
      (boundedNativeAssignmentTruthLookup.subst ![#9,#5,#10,#3,#1] ⋏
        (boundedNativeAssignmentTruthLookup.subst ![#9,#5,#10,#2,#0] ⋏
          (if disj then .rel Language.Set.Rel.mem ![#12,#1] ⋎ .rel Language.Set.Rel.mem ![#12,#0]
            else .rel Language.Set.Rel.mem ![#12,#1] ⋏ .rel Language.Set.Rel.mem ![#12,#0])))))))

private theorem boundedNativeAssignmentTruthBinaryClause_bounded (disj : Bool) :
    IsMembershipBounded (boundedNativeAssignmentTruthBinaryClause disj) := by
  unfold boundedNativeAssignmentTruthBinaryClause
  apply IsMembershipBounded.bex
  apply IsMembershipBounded.bex
  apply IsMembershipBounded.bex
  apply IsMembershipBounded.bex
  refine .and (boundedInternalSetBinaryGraph_membershipBounded _ _ _ _) ?_
  refine .and (boundedNativeAssignmentTruthLookup_membershipBounded.subst _) ?_
  refine .and (boundedNativeAssignmentTruthLookup_membershipBounded.subst _) ?_
  cases disj
  · exact .and (.rel _ _) (.rel _ _)
  · exact .or (.rel _ _) (.rel _ _)

@[simp] private theorem boundedNativeAssignmentTruthBinaryClause_eval (disj : Bool) (e : Fin 9 → V) :
    V ⊧/e (boundedNativeAssignmentTruthBinaryClause disj) ↔
      ∃ a ∈ e 2, ∃ b ∈ e 2, ∃ S ∈ e 4, ∃ Q ∈ e 4,
        e 7 = (if disj then internalSetOr a b else internalSetAnd a b) ∧
          NativeAssignmentTruthLookup (e 5) (e 1) (e 6) a S ∧
          NativeAssignmentTruthLookup (e 5) (e 1) (e 6) b Q ∧
          (if disj then e 8 ∈ S ∨ e 8 ∈ Q else e 8 ∈ S ∧ e 8 ∈ Q) := by
  cases disj <;>
    simp [boundedNativeAssignmentTruthBinaryClause,eval_boundedInternalSetBinaryGraph_iff,
      Semiformula.eval_substs,closedSetTermIndex,Semiformula.eval_rel₂,internalSetAnd,internalSetOr]
  all_goals rfl

def boundedNativeAssignmentTruthPrependBody : Semisentence ℒₛₑₜ 14 :=
  boundedAssignmentPrependWitness.subst ![#0,#5,#11,#1,#13,#3] ⋏
    .rel Language.Set.Rel.mem ![#0,#2]

private theorem boundedNativeAssignmentTruthPrependBody_bounded :
    IsMembershipBounded boundedNativeAssignmentTruthPrependBody :=
  .and (boundedAssignmentPrependWitness_membershipBounded.subst _) (.rel _ _)

@[simp] private theorem boundedNativeAssignmentTruthPrependBody_eval (e : Fin 14 → V) :
    V ⊧/e boundedNativeAssignmentTruthPrependBody ↔
      (e 3 = succ (e 11) ∧ e 0 = assignmentPrepend (e 5) (e 11) (e 1) (e 13)) ∧
        e 0 ∈ e 2 := by
  simp [boundedNativeAssignmentTruthPrependBody,Semiformula.eval_substs,closedSetTermIndex,
    Semiformula.eval_rel₂]
  intro _ _
  rfl

def boundedNativeAssignmentTruthUnaryClause (exs : Bool) : Semisentence ℒₛₑₜ 9 :=
  membershipBex #2 (membershipBex #3 (membershipBex #6
    (boundedTaggedKPairGraph (if exs then 7 else 6) #10 #2 ⋏
      (boundedInsertGraph #1 #9 #9 ⋏
        (boundedNativeAssignmentTruthLookup.subst ![#8,#4,#1,#2,#0] ⋏
          (if exs then membershipBex #3 (membershipBex #7 boundedNativeAssignmentTruthPrependBody)
            else membershipBall #3 (membershipBex #7 boundedNativeAssignmentTruthPrependBody)))))))

private theorem boundedNativeAssignmentTruthUnaryClause_bounded (exs : Bool) :
    IsMembershipBounded (boundedNativeAssignmentTruthUnaryClause exs) := by
  unfold boundedNativeAssignmentTruthUnaryClause
  apply IsMembershipBounded.bex
  apply IsMembershipBounded.bex
  apply IsMembershipBounded.bex
  refine .and (boundedTaggedKPairGraph_membershipBounded _ _ _) ?_
  refine .and (boundedInsertGraph_membershipBounded _ _ _) ?_
  refine .and (boundedNativeAssignmentTruthLookup_membershipBounded.subst _) ?_
  cases exs
  · exact .ball #3 (.bex #7 boundedNativeAssignmentTruthPrependBody_bounded)
  · exact .bex #3 (.bex #7 boundedNativeAssignmentTruthPrependBody_bounded)

@[simp] private theorem boundedNativeAssignmentTruthUnaryClause_eval (exs : Bool) (e : Fin 9 → V) :
    V ⊧/e (boundedNativeAssignmentTruthUnaryClause exs) ↔
      ∃ a ∈ e 2, ∃ N ∈ e 2, ∃ S ∈ e 4,
        e 7 = (if exs then internalSetExs a else internalSetAll a) ∧
          N = succ (e 6) ∧ NativeAssignmentTruthLookup (e 5) (e 1) N a S ∧
          (if exs then ∃ x ∈ e 0, ∃ w ∈ e 3, w = assignmentPrepend (e 0) (e 6) x (e 8) ∧ w ∈ S
            else ∀ x ∈ e 0, ∃ w ∈ e 3, w = assignmentPrepend (e 0) (e 6) x (e 8) ∧ w ∈ S) := by
  cases exs <;>
    simp [boundedNativeAssignmentTruthUnaryClause,eval_boundedTaggedKPairGraph_iff,
      eval_boundedInsertGraph_iff,Semiformula.eval_substs,closedSetTermIndex,SetTheory.succ,
      internalSetAll,internalSetExs]

def boundedNativeAssignmentTruthClause : Semisentence ℒₛₑₜ 9 :=
  boundedNativeAssignmentTruthAtomClause false ⋎ boundedNativeAssignmentTruthAtomClause true ⋎ boundedInternalSetVerumGraph #7 ⋎
    (boundedInternalSetFalsumGraph #7 ⋏ ⊥) ⋎
    boundedNativeAssignmentTruthBinaryClause false ⋎ boundedNativeAssignmentTruthBinaryClause true ⋎
    boundedNativeAssignmentTruthUnaryClause false ⋎ boundedNativeAssignmentTruthUnaryClause true

private theorem boundedNativeAssignmentTruthClause_bounded : IsMembershipBounded boundedNativeAssignmentTruthClause :=
  .or (boundedNativeAssignmentTruthAtomClause_bounded false) (.or (boundedNativeAssignmentTruthAtomClause_bounded true)
    (.or (boundedInternalSetVerumGraph_membershipBounded _)
      (.or (.and (boundedInternalSetFalsumGraph_membershipBounded _) .falsum)
        (.or (boundedNativeAssignmentTruthBinaryClause_bounded false) (.or (boundedNativeAssignmentTruthBinaryClause_bounded true)
          (.or (boundedNativeAssignmentTruthUnaryClause_bounded false) (boundedNativeAssignmentTruthUnaryClause_bounded true)))))))

@[simp] private theorem boundedNativeAssignmentTruthClause_eval (e : Fin 9 → V) :
    V ⊧/e boundedNativeAssignmentTruthClause ↔
      NativeAssignmentTruthClause (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) := by
  simp [boundedNativeAssignmentTruthClause,NativeAssignmentTruthClause,
    eval_boundedInternalSetVerumGraph_iff,eval_boundedInternalSetFalsumGraph_iff]

/-- Coverage environment A,U,T,n,p. -/
def boundedNativeAssignmentTruthPoolCoverage : Semisentence ℒₛₑₜ 5 :=
  membershipBall #1 (membershipBall #2
    (((boundedTaggedKPairGraph 6 #6 #1 ⋎ boundedTaggedKPairGraph 7 #6 #1) ⋏
      boundedInsertGraph #0 #5 #5) ➝
        membershipBall #4 (boundedFunctionGraph #0 #6 #3 ➝
          membershipBall #3 (membershipBex #6
            (boundedAssignmentPrependWitness.subst ![#0,#5,#8,#1,#2,#3])))))

private theorem boundedNativeAssignmentTruthPoolCoverage_bounded : IsMembershipBounded boundedNativeAssignmentTruthPoolCoverage :=
  .ball #1 (.ball #2
    ((IsMembershipBounded.and (.or (boundedTaggedKPairGraph_membershipBounded _ _ _)
      (boundedTaggedKPairGraph_membershipBounded _ _ _))
      (boundedInsertGraph_membershipBounded _ _ _)).imp
        (.ball #4 ((boundedFunctionGraph_membershipBounded _ _ _).imp
          (.ball #3 (.bex #6 (boundedAssignmentPrependWitness_membershipBounded.subst _)))))))

@[simp] private theorem boundedNativeAssignmentTruthPoolCoverage_eval (e : Fin 5 → V) :
    V ⊧/e boundedNativeAssignmentTruthPoolCoverage ↔
      NativeAssignmentTruthPoolCoverage (e 0) (e 1) (e 2) (e 3) (e 4) := by
  have hRaw : V ⊧/e boundedNativeAssignmentTruthPoolCoverage ↔
      ∀ a ∈ e 1, ∀ N ∈ e 1,
        ((e 4 = internalSetAll a ∨ e 4 = internalSetExs a) ∧ N = succ (e 3)) →
          ∀ v ∈ e 2, v ∈ (e 0) ^ (e 3) →
            ∀ x ∈ e 0, ∃ w ∈ e 2,
              N = succ (e 3) ∧ w = assignmentPrepend (e 0) (e 3) x v := by
    simp [boundedNativeAssignmentTruthPoolCoverage,eval_boundedTaggedKPairGraph_iff,
      eval_boundedInsertGraph_iff,eval_boundedFunctionGraph_iff,
      Semiformula.eval_substs,closedSetTermIndex,SetTheory.succ,internalSetAll,internalSetExs]
  rw [hRaw]
  constructor
  · intro h a ha N hN hAnte v hv hFn x hx
    obtain ⟨w,hw,_heq,rfl⟩ := h a ha N hN hAnte v hv hFn x hx
    exact hw
  · intro h a ha N hN hAnte v hv hFn x hx
    exact ⟨assignmentPrepend (e 0) (e 3) x v,h a ha N hN hAnte v hv hFn x hx,hAnte.2,rfl⟩

/-- Row environment A,C,U,T,W,H,n,p,S. -/
def boundedNativeAssignmentTruthFamilyRow : Semisentence ℒₛₑₜ 9 :=
  membershipBall #8 (.rel Language.Set.Rel.mem ![#0,#4]) ⋏
    (membershipBall #3
      (.rel Language.Set.Rel.mem ![#0,#9] ⭤
        (boundedFunctionGraph #0 #7 #1 ⋏
          boundedNativeAssignmentTruthClause.subst ![#1,#2,#3,#4,#5,#6,#7,#8,#0])) ⋏
      boundedNativeAssignmentTruthPoolCoverage.subst ![#0,#2,#3,#6,#7])

private theorem boundedNativeAssignmentTruthFamilyRow_bounded : IsMembershipBounded boundedNativeAssignmentTruthFamilyRow :=
  .and (.ball #8 (.rel _ _))
    (.and (.ball #3 ((IsMembershipBounded.rel _ _).iff (.and (boundedFunctionGraph_membershipBounded _ _ _)
      (boundedNativeAssignmentTruthClause_bounded.subst _)))) (boundedNativeAssignmentTruthPoolCoverage_bounded.subst _))

@[simp] private theorem boundedNativeAssignmentTruthFamilyRow_eval (e : Fin 9 → V) :
    V ⊧/e boundedNativeAssignmentTruthFamilyRow ↔
      e 8 ⊆ e 3 ∧
        (∀ v ∈ e 3, v ∈ e 8 ↔ v ∈ (e 0) ^ (e 6) ∧
          NativeAssignmentTruthClause (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) v) ∧
        NativeAssignmentTruthPoolCoverage (e 0) (e 2) (e 3) (e 6) (e 7) := by
  simp [boundedNativeAssignmentTruthFamilyRow,eval_boundedFunctionGraph_iff,Semiformula.eval_substs,
    closedSetTermIndex,Semiformula.eval_rel₂,subset_def]
  rfl

/-- Fixed seven-argument literal checker, in the order A,C,U,T,W,H,Z. -/
def boundedNativeAssignmentTruthFamilyCertificate : Semisentence ℒₛₑₜ 7 :=
  boundedNumeralGraph 0 #6 ⋏
    (boundedInternalSetFormulaCertificate.subst ![#6,#1,#2] ⋏
      (boundedFunctionGraph #5 #1 #4 ⋏
        membershipBall #2 (membershipBall #3 (membershipBall #6
          (boundedNativeAssignmentTruthLookup.subst ![#8,#4,#2,#1,#0] ➝
            boundedNativeAssignmentTruthFamilyRow.subst ![#3,#4,#5,#6,#7,#8,#2,#1,#0])))))

theorem boundedNativeAssignmentTruthFamilyCertificate_membershipBounded :
    IsMembershipBounded boundedNativeAssignmentTruthFamilyCertificate :=
  .and (boundedNumeralGraph_membershipBounded _ _)
    (.and (boundedInternalSetFormulaCertificate_membershipBounded.subst _)
      (.and (boundedFunctionGraph_membershipBounded _ _ _)
        (.ball #2 (.ball #3 (.ball #6
          ((boundedNativeAssignmentTruthLookup_membershipBounded.subst _).imp
            (boundedNativeAssignmentTruthFamilyRow_bounded.subst _)))))))

/-- Exact all-raw semantics uses only ambient Z. In particular, T is not
assumed to equal the full native finite-assignment carrier. -/
@[simp] theorem eval_boundedNativeAssignmentTruthFamilyCertificate_iff (e : Fin 7 → V) :
    V ⊧/e boundedNativeAssignmentTruthFamilyCertificate ↔
      IsNativeAssignmentTruthFamilyCertificate
        (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) := by
  simp [boundedNativeAssignmentTruthFamilyCertificate,IsNativeAssignmentTruthFamilyCertificate,
    eval_boundedNumeralGraph_iff,eval_boundedFunctionGraph_iff,
    Semiformula.eval_substs,closedSetTermIndex,zero_def]

end LO.FirstOrder.SetTheory
