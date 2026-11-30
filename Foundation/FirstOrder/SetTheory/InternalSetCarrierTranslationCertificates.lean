module

public import Foundation.FirstOrder.SetTheory.InternalSetCarrierTranslationCorrectness
public import Foundation.FirstOrder.SetTheory.NativeAssignmentTruthCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetHFFunctionBounds
public import Foundation.FirstOrder.SetTheory.NativeAssignmentTruthVerification

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A support-free finite check for the atomic carrier rewrite. Only
syntax is examined; neither satisfaction nor the source structure occurs. -/
def boundedCarrierTranslationAtomOutput (negative : Bool) : Semisentence ℒₛₑₜ 5 :=
  (boundedTaggedKPairGraph 1 #3 #1 ⋏
    (((boundedNumeralGraph 0 #2 ⋏ boundedTaggedKPairGraph 1 #4 #1) ⋏
        boundedInternalSetConstantGraph (if negative then 3 else 2) #0) ⋎
      (∼(boundedNumeralGraph 0 #2 ⋏ boundedTaggedKPairGraph 1 #4 #1) ⋏
        boundedInternalSetConstantGraph (if negative then 2 else 3) #0))) ⋎
  (∼boundedTaggedKPairGraph 1 #3 #1 ⋏
    ((boundedTaggedKPairGraph 1 #4 #1 ⋏
      ((boundedNumeralGraph 1 #2 ⋏ boundedInternalSetConstantGraph (if negative then 3 else 2) #0) ⋎
        (∼boundedNumeralGraph 1 #2 ⋏ boundedInternalSetConstantGraph (if negative then 2 else 3) #0))) ⋎
      (∼boundedTaggedKPairGraph 1 #4 #1 ⋏
        boundedInternalSetAtomGraph (if negative then 1 else 0) #0 #2 #3 #4)))

theorem boundedCarrierTranslationAtomOutput_membershipBounded (negative : Bool) :
    IsMembershipBounded (boundedCarrierTranslationAtomOutput negative) :=
  .or (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
    (.or (.and (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedTaggedKPairGraph_membershipBounded _ _ _))
        (boundedInternalSetConstantGraph_membershipBounded _ _))
      (.and (IsMembershipBounded.and (boundedNumeralGraph_membershipBounded _ _)
        (boundedTaggedKPairGraph_membershipBounded _ _ _)).neg
          (boundedInternalSetConstantGraph_membershipBounded _ _))))
    (.and (boundedTaggedKPairGraph_membershipBounded _ _ _).neg
      (.or (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
        (.or (.and (boundedNumeralGraph_membershipBounded _ _)
          (boundedInternalSetConstantGraph_membershipBounded _ _))
          (.and (boundedNumeralGraph_membershipBounded _ _).neg
            (boundedInternalSetConstantGraph_membershipBounded _ _))))
        (.and (boundedTaggedKPairGraph_membershipBounded _ _ _).neg
          (boundedInternalSetAtomGraph_membershipBounded _ _ _ _ _))))

/-- Local production arguments are k,C,U,W,H,n,p,q. The parse support
bounds source payloads; the range bounds translated child formulas. -/
def boundedCarrierTranslationAtomicClause (negative : Bool) : Semisentence ℒₛₑₜ 8 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4
    (boundedInternalSetAtomGraph (if negative then 1 else 0) #9 #2 #1 #0 ⋏
      (boundedCarrierTranslationAtomOutput negative).subst ![#10,#3,#2,#1,#0])))

theorem boundedCarrierTranslationAtomicClause_membershipBounded (negative : Bool) :
    IsMembershipBounded (boundedCarrierTranslationAtomicClause negative) :=
  .bex #2 (.bex #3 (.bex #4 (.and (boundedInternalSetAtomGraph_membershipBounded _ _ _ _ _)
    ((boundedCarrierTranslationAtomOutput_membershipBounded negative).subst _))))

def boundedCarrierTranslationBinaryClause (disj : Bool) : Semisentence ℒₛₑₜ 8 :=
  membershipBex #2 (membershipBex #3 (membershipBex #5 (membershipBex #6
    (boundedInternalSetBinaryGraph (if disj then 5 else 4) #10 #3 #2 ⋏
      (boundedNativeAssignmentTruthLookup.subst ![#8,#5,#9,#3,#1] ⋏
        (boundedNativeAssignmentTruthLookup.subst ![#8,#5,#9,#2,#0] ⋏
          boundedInternalSetBinaryGraph (if disj then 5 else 4) #11 #1 #0))))))

theorem boundedCarrierTranslationBinaryClause_membershipBounded (disj : Bool) :
    IsMembershipBounded (boundedCarrierTranslationBinaryClause disj) :=
  .bex #2 (.bex #3 (.bex #5 (.bex #6
    (.and (boundedInternalSetBinaryGraph_membershipBounded _ _ _ _)
      (.and (boundedNativeAssignmentTruthLookup_membershipBounded.subst _)
        (.and (boundedNativeAssignmentTruthLookup_membershipBounded.subst _)
          (boundedInternalSetBinaryGraph_membershipBounded _ _ _ _)))))))

def boundedCarrierTranslationUnaryClause (exs : Bool) : Semisentence ℒₛₑₜ 8 :=
  membershipBex #2 (membershipBex #3 (membershipBex #5
    (boundedTaggedKPairGraph (if exs then 7 else 6) #9 #2 ⋏
      (boundedInsertGraph #1 #8 #8 ⋏
        (boundedNativeAssignmentTruthLookup.subst ![#7,#4,#1,#2,#0] ⋏
          boundedTaggedKPairGraph (if exs then 7 else 6) #10 #0)))))

theorem boundedCarrierTranslationUnaryClause_membershipBounded (exs : Bool) :
    IsMembershipBounded (boundedCarrierTranslationUnaryClause exs) :=
  .bex #2 (.bex #3 (.bex #5
    (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and (boundedNativeAssignmentTruthLookup_membershipBounded.subst _)
          (boundedTaggedKPairGraph_membershipBounded _ _ _))))))

def boundedCarrierTranslationClause : Semisentence ℒₛₑₜ 8 :=
  boundedCarrierTranslationAtomicClause false ⋎ boundedCarrierTranslationAtomicClause true ⋎
    (boundedInternalSetVerumGraph #6 ⋏ boundedInternalSetVerumGraph #7) ⋎
    (boundedInternalSetFalsumGraph #6 ⋏ boundedInternalSetFalsumGraph #7) ⋎
    boundedCarrierTranslationBinaryClause false ⋎ boundedCarrierTranslationBinaryClause true ⋎
    boundedCarrierTranslationUnaryClause false ⋎ boundedCarrierTranslationUnaryClause true

theorem boundedCarrierTranslationClause_membershipBounded :
    IsMembershipBounded boundedCarrierTranslationClause :=
  .or (boundedCarrierTranslationAtomicClause_membershipBounded false)
    (.or (boundedCarrierTranslationAtomicClause_membershipBounded true)
      (.or (.and (boundedInternalSetVerumGraph_membershipBounded _)
        (boundedInternalSetVerumGraph_membershipBounded _))
        (.or (.and (boundedInternalSetFalsumGraph_membershipBounded _)
          (boundedInternalSetFalsumGraph_membershipBounded _))
          (.or (boundedCarrierTranslationBinaryClause_membershipBounded false)
            (.or (boundedCarrierTranslationBinaryClause_membershipBounded true)
              (.or (boundedCarrierTranslationUnaryClause_membershipBounded false)
                (boundedCarrierTranslationUnaryClause_membershipBounded true)))))))

/-- A literal bounded syntax-production checker. Arguments k,F,C,U,H,W.
The parser and every translated child are checked as actual graph rows. -/
def boundedInternalSetCarrierTranslationCertificate : Semisentence ℒₛₑₜ 6 :=
  boundedInternalSetFormulaCertificate.subst ![#1,#2,#3] ⋏
    (boundedFunctionGraph #4 #2 #5 ⋏
      membershipBall #3 (membershipBall #4 (membershipBall #7
        (boundedNativeAssignmentTruthLookup.subst ![#7,#5,#2,#1,#0] ➝
          boundedCarrierTranslationClause.subst ![#3,#5,#6,#8,#7,#2,#1,#0]))))

theorem boundedInternalSetCarrierTranslationCertificate_membershipBounded :
    IsMembershipBounded boundedInternalSetCarrierTranslationCertificate := by
  refine .and (boundedInternalSetFormulaCertificate_membershipBounded.subst _) ?_
  refine .and (boundedFunctionGraph_membershipBounded _ _ _) ?_
  exact .ball #3 (.ball #4 (.ball #7
    ((boundedNativeAssignmentTruthLookup_membershipBounded.subst _).imp
      (boundedCarrierTranslationClause_membershipBounded.subst _))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Raw supported production equations. This is a syntactic relation:
it never quantifies over structures, assignments, or truth values. -/
def InternalSetCarrierTranslationClause (k C U W H n p q : V) : Prop :=
  (∃ r ∈ U, ∃ t ∈ U, ∃ u ∈ U, p = internalSetRel r t u ∧ q = internalCarrierAtom k r t u) ∨
  (∃ r ∈ U, ∃ t ∈ U, ∃ u ∈ U, p = internalSetNRel r t u ∧ q = internalCarrierNAtom k r t u) ∨
  (p = internalSetVerum ∧ q = internalSetVerum) ∨
  (p = internalSetFalsum ∧ q = internalSetFalsum) ∨
  (∃ a ∈ U, ∃ b ∈ U, ∃ r ∈ W, ∃ s ∈ W, p = internalSetAnd a b ∧
    NativeAssignmentTruthLookup H C n a r ∧ NativeAssignmentTruthLookup H C n b s ∧
      q = internalSetAnd r s) ∨
  (∃ a ∈ U, ∃ b ∈ U, ∃ r ∈ W, ∃ s ∈ W, p = internalSetOr a b ∧
    NativeAssignmentTruthLookup H C n a r ∧ NativeAssignmentTruthLookup H C n b s ∧
      q = internalSetOr r s) ∨
  (∃ a ∈ U, ∃ N ∈ U, ∃ r ∈ W, p = internalSetAll a ∧ N = succ n ∧
    NativeAssignmentTruthLookup H C N a r ∧ q = internalSetAll r) ∨
  (∃ a ∈ U, ∃ N ∈ U, ∃ r ∈ W, p = internalSetExs a ∧ N = succ n ∧
    NativeAssignmentTruthLookup H C N a r ∧ q = internalSetExs r)

def IsInternalSetCarrierTranslationCertificate (k F C U H W : V) : Prop :=
  IsSupportedInternalSetFormulaCertificate F C U ∧ H ∈ W ^ C ∧
    ∀ n ∈ U, ∀ p ∈ U, ∀ q ∈ W, NativeAssignmentTruthLookup H C n p q →
      InternalSetCarrierTranslationClause k C U W H n p q

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons {ξ : Type*} {n l : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) (v : Fin l → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_nil {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    (fun i : Fin 0 ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] := by
  funext i
  exact Fin.elim0 i

@[simp] theorem eval_boundedCarrierTranslationAtomOutput_iff (negative : Bool) (e : Fin 5 → V) :
    V ⊧/e (boundedCarrierTranslationAtomOutput negative) ↔
      e 0 = (if negative then internalCarrierNAtom (e 1) (e 2) (e 3) (e 4)
        else internalCarrierAtom (e 1) (e 2) (e 3) (e 4)) := by
  cases negative <;>
    simp [boundedCarrierTranslationAtomOutput,eval_boundedTaggedKPairGraph_iff,
      eval_boundedNumeralGraph_iff,eval_boundedInternalSetConstantGraph_iff,
      eval_boundedInternalSetAtomGraph_iff]
  all_goals
    simp only [internalSetFvar,internalCarrierAtom,internalCarrierNAtom,
      internalSetVerum,internalSetFalsum,internalSetRel,internalSetNRel]
    split_ifs <;> simp_all
  all_goals tauto

@[simp] private theorem eval_atomic (negative : Bool) (e : Fin 8 → V) :
    V ⊧/e (boundedCarrierTranslationAtomicClause negative) ↔
      ∃ r ∈ e 2, ∃ t ∈ e 2, ∃ u ∈ e 2,
        e 6 = (if negative then internalSetNRel r t u else internalSetRel r t u) ∧
        e 7 = (if negative then internalCarrierNAtom (e 0) r t u
          else internalCarrierAtom (e 0) r t u) := by
  cases negative <;>
    simp [boundedCarrierTranslationAtomicClause,eval_boundedInternalSetAtomGraph_iff,
      Semiformula.eval_substs,closedSetTermIndex,internalSetRel,internalSetNRel]

@[simp] private theorem eval_binary (disj : Bool) (e : Fin 8 → V) :
    V ⊧/e (boundedCarrierTranslationBinaryClause disj) ↔
      ∃ a ∈ e 2, ∃ b ∈ e 2, ∃ r ∈ e 3, ∃ s ∈ e 3,
        e 6 = (if disj then internalSetOr a b else internalSetAnd a b) ∧
          NativeAssignmentTruthLookup (e 4) (e 1) (e 5) a r ∧
          NativeAssignmentTruthLookup (e 4) (e 1) (e 5) b s ∧
          e 7 = (if disj then internalSetOr r s else internalSetAnd r s) := by
  cases disj <;>
    simp [boundedCarrierTranslationBinaryClause,eval_boundedInternalSetBinaryGraph_iff,
      Semiformula.eval_substs,closedSetTermIndex,internalSetAnd,internalSetOr]

@[simp] private theorem eval_unary (exs : Bool) (e : Fin 8 → V) :
    V ⊧/e (boundedCarrierTranslationUnaryClause exs) ↔
      ∃ a ∈ e 2, ∃ N ∈ e 2, ∃ r ∈ e 3,
        e 6 = (if exs then internalSetExs a else internalSetAll a) ∧ N = succ (e 5) ∧
          NativeAssignmentTruthLookup (e 4) (e 1) N a r ∧
          e 7 = (if exs then internalSetExs r else internalSetAll r) := by
  cases exs <;>
    simp [boundedCarrierTranslationUnaryClause,eval_boundedTaggedKPairGraph_iff,
      eval_boundedInsertGraph_iff,SetTheory.succ,Semiformula.eval_substs,closedSetTermIndex,
      internalSetAll,internalSetExs]

@[simp] theorem eval_boundedCarrierTranslationClause_iff (e : Fin 8 → V) :
    V ⊧/e boundedCarrierTranslationClause ↔
      InternalSetCarrierTranslationClause (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) := by
  simp [boundedCarrierTranslationClause,InternalSetCarrierTranslationClause,
    eval_boundedInternalSetVerumGraph_iff,eval_boundedInternalSetFalsumGraph_iff]

@[simp] theorem eval_boundedInternalSetCarrierTranslationCertificate_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalSetCarrierTranslationCertificate ↔
      IsInternalSetCarrierTranslationCertificate (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) := by
  simp [boundedInternalSetCarrierTranslationCertificate,IsInternalSetCarrierTranslationCertificate,
    eval_boundedFunctionGraph_iff,Semiformula.eval_substs,closedSetTermIndex]


variable [V ⊧ₘ* 𝗭𝗙]

/-- Every accepted production row is the actual deterministic translation.
Soundness uses native definable rank induction, not external induction on
the purportedly finite graph. No HF assumption is needed here. -/
theorem IsInternalSetCarrierTranslationCertificate.correct {k F C U H W n p q : V}
    (h : IsInternalSetCarrierTranslationCertificate k F C U H W)
    (hLookup : NativeAssignmentTruthLookup H C n p q) :
    q = internalSetCarrierTranslation k p := by
  have hAll : ∀ p : V, True → ∀ n q,
      NativeAssignmentTruthLookup H C n p q → q = internalSetCarrierTranslation k p := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ ∀ n q, NativeAssignmentTruthLookup H C n p q →
        q = internalSetCarrierTranslation k p) (by
          unfold NativeAssignmentTruthLookup
          definability)
    intro p _ ih n q hRow
    have hBounds := h.1.root_bounds hRow.1
    have hq : q ∈ W := (mem_of_mem_functions h.2.1 hRow.2).2
    have hClause := h.2.2 n hBounds.1 p hBounds.2 q hq hRow
    rcases hClause with hR | hN | hT | hF | hA | hO | hU | hE
    · obtain ⟨r,_hr,t,_ht,u,_hu,rfl,rfl⟩ := hR
      exact (internalSetCarrierTranslation_rel k r t u).symm
    · obtain ⟨r,_hr,t,_ht,u,_hu,rfl,rfl⟩ := hN
      exact (internalSetCarrierTranslation_nrel k r t u).symm
    · obtain ⟨rfl,rfl⟩ := hT
      exact (internalSetCarrierTranslation_verum k).symm
    · obtain ⟨rfl,rfl⟩ := hF
      exact (internalSetCarrierTranslation_falsum k).symm
    · obtain ⟨a,_ha,b,_hb,r,_hr,s,_hs,rfl,ha,hb,rfl⟩ := hA
      rw [ih a trivial (rank_lt_internalSetAnd_left a b) n r ha,
        ih b trivial (rank_lt_internalSetAnd_right a b) n s hb,
        internalSetCarrierTranslation_and]
    · obtain ⟨a,_ha,b,_hb,r,_hr,s,_hs,rfl,ha,hb,rfl⟩ := hO
      rw [ih a trivial (rank_lt_internalSetOr_left a b) n r ha,
        ih b trivial (rank_lt_internalSetOr_right a b) n s hb,
        internalSetCarrierTranslation_or]
    · obtain ⟨a,_ha,N,_hN,r,_hr,rfl,rfl,ha,rfl⟩ := hU
      rw [ih a trivial (rank_lt_internalSetAll a) (succ n) r ha,
        internalSetCarrierTranslation_all]
    · obtain ⟨a,_ha,N,_hN,r,_hr,rfl,rfl,ha,rfl⟩ := hE
      rw [ih a trivial (rank_lt_internalSetExs a) (succ n) r ha,
        internalSetCarrierTranslation_exs]
  exact hAll p trivial n q hLookup

/-- The actual native translation family on supplied context/code keys. -/
noncomputable def internalSetCarrierTranslationFamily (k C : V) : V :=
  classFunctionRestriction (fun z ↦ internalSetCarrierTranslation k (kpair.π₂ z))
    (by definability) C

@[simp] theorem kpair_mem_internalSetCarrierTranslationFamily_iff {k C z q : V} :
    ⟨z,q⟩ₖ ∈ internalSetCarrierTranslationFamily k C ↔
      z ∈ C ∧ q = internalSetCarrierTranslation k (kpair.π₂ z) :=
  kpair_mem_classFunctionRestriction

theorem internalSetCarrierTranslationFamily_mem_function (k C : V) :
    internalSetCarrierTranslationFamily k C ∈
      range (internalSetCarrierTranslationFamily k C) ^ C := by
  let G : V → V := fun z ↦ internalSetCarrierTranslation k (kpair.π₂ z)
  have hG : ℒₛₑₜ-function₁[V] G := by
    exact Language.DefinableFunction₂.comp (F := internalSetCarrierTranslation)
      (.const k) (by definability)
  change classFunctionRestriction G hG C ∈ range (classFunctionRestriction G hG C) ^ C
  simpa only [domain_classFunctionRestriction] using
    (classFunctionRestriction.isFunction G hG C).mem_function

/-- Exact production completeness for the actual family. The source
parse certificate supplies all source bounds and all child obligations. -/
theorem internalSetCarrierTranslationFamily_satisfies_certificate {k F C U : V}
    (hParse : IsSupportedInternalSetFormulaCertificate F C U) :
    IsInternalSetCarrierTranslationCertificate k F C U
      (internalSetCarrierTranslationFamily k C)
      (range (internalSetCarrierTranslationFamily k C)) := by
  refine ⟨hParse,internalSetCarrierTranslationFamily_mem_function k C,?_⟩
  intro n _hn p _hp q _hq hLookup
  have hq := (kpair_mem_internalSetCarrierTranslationFamily_iff.mp hLookup.2).2
  simp only [kpair.π₂_kpair] at hq
  subst q
  obtain ⟨m,_hm,s,_hs,he,hClause⟩ := hParse _ hLookup.1
  obtain ⟨rfl,rfl⟩ := kpair_iff.mp he
  have hChild {j a : V} (ha : (⟨j,a⟩ₖ : V) ∈ C) :
      internalSetCarrierTranslation k a ∈ range (internalSetCarrierTranslationFamily k C) ∧
        NativeAssignmentTruthLookup (internalSetCarrierTranslationFamily k C) C j a
          (internalSetCarrierTranslation k a) := by
    have hRow : (⟨(⟨j,a⟩ₖ : V),internalSetCarrierTranslation k a⟩ₖ : V) ∈
        internalSetCarrierTranslationFamily k C :=
      kpair_mem_internalSetCarrierTranslationFamily_iff.mpr ⟨ha,by simp⟩
    exact ⟨mem_range_of_kpair_mem hRow,ha,hRow⟩
  rcases hClause.2 with hR | hN | hT | hF | hA | hO | hU | hE
  · obtain ⟨r,hr,t,ht,u,hu,_hTwo,_hr,rfl,_ht,_hu⟩ := hR
    exact Or.inl ⟨r,hr,t,ht,u,hu,rfl,internalSetCarrierTranslation_rel k r t u⟩
  · obtain ⟨r,hr,t,ht,u,hu,_hTwo,_hr,rfl,_ht,_hu⟩ := hN
    exact Or.inr (Or.inl ⟨r,hr,t,ht,u,hu,rfl,internalSetCarrierTranslation_nrel k r t u⟩)
  · subst p
    exact Or.inr (Or.inr (Or.inl ⟨rfl,internalSetCarrierTranslation_verum k⟩))
  · subst p
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,internalSetCarrierTranslation_falsum k⟩)))
  · obtain ⟨a,ha,b,hb,rfl,hCa,hCb⟩ := hA
    right; right; right; right; left
    exact ⟨a,ha,b,hb,_,(hChild hCa).1,_,(hChild hCb).1,rfl,
      (hChild hCa).2,(hChild hCb).2,internalSetCarrierTranslation_and k a b⟩
  · obtain ⟨a,ha,b,hb,rfl,hCa,hCb⟩ := hO
    right; right; right; right; right; left
    exact ⟨a,ha,b,hb,_,(hChild hCa).1,_,(hChild hCb).1,rfl,
      (hChild hCa).2,(hChild hCb).2,internalSetCarrierTranslation_or k a b⟩
  · obtain ⟨a,ha,hN,rfl,hCa⟩ := hU
    right; right; right; right; right; right; left
    exact ⟨a,ha,succ n,hN,_,(hChild hCa).1,rfl,rfl,(hChild hCa).2,
      internalSetCarrierTranslation_all k a⟩
  · obtain ⟨a,ha,hN,rfl,hCa⟩ := hE
    right; right; right; right; right; right; right
    exact ⟨a,ha,succ n,hN,_,(hChild hCa).1,rfl,rfl,(hChild hCa).2,
      internalSetCarrierTranslation_exs k a⟩


/-- Native finiteness of the parsed key set gives an actual HF graph.
The distinguished name need not be HF; it is compared, never emitted. -/
theorem internalSetCarrierTranslationFamily_mem_cumulativeHierarchy_omega {k F C U : V}
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : IsSupportedInternalSetFormulaCertificate F C U)
    (hF : F ⊆ cumulativeHierarchy (ω : V)) :
    internalSetCarrierTranslationFamily k C ∈ cumulativeHierarchy (ω : V) := by
  unfold internalSetCarrierTranslationFamily
  apply classFunctionRestriction_mem_cumulativeHierarchy_omega _ _ hC
  intro z hz
  obtain ⟨n,_hn,p,_hp,rfl,_hClause⟩ := hParse z hz
  have hValid := hParse.forget.formula hz
  have hUp : IsInternalSetFormula (insert k F) n p :=
    hValid.mono_free (by intro i hi; exact mem_insert.mpr (.inr hi))
  simpa only [kpair.π₂_kpair] using
    hUp.carrierTranslation_formula.mem_cumulativeHierarchy_omega_of_free_codes hF

theorem internalSetCarrierTranslationFamily_range_mem_cumulativeHierarchy_omega {k F C U : V}
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : IsSupportedInternalSetFormulaCertificate F C U)
    (hF : F ⊆ cumulativeHierarchy (ω : V)) :
    range (internalSetCarrierTranslationFamily k C) ∈ cumulativeHierarchy (ω : V) := by
  unfold internalSetCarrierTranslationFamily
  apply classFunctionRestriction_range_mem_cumulativeHierarchy_omega _ _ hC
  intro z hz
  obtain ⟨n,_hn,p,_hp,rfl,_hClause⟩ := hParse z hz
  have hValid := hParse.forget.formula hz
  have hUp : IsInternalSetFormula (insert k F) n p :=
    hValid.mono_free (by intro i hi; exact mem_insert.mpr (.inr hi))
  simpa only [kpair.π₂_kpair] using
    hUp.carrierTranslation_formula.mem_cumulativeHierarchy_omega_of_free_codes hF

/-- Root arguments q,k,F,n,p,C,U,H,W. All witnesses are syntactic
objects, not structure-dependent values or truth tables. -/
def boundedInternalSetCarrierTranslationRoot : Semisentence ℒₛₑₜ 9 :=
  boundedInternalSetCarrierTranslationCertificate.subst ![#1,#2,#5,#6,#7,#8] ⋏
    boundedNativeAssignmentTruthLookup.subst ![#7,#5,#3,#4,#0]

theorem boundedInternalSetCarrierTranslationRoot_membershipBounded :
    IsMembershipBounded boundedInternalSetCarrierTranslationRoot :=
  .and (boundedInternalSetCarrierTranslationCertificate_membershipBounded.subst _)
    (boundedNativeAssignmentTruthLookup_membershipBounded.subst _)

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem eval_boundedInternalSetCarrierTranslationRoot_iff (e : Fin 9 → V) :
    V ⊧/e boundedInternalSetCarrierTranslationRoot ↔
      IsInternalSetCarrierTranslationCertificate (e 1) (e 2) (e 5) (e 6) (e 7) (e 8) ∧
        NativeAssignmentTruthLookup (e 7) (e 5) (e 3) (e 4) (e 0) := by
  simp [boundedInternalSetCarrierTranslationRoot,Semiformula.eval_substs,closedSetTermIndex]

/-- All four actual compiler witnesses are HF when the source free-name
support is HF. No selection of a family of witnesses or Choice is used. -/
theorem IsInternalSetFormula.exists_hf_carrierTranslationRoot {k F n p : V}
    (hp : IsInternalSetFormula F n p) (hF : F ⊆ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
      ∃ H ∈ cumulativeHierarchy (ω : V), ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetCarrierTranslation k p,k,F,n,p,C,U,H,W]
          boundedInternalSetCarrierTranslationRoot := by
  obtain ⟨C,hC,U,hU,hParsing⟩ := hp.exists_hf_bounded_certificate_of_free_codes hF
  obtain ⟨hParse,hKey⟩ := (eval_boundedInternalSetFormulaWitness_iff _).mp hParsing
  refine ⟨C,hC,U,hU,internalSetCarrierTranslationFamily k C,
    internalSetCarrierTranslationFamily_mem_cumulativeHierarchy_omega hC hParse hF,
    range (internalSetCarrierTranslationFamily k C),
    internalSetCarrierTranslationFamily_range_mem_cumulativeHierarchy_omega hC hParse hF,?_⟩
  apply (eval_boundedInternalSetCarrierTranslationRoot_iff _).mpr
  refine ⟨internalSetCarrierTranslationFamily_satisfies_certificate hParse,hKey,?_⟩
  exact kpair_mem_internalSetCarrierTranslationFamily_iff.mpr ⟨hKey,by simp⟩

/-- A fixed four-witness compiler formula. Only the leading prefix is
unbounded; the syntax-production checking matrix is membership-bounded. -/
def internalSetCarrierTranslationVerifier : Semisentence ℒₛₑₜ 5 :=
  ∃⁰ ∃⁰ ∃⁰ ∃⁰
    boundedInternalSetCarrierTranslationRoot.subst ![#4,#5,#6,#7,#8,#3,#2,#1,#0]

theorem internalSetCarrierTranslationVerifier_sigmaOne :
    IsLevyFormula 𝚺 1 internalSetCarrierTranslationVerifier :=
  (IsLevyFormula.of_bounded 𝚷
    (boundedInternalSetCarrierTranslationRoot_membershipBounded.subst _)).sigma.exs.exs.exs

@[simp] theorem eval_internalSetCarrierTranslationVerifier_iff (e : Fin 5 → V) :
    V ⊧/e internalSetCarrierTranslationVerifier ↔
      IsInternalSetFormula (e 2) (e 3) (e 4) ∧ e 0 = internalSetCarrierTranslation (e 1) (e 4) := by
  have hShape : V ⊧/e internalSetCarrierTranslationVerifier ↔
      ∃ C U H W, IsInternalSetCarrierTranslationCertificate (e 1) (e 2) C U H W ∧
        NativeAssignmentTruthLookup H C (e 3) (e 4) (e 0) := by
    simp [internalSetCarrierTranslationVerifier,Semiformula.eval_ex,
      Semiformula.eval_substs,closedSetTermIndex]
  rw [hShape]
  constructor
  · rintro ⟨C,U,H,W,hCert,hRoot⟩
    exact ⟨hCert.1.forget.formula hRoot.1,hCert.correct hRoot⟩
  · rintro ⟨hp,hq⟩
    obtain ⟨C,U,hParsing⟩ := hp.exists_bounded_certificate
    obtain ⟨hParse,hKey⟩ := (eval_boundedInternalSetFormulaWitness_iff _).mp hParsing
    refine ⟨C,U,internalSetCarrierTranslationFamily (e 1) C,
      range (internalSetCarrierTranslationFamily (e 1) C),
      internalSetCarrierTranslationFamily_satisfies_certificate hParse,hKey,?_⟩
    exact kpair_mem_internalSetCarrierTranslationFamily_iff.mpr
      ⟨hKey,by simp only [kpair.π₂_kpair]; exact hq⟩

/-- Structural local soundness transfers only the literal bounded
matrix. The transitive carrier need not satisfy ZF internally. -/
theorem evalInSet_internalSetCarrierTranslationVerifier_sound {M : V}
    (hM : IsTransitive M) (e : Fin 5 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalSetCarrierTranslationVerifier →
      IsInternalSetFormula (e 2) (e 3) (e 4) ∧ e 0 = internalSetCarrierTranslation (e 1) (e 4) := by
  intro h
  simp only [internalSetCarrierTranslationVerifier,evalInSet_exs_iff] at h
  obtain ⟨C,hC,U,hU,H,hH,W,hW,hBody⟩ := h
  have hEnv : ∀ i, (W :> H :> U :> C :> e) i ∈ M :=
    Fin.cases hW (Fin.cases hH (Fin.cases hU (Fin.cases hC he)))
  have hBounded := boundedInternalSetCarrierTranslationRoot_membershipBounded.subst
    (![#4,#5,#6,#7,#8,#3,#2,#1,#0] : Fin 9 → Semiterm ℒₛₑₜ Empty 9)
  have hActual := (hBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv
    (fun i ↦ nomatch i)).mp hBody
  apply (eval_internalSetCarrierTranslationVerifier_iff e).mp
  simp only [internalSetCarrierTranslationVerifier,Semiformula.eval_ex]
  exact ⟨C,U,H,W,hActual⟩

/-- Actual HF witness availability gives exact local compilation in
every transitive carrier containing HF by inclusion. This is stronger
than merely naming a Sigma-one graph and assuming local absoluteness. -/
theorem evalInSet_internalSetCarrierTranslationVerifier_of_hf_subset {M : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M)
    (hF : e 2 ⊆ cumulativeHierarchy (ω : V)) :
    evalInSet M e Empty.elim internalSetCarrierTranslationVerifier ↔
      IsInternalSetFormula (e 2) (e 3) (e 4) ∧ e 0 = internalSetCarrierTranslation (e 1) (e 4) := by
  constructor
  · exact evalInSet_internalSetCarrierTranslationVerifier_sound hM e he
  · rintro ⟨hp,hq⟩
    obtain ⟨C,hC,U,hU,H,hH,W,hW,hAccept⟩ := hp.exists_hf_carrierTranslationRoot (k := e 1) hF
    have hActual : V ⊧/(W :> H :> U :> C :> e)
        (boundedInternalSetCarrierTranslationRoot.subst ![#4,#5,#6,#7,#8,#3,#2,#1,#0]) := by
      rw [Semiformula.eval_substs]
      have hEnv : (fun i ↦ (![#4,#5,#6,#7,#8,#3,#2,#1,#0] i :
          Semiterm ℒₛₑₜ Empty 9).valm V (W :> H :> U :> C :> e) Empty.elim) =
          ![e 0,e 1,e 2,e 3,e 4,C,U,H,W] := by
        funext i
        fin_cases i <;> rfl
      rw [hEnv,hq]
      exact hAccept
    simp only [internalSetCarrierTranslationVerifier,evalInSet_exs_iff]
    refine ⟨C,hHF _ hC,U,hHF _ hU,H,hHF _ hH,W,hHF _ hW,?_⟩
    have hEnv : ∀ i, (W :> H :> U :> C :> e) i ∈ M :=
      Fin.cases (hHF _ hW) (Fin.cases (hHF _ hH) (Fin.cases (hHF _ hU)
        (Fin.cases (hHF _ hC) he)))
    exact ((boundedInternalSetCarrierTranslationRoot_membershipBounded.subst _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv
      (fun i ↦ nomatch i)).mpr hActual

/-- An accepted syntactic production graph supplies the exact existing
carrier-elimination contract whenever the source formula is bounded. -/
theorem IsInternalSetCarrierTranslationCertificate.eliminates {k F C U H W X n p q : V}
    (h : IsInternalSetCarrierTranslationCertificate k F C U H W)
    (hp : IsInternalBoundedFormula (insert k X) n p)
    (hLookup : NativeAssignmentTruthLookup H C n p q) :
    IsInternalCarrierElimination k X n p q := by
  rw [h.correct hLookup]
  exact hp.carrierTranslation

end LO.FirstOrder.SetTheory
