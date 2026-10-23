module

public import Foundation.FirstOrder.SetTheory.InternalSetFormulaConstructorsBounded
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaDefinitions
public import Foundation.FirstOrder.SetTheory.BoundedSetFunctions
public import Foundation.FirstOrder.SetTheory.BoundedSetOperations
public import Foundation.FirstOrder.SetTheory.InternalSetSyntaxRankBounds
public import Foundation.FirstOrder.SetTheory.InternalSetFiniteWitnessBounds
public import Foundation.FirstOrder.SetTheory.RankStageFunctionBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Bounded atomic parsing, in the order free names,certificate,context,
formula,support. The support bounds only the actual relation and terms. -/
def boundedInternalSetFormulaAtomClause (polarity : ℕ) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (boundedNumeralGraph 2 #0 ⋏ (Semiformula.rel Language.Set.Rel.mem ![#3,#0] ⋏
      (boundedInternalSetAtomGraph polarity #7 #3 #2 #1 ⋏
        (boundedInternalSetTermGraph #4 #6 #2 ⋏ boundedInternalSetTermGraph #4 #6 #1)))))))

theorem boundedInternalSetFormulaAtomClause_membershipBounded (polarity : ℕ) :
    IsMembershipBounded (boundedInternalSetFormulaAtomClause polarity) :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7
    (.and (boundedNumeralGraph_membershipBounded _ _) (.and (.rel _ _)
      (.and (boundedInternalSetAtomGraph_membershipBounded _ _ _ _ _)
        (.and (boundedInternalSetTermGraph_membershipBounded _ _ _)
          (boundedInternalSetTermGraph_membershipBounded _ _ _))))))))

def boundedInternalSetFormulaBinaryClause (tag : ℕ) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5
    (boundedInternalSetBinaryGraph tag #5 #1 #0 ⋏
      (boundedPairMemGraph #3 #4 #1 ⋏ boundedPairMemGraph #3 #4 #0)))

theorem boundedInternalSetFormulaBinaryClause_membershipBounded (tag : ℕ) :
    IsMembershipBounded (boundedInternalSetFormulaBinaryClause tag) :=
  .bex #4 (.bex #5 (.and (boundedInternalSetBinaryGraph_membershipBounded _ _ _ _)
    (.and (boundedPairMemGraph_membershipBounded _ _ _) (boundedPairMemGraph_membershipBounded _ _ _))))

def boundedInternalSetFormulaUnaryClause (tag : ℕ) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5
    (boundedTaggedKPairGraph tag #5 #1 ⋏
      (boundedInsertGraph #0 #4 #4 ⋏ boundedPairMemGraph #3 #0 #1)))

theorem boundedInternalSetFormulaUnaryClause_membershipBounded (tag : ℕ) :
    IsMembershipBounded (boundedInternalSetFormulaUnaryClause tag) :=
  .bex #4 (.bex #5 (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
    (.and (boundedInsertGraph_membershipBounded _ _ _) (boundedPairMemGraph_membershipBounded _ _ _))))

/-- Literal local parsing clause. Arguments X,C,n,p,U. Child obligations
are genuine context/code pairs in C; no rank or hierarchy occurs here. -/
def boundedInternalSetFormulaClause : Semisentence ℒₛₑₜ 5 :=
  boundedNaturalGraph #2 ⋏
    (boundedInternalSetFormulaAtomClause 0 ⋎ boundedInternalSetFormulaAtomClause 1 ⋎
      boundedInternalSetVerumGraph #3 ⋎ boundedInternalSetFalsumGraph #3 ⋎
      boundedInternalSetFormulaBinaryClause 4 ⋎ boundedInternalSetFormulaBinaryClause 5 ⋎
      boundedInternalSetFormulaUnaryClause 6 ⋎ boundedInternalSetFormulaUnaryClause 7)

theorem boundedInternalSetFormulaClause_membershipBounded :
    IsMembershipBounded boundedInternalSetFormulaClause :=
  .and (boundedNaturalGraph_membershipBounded _)
    (.or (boundedInternalSetFormulaAtomClause_membershipBounded 0)
      (.or (boundedInternalSetFormulaAtomClause_membershipBounded 1)
        (.or (boundedInternalSetVerumGraph_membershipBounded _)
          (.or (boundedInternalSetFalsumGraph_membershipBounded _)
            (.or (boundedInternalSetFormulaBinaryClause_membershipBounded 4)
              (.or (boundedInternalSetFormulaBinaryClause_membershipBounded 5)
                (.or (boundedInternalSetFormulaUnaryClause_membershipBounded 6)
                  (boundedInternalSetFormulaUnaryClause_membershipBounded 7))))))))

/-- Every certificate row must be a genuine context/code pair, whose
components and local parsing witnesses are bounded by U. Arguments X,C,U.
Neither U nor X is required HF by this checking matrix. -/
def boundedInternalSetFormulaCertificate : Semisentence ℒₛₑₜ 3 :=
  membershipBall #1 (membershipBex #3 (membershipBex #4
    (boundedKPairGraph #2 #1 #0 ⋏
      boundedInternalSetFormulaClause.subst ![#3,#4,#1,#0,#5])))

theorem boundedInternalSetFormulaCertificate_membershipBounded :
    IsMembershipBounded boundedInternalSetFormulaCertificate :=
  .ball #1 (.bex #3 (.bex #4 (.and (boundedKPairGraph_membershipBounded _ _ _)
    (boundedInternalSetFormulaClause_membershipBounded.subst _))))

/-- Root application. Arguments free names,context,formula,certificate,support. -/
def boundedInternalSetFormulaWitness : Semisentence ℒₛₑₜ 5 :=
  boundedInternalSetFormulaCertificate.subst ![#0,#3,#4] ⋏ boundedPairMemGraph #3 #1 #2

theorem boundedInternalSetFormulaWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetFormulaWitness :=
  .and (boundedInternalSetFormulaCertificate_membershipBounded.subst _)
    (boundedPairMemGraph_membershipBounded _ _ _)

/-- The two leading existential quantifiers are not membership bounds;
the remaining checking matrix is genuinely membership-bounded. -/
def internalSetFormulaCertificateGraph : Semisentence ℒₛₑₜ 3 :=
  ∃⁰ ∃⁰ boundedInternalSetFormulaWitness.subst ![#2,#3,#4,#1,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Native supported parsing obligations, used only to expose the exact
semantics and prove closure of the literal bounded certificates. -/
def internalSetFormulaClauseWithSupport (X C n p U : V) : Prop :=
  n ∈ (ω : V) ∧ (
    (∃ r ∈ U, ∃ t ∈ U, ∃ u ∈ U, (2 : V) ∈ U ∧ r ∈ (2 : V) ∧
      p = internalSetRel r t u ∧ IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u) ∨
    (∃ r ∈ U, ∃ t ∈ U, ∃ u ∈ U, (2 : V) ∈ U ∧ r ∈ (2 : V) ∧
      p = internalSetNRel r t u ∧ IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u) ∨
    p = internalSetVerum ∨ p = internalSetFalsum ∨
    (∃ a ∈ U, ∃ b ∈ U, p = internalSetAnd a b ∧ ⟨n,a⟩ₖ ∈ C ∧ ⟨n,b⟩ₖ ∈ C) ∨
    (∃ a ∈ U, ∃ b ∈ U, p = internalSetOr a b ∧ ⟨n,a⟩ₖ ∈ C ∧ ⟨n,b⟩ₖ ∈ C) ∨
    (∃ a ∈ U, succ n ∈ U ∧ p = internalSetAll a ∧ ⟨succ n,a⟩ₖ ∈ C) ∨
    (∃ a ∈ U, succ n ∈ U ∧ p = internalSetExs a ∧ ⟨succ n,a⟩ₖ ∈ C))

def IsSupportedInternalSetFormulaCertificate (X C U : V) : Prop :=
  ∀ z ∈ C, ∃ n ∈ U, ∃ p ∈ U, z = ⟨n,p⟩ₖ ∧ internalSetFormulaClauseWithSupport X C n p U

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin l → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_nil (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

private theorem eval_atomClause (polarity : ℕ) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetFormulaAtomClause polarity) ↔
      ∃ r ∈ e 4, ∃ t ∈ e 4, ∃ u ∈ e 4, (2 : V) ∈ e 4 ∧ r ∈ (2 : V) ∧
        e 3 = ⟨(polarity : V),⟨(2 : V),⟨r,⟨t,⟨u,(∅ : V)⟩ₖ⟩ₖ⟩ₖ⟩ₖ⟩ₖ ∧
          IsInternalSetTerm (e 0) (e 2) t ∧ IsInternalSetTerm (e 0) (e 2) u := by
  simp [boundedInternalSetFormulaAtomClause,eval_boundedNumeralGraph_iff,
    eval_boundedInternalSetAtomGraph_iff,eval_boundedInternalSetTermGraph_iff]
  simp [standardStructure]

private theorem eval_binaryClause (tag : ℕ) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetFormulaBinaryClause tag) ↔
      ∃ a ∈ e 4, ∃ b ∈ e 4, e 3 = ⟨(tag : V),⟨a,b⟩ₖ⟩ₖ ∧
        ⟨e 2,a⟩ₖ ∈ e 1 ∧ ⟨e 2,b⟩ₖ ∈ e 1 := by
  simp [boundedInternalSetFormulaBinaryClause,eval_boundedInternalSetBinaryGraph_iff]

private theorem eval_unaryClause (tag : ℕ) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetFormulaUnaryClause tag) ↔
      ∃ a ∈ e 4, succ (e 2) ∈ e 4 ∧ e 3 = ⟨(tag : V),a⟩ₖ ∧ ⟨succ (e 2),a⟩ₖ ∈ e 1 := by
  simp [boundedInternalSetFormulaUnaryClause,eval_boundedTaggedKPairGraph_iff,
    eval_boundedInsertGraph_iff,SetTheory.succ]

@[simp] theorem eval_boundedInternalSetFormulaClause_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetFormulaClause ↔
      internalSetFormulaClauseWithSupport (e 0) (e 1) (e 2) (e 3) (e 4) := by
  simp [boundedInternalSetFormulaClause,internalSetFormulaClauseWithSupport,
    eval_boundedNaturalGraph_iff,eval_atomClause,eval_binaryClause,eval_unaryClause,
    eval_boundedInternalSetVerumGraph_iff,eval_boundedInternalSetFalsumGraph_iff,
    internalSetRel,internalSetNRel,internalSetAnd,internalSetOr,internalSetAll,internalSetExs]

@[simp] theorem eval_boundedInternalSetFormulaCertificate_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetFormulaCertificate ↔
      IsSupportedInternalSetFormulaCertificate (e 0) (e 1) (e 2) := by
  simp [boundedInternalSetFormulaCertificate,IsSupportedInternalSetFormulaCertificate,
    eval_boundedKPairGraph_iff,Matrix.constant_eq_singleton]

instance IsSupportedInternalSetFormulaCertificate.defined :
    ℒₛₑₜ-relation₃[V] IsSupportedInternalSetFormulaCertificate
      via boundedInternalSetFormulaCertificate :=
  ⟨eval_boundedInternalSetFormulaCertificate_iff⟩

instance IsSupportedInternalSetFormulaCertificate.definable :
    ℒₛₑₜ-relation₃[V] IsSupportedInternalSetFormulaCertificate :=
  IsSupportedInternalSetFormulaCertificate.defined.to_definable

@[simp] theorem eval_boundedInternalSetFormulaWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetFormulaWitness ↔
      IsSupportedInternalSetFormulaCertificate (e 0) (e 3) (e 4) ∧ ⟨e 1,e 2⟩ₖ ∈ e 3 := by
  simp [boundedInternalSetFormulaWitness,Matrix.constant_eq_singleton]

theorem internalSetFormulaClauseWithSupport.mono {X C n p U D W : V}
    (hCD : C ⊆ D) (hUW : U ⊆ W) (h : internalSetFormulaClauseWithSupport X C n p U) :
    internalSetFormulaClauseWithSupport X D n p W := by
  refine ⟨h.1,?_⟩
  rcases h.2 with h | h | h | h | h | h | h | h
  · obtain ⟨r,hr,t,ht,u,hu,hTwo,hBody⟩ := h
    exact .inl ⟨r,hUW _ hr,t,hUW _ ht,u,hUW _ hu,hUW _ hTwo,hBody⟩
  · obtain ⟨r,hr,t,ht,u,hu,hTwo,hBody⟩ := h
    exact .inr (.inl ⟨r,hUW _ hr,t,hUW _ ht,u,hUW _ hu,hUW _ hTwo,hBody⟩)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · obtain ⟨a,ha,b,hb,heq,hA,hB⟩ := h
    exact .inr (.inr (.inr (.inr (.inl ⟨a,hUW _ ha,b,hUW _ hb,heq,hCD _ hA,hCD _ hB⟩))))
  · obtain ⟨a,ha,b,hb,heq,hA,hB⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a,hUW _ ha,b,hUW _ hb,heq,hCD _ hA,hCD _ hB⟩)))))
  · obtain ⟨a,ha,hn,heq,hA⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a,hUW _ ha,hUW _ hn,heq,hCD _ hA⟩))))))
  · obtain ⟨a,ha,hn,heq,hA⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨a,hUW _ ha,hUW _ hn,heq,hCD _ hA⟩))))))

theorem internalSetFormulaClauseWithSupport.forget {X C n p U : V}
    (h : internalSetFormulaClauseWithSupport X C n p U) :
    internalSetFormulaCertificateClause X C n p := by
  refine ⟨h.1,?_⟩
  rcases h.2 with h | h | h | h | h | h | h | h
  · obtain ⟨r,_hr,t,_ht,u,_hu,_hTwo,hr,heq,ht,hu⟩ := h
    exact .inl ⟨r,t,u,heq,hr,ht,hu⟩
  · obtain ⟨r,_hr,t,_ht,u,_hu,_hTwo,hr,heq,ht,hu⟩ := h
    exact .inr (.inl ⟨r,t,u,heq,hr,ht,hu⟩)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · obtain ⟨a,_ha,b,_hb,hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inl ⟨a,b,hBody⟩))))
  · obtain ⟨a,_ha,b,_hb,hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a,b,hBody⟩)))))
  · obtain ⟨a,_ha,_hn,hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a,hBody⟩))))))
  · obtain ⟨a,_ha,_hn,hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨a,hBody⟩))))))

theorem IsSupportedInternalSetFormulaCertificate.root_bounds {X C U n p : V}
    (hC : IsSupportedInternalSetFormulaCertificate X C U) (hp : ⟨n,p⟩ₖ ∈ C) : n ∈ U ∧ p ∈ U := by
  obtain ⟨j,hj,q,hq,heq,_hClause⟩ := hC _ hp
  obtain ⟨rfl,rfl⟩ := kpair_inj heq
  exact ⟨hj,hq⟩

theorem IsSupportedInternalSetFormulaCertificate.forget {X C U : V}
    (hC : IsSupportedInternalSetFormulaCertificate X C U) : IsInternalSetFormulaCertificate X C := by
  intro n p hp
  obtain ⟨j,_hj,q,_hq,heq,hClause⟩ := hC _ hp
  obtain ⟨rfl,rfl⟩ := kpair_inj heq
  exact hClause.forget

theorem IsSupportedInternalSetFormulaCertificate.mono_support {X C U W : V}
    (hUW : U ⊆ W) (hC : IsSupportedInternalSetFormulaCertificate X C U) :
    IsSupportedInternalSetFormulaCertificate X C W := by
  intro z hz
  obtain ⟨n,hn,p,hp,heq,hClause⟩ := hC z hz
  exact ⟨n,hUW _ hn,p,hUW _ hp,heq,hClause.mono (subset_refl C) hUW⟩

theorem boundedInternalSetFormulaWitness_mono_support {X n p C U W : V}
    (hUW : U ⊆ W) (h : V ⊧/![X,n,p,C,U] boundedInternalSetFormulaWitness) :
    V ⊧/![X,n,p,C,W] boundedInternalSetFormulaWitness := by
  obtain ⟨hC,hRoot⟩ := (eval_boundedInternalSetFormulaWitness_iff _).mp h
  exact (eval_boundedInternalSetFormulaWitness_iff _).mpr ⟨hC.mono_support hUW,hRoot⟩

theorem IsSupportedInternalSetFormulaCertificate.empty (X U : V) :
    IsSupportedInternalSetFormulaCertificate X ∅ U :=
  fun _ hz ↦ (not_mem_empty hz).elim

theorem IsSupportedInternalSetFormulaCertificate.union {X A B U W : V}
    (hA : IsSupportedInternalSetFormulaCertificate X A U)
    (hB : IsSupportedInternalSetFormulaCertificate X B W) :
    IsSupportedInternalSetFormulaCertificate X (A ∪ B) (U ∪ W) := by
  intro z hz
  rcases mem_union_iff.mp hz with hz | hz
  · obtain ⟨n,hn,p,hp,heq,hClause⟩ := hA z hz
    exact ⟨n,mem_union_iff.mpr (.inl hn),p,mem_union_iff.mpr (.inl hp),heq,
      hClause.mono (fun _ h ↦ mem_union_iff.mpr (.inl h)) (fun _ h ↦ mem_union_iff.mpr (.inl h))⟩
  · obtain ⟨n,hn,p,hp,heq,hClause⟩ := hB z hz
    exact ⟨n,mem_union_iff.mpr (.inr hn),p,mem_union_iff.mpr (.inr hp),heq,
      hClause.mono (fun _ h ↦ mem_union_iff.mpr (.inr h)) (fun _ h ↦ mem_union_iff.mpr (.inr h))⟩

theorem IsSupportedInternalSetFormulaCertificate.insert {X C U W n p : V}
    (hC : IsSupportedInternalSetFormulaCertificate X C U) (hUW : U ⊆ W)
    (hn : n ∈ W) (hp : p ∈ W)
    (hClause : internalSetFormulaClauseWithSupport X (insert ⟨n,p⟩ₖ C) n p W) :
    IsSupportedInternalSetFormulaCertificate X (insert ⟨n,p⟩ₖ C) W := by
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact ⟨n,hn,p,hp,rfl,hClause⟩
  · obtain ⟨j,hj,q,hq,heq,hBody⟩ := hC z hz
    exact ⟨j,hUW _ hj,q,hUW _ hq,heq,hBody.mono (fun _ h ↦ mem_insert.mpr (.inr h)) hUW⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- Soundness uses native Foundation through the existing local parsing
certificate theorem, not an external traversal of the purported syntax. -/
theorem boundedInternalSetFormulaWitness_sound {X n p C U : V}
    (h : V ⊧/![X,n,p,C,U] boundedInternalSetFormulaWitness) : IsInternalSetFormula X n p := by
  obtain ⟨hC,hRoot⟩ := (eval_boundedInternalSetFormulaWitness_iff _).mp h
  exact hC.forget.formula hRoot

private def HasSupportedFormulaCertificate (X n p : V) : Prop :=
  ∃ C U, IsSupportedInternalSetFormulaCertificate X C U ∧ ⟨n,p⟩ₖ ∈ C ∧
    (p ∈ cumulativeHierarchy (ω : V) →
      C ∈ cumulativeHierarchy (ω : V) ∧ U ∈ cumulativeHierarchy (ω : V))

private theorem pair_parts_hf {a b : V} (h : ⟨a,b⟩ₖ ∈ cumulativeHierarchy (ω : V)) :
    a ∈ cumulativeHierarchy (ω : V) ∧ b ∈ cumulativeHierarchy (ω : V) :=
  ⟨by simpa using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy h,
    by simpa using IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy h⟩

/-- One root is inserted into an already supported certificate. Its two
new support entries are the context and code; all child data stay supplied. -/
private theorem add_root_certificate {X C U n p : V}
    (hC : IsSupportedInternalSetFormulaCertificate X C U) (hn : n ∈ (ω : V))
    (hClause : internalSetFormulaClauseWithSupport X (insert ⟨n,p⟩ₖ C) n p (insert n (insert p U)))
    (hHF : p ∈ cumulativeHierarchy (ω : V) →
      C ∈ cumulativeHierarchy (ω : V) ∧ U ∈ cumulativeHierarchy (ω : V)) :
    HasSupportedFormulaCertificate X n p := by
  refine ⟨insert ⟨n,p⟩ₖ C,insert n (insert p U),
    hC.insert (fun _ h ↦ by simp [h]) (by simp) (by simp) hClause,by simp,?_⟩
  intro hp
  obtain ⟨hC,hU⟩ := hHF hp
  have hnHF := mem_cumulativeHierarchy_omega_of_mem_omega hn
  exact ⟨isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hnHF hp) hC,
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hnHF
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hp hU)⟩

/-- One native structural induction supplies both all-raw completeness
and HF certificates when the actual formula code is HF. -/
private theorem exists_supported_certificate {X n p : V} (hp : IsInternalSetFormula X n p) :
    HasSupportedFormulaCertificate X n p := by
  have hP : ℒₛₑₜ-relation[V] (HasSupportedFormulaCertificate (V := V) X) := by
    unfold HasSupportedFormulaCertificate
    definability
  refine hp.induction (HasSupportedFormulaCertificate X) hP ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n r t u hn hr ht hu
    let U : V := insert (2 : V) (insert r (insert t (insert u ∅)))
    apply add_root_certificate (.empty X U) hn
    · exact ⟨hn,.inl ⟨r,by simp [U],t,by simp [U],u,by simp [U],by simp [U],hr,rfl,ht,hu⟩⟩
    · intro hFormula
      have hTerms := (pair_parts_hf ((pair_parts_hf ((pair_parts_hf hFormula).2)).2)).2
      have htHF := (pair_parts_hf hTerms).1
      have huHF := (pair_parts_hf ((pair_parts_hf hTerms).2)).1
      have hrHF := mem_cumulativeHierarchy_omega_of_mem_omega
        (IsOrdinal.ω.transitive (2 : V) (ofNat_mem_ω 2) r hr)
      exact ⟨isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
        isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 2))
          (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hrHF
            (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy htHF
              (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy huHF
                isLimitOrdinal_omega.empty_mem_cumulativeHierarchy)))⟩
  · intro n r t u hn hr ht hu
    let U : V := insert (2 : V) (insert r (insert t (insert u ∅)))
    apply add_root_certificate (.empty X U) hn
    · exact ⟨hn,.inr (.inl ⟨r,by simp [U],t,by simp [U],u,by simp [U],by simp [U],hr,rfl,ht,hu⟩)⟩
    · intro hFormula
      have hTerms := (pair_parts_hf ((pair_parts_hf ((pair_parts_hf hFormula).2)).2)).2
      have htHF := (pair_parts_hf hTerms).1
      have huHF := (pair_parts_hf ((pair_parts_hf hTerms).2)).1
      have hrHF := mem_cumulativeHierarchy_omega_of_mem_omega
        (IsOrdinal.ω.transitive (2 : V) (ofNat_mem_ω 2) r hr)
      exact ⟨isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
        isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 2))
          (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hrHF
            (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy htHF
              (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy huHF
                isLimitOrdinal_omega.empty_mem_cumulativeHierarchy)))⟩
  · intro n hn
    apply add_root_certificate (.empty X ∅) hn
    · exact ⟨hn,.inr (.inr (.inl rfl))⟩
    · exact fun _ ↦ ⟨isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
        isLimitOrdinal_omega.empty_mem_cumulativeHierarchy⟩
  · intro n hn
    apply add_root_certificate (.empty X ∅) hn
    · exact ⟨hn,.inr (.inr (.inr (.inl rfl)))⟩
    · exact fun _ ↦ ⟨isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
        isLimitOrdinal_omega.empty_mem_cumulativeHierarchy⟩
  · intro n a b hA _hB ihA ihB
    obtain ⟨CA,UA,hCA,hRootA,hHFA⟩ := ihA
    obtain ⟨CB,UB,hCB,hRootB,hHFB⟩ := ihB
    have hBoundsA := hCA.root_bounds hRootA
    have hBoundsB := hCB.root_bounds hRootB
    apply add_root_certificate (hCA.union hCB) hA.context_mem_omega
    · refine ⟨hA.context_mem_omega,?_⟩
      right; right; right; right; left
      exact ⟨a,by simp [hBoundsA.2],b,by simp [hBoundsB.2],rfl,
        by simp [hRootA],by simp [hRootB]⟩
    · intro hFormula
      obtain ⟨ha,hb⟩ := pair_parts_hf (pair_parts_hf hFormula).2
      obtain ⟨hCA,hUA⟩ := hHFA ha
      obtain ⟨hCB,hUB⟩ := hHFB hb
      exact ⟨isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCA hCB,
        isLimitOrdinal_omega.union_mem_cumulativeHierarchy hUA hUB⟩
  · intro n a b hA _hB ihA ihB
    obtain ⟨CA,UA,hCA,hRootA,hHFA⟩ := ihA
    obtain ⟨CB,UB,hCB,hRootB,hHFB⟩ := ihB
    have hBoundsA := hCA.root_bounds hRootA
    have hBoundsB := hCB.root_bounds hRootB
    apply add_root_certificate (hCA.union hCB) hA.context_mem_omega
    · refine ⟨hA.context_mem_omega,?_⟩
      right; right; right; right; right; left
      exact ⟨a,by simp [hBoundsA.2],b,by simp [hBoundsB.2],rfl,
        by simp [hRootA],by simp [hRootB]⟩
    · intro hFormula
      obtain ⟨ha,hb⟩ := pair_parts_hf (pair_parts_hf hFormula).2
      obtain ⟨hCA,hUA⟩ := hHFA ha
      obtain ⟨hCB,hUB⟩ := hHFB hb
      exact ⟨isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCA hCB,
        isLimitOrdinal_omega.union_mem_cumulativeHierarchy hUA hUB⟩
  · intro n a hn _hA ihA
    obtain ⟨CA,UA,hCA,hRootA,hHFA⟩ := ihA
    have hBounds := hCA.root_bounds hRootA
    apply add_root_certificate hCA hn
    · refine ⟨hn,?_⟩
      right; right; right; right; right; right; left
      exact ⟨a,by simp [hBounds.2],by simp [hBounds.1],rfl,by simp [hRootA]⟩
    · exact fun hFormula ↦ hHFA (pair_parts_hf hFormula).2
  · intro n a hn _hA ihA
    obtain ⟨CA,UA,hCA,hRootA,hHFA⟩ := ihA
    have hBounds := hCA.root_bounds hRootA
    apply add_root_certificate hCA hn
    · refine ⟨hn,?_⟩
      right; right; right; right; right; right; right
      exact ⟨a,by simp [hBounds.2],by simp [hBounds.1],rfl,by simp [hRootA]⟩
    · exact fun hFormula ↦ hHFA (pair_parts_hf hFormula).2

/-- Completeness includes all native formulas and all native contexts.
The free-name set may be infinite and its members need not be HF. -/
theorem IsInternalSetFormula.exists_bounded_certificate {X n p : V}
    (hp : IsInternalSetFormula X n p) :
    ∃ C U, V ⊧/![X,n,p,C,U] boundedInternalSetFormulaWitness := by
  obtain ⟨C,U,hC,hRoot,_hHF⟩ := exists_supported_certificate hp
  exact ⟨C,U,(eval_boundedInternalSetFormulaWitness_iff _).mpr ⟨hC,hRoot⟩⟩

/-- Actual HF formula codes have HF parsing certificates and supports;
there is no requirement that the entire free-name set be HF. -/
theorem IsInternalSetFormula.exists_hf_bounded_certificate {X n p : V}
    (hp : IsInternalSetFormula X n p) (hpHF : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
      V ⊧/![X,n,p,C,U] boundedInternalSetFormulaWitness := by
  obtain ⟨C,U,hCert,hRoot,hHF⟩ := exists_supported_certificate hp
  obtain ⟨hC,hU⟩ := hHF hpHF
  exact ⟨C,hC,U,hU,(eval_boundedInternalSetFormulaWitness_iff _).mpr ⟨hCert,hRoot⟩⟩

theorem IsInternalSetFormula.exists_hf_bounded_certificate_of_free_codes {X n p : V}
    (hp : IsInternalSetFormula X n p) (hX : X ⊆ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
      V ⊧/![X,n,p,C,U] boundedInternalSetFormulaWitness :=
  hp.exists_hf_bounded_certificate (hp.mem_cumulativeHierarchy_omega_of_free_codes hX)

/-- In particular, the infinite open free-name set omega is permitted. -/
theorem IsInternalSetFormula.exists_hf_bounded_certificate_omega {n p : V}
    (hp : IsInternalSetFormula (ω : V) n p) :
    ∃ C ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
      V ⊧/![(ω : V),n,p,C,U] boundedInternalSetFormulaWitness :=
  hp.exists_hf_bounded_certificate_of_free_codes omega_subset_cumulativeHierarchy_omega

theorem isInternalSetFormula_iff_bounded_certificate {X n p : V} :
    IsInternalSetFormula X n p ↔ ∃ C U, V ⊧/![X,n,p,C,U] boundedInternalSetFormulaWitness :=
  ⟨IsInternalSetFormula.exists_bounded_certificate,
    fun ⟨_C,_U,h⟩ ↦ boundedInternalSetFormulaWitness_sound h⟩

theorem isInternalSetFormula_iff_hf_bounded_certificate {X n p : V}
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) :
    IsInternalSetFormula X n p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
        V ⊧/![X,n,p,C,U] boundedInternalSetFormulaWitness :=
  ⟨fun hp ↦ hp.exists_hf_bounded_certificate hpHF,
    fun ⟨_C,_hC,_U,_hU,h⟩ ↦ boundedInternalSetFormulaWitness_sound h⟩

@[simp] theorem eval_internalSetFormulaCertificateGraph_iff (e : Fin 3 → V) :
    V ⊧/e internalSetFormulaCertificateGraph ↔ IsInternalSetFormula (e 0) (e 1) (e 2) := by
  have hEval : V ⊧/e internalSetFormulaCertificateGraph ↔
      ∃ C U, V ⊧/![e 0,e 1,e 2,C,U] boundedInternalSetFormulaWitness := by
    simp [internalSetFormulaCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  exact isInternalSetFormula_iff_bounded_certificate.symm

instance internalSetFormulaCertificateGraph.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetFormula via internalSetFormulaCertificateGraph :=
  ⟨eval_internalSetFormulaCertificateGraph_iff⟩

theorem eval_internalSetFormulaCertificateGraph_iff_original (e : Fin 3 → V) :
    V ⊧/e internalSetFormulaCertificateGraph ↔ V ⊧/e IsInternalSetFormula.dfn := by simp

end LO.FirstOrder.SetTheory
