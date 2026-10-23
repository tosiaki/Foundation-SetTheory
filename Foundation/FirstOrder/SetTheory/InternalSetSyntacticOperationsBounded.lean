module

public import Foundation.FirstOrder.SetTheory.InternalSetFiniteFreeActions
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaBounded
public import Foundation.FirstOrder.SetTheory.InternalSetClosedBoundRenameBounded
public import Foundation.FirstOrder.SetTheory.InternalSetFreeBounds
public import Foundation.FirstOrder.SetTheory.InternalSetSyntacticDefinitions

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The three native open-syntax actions use one finite certificate format. -/
inductive InternalSetSyntacticOperation
  | shift | free | subst

namespace InternalSetSyntacticOperation

def sourceContext : InternalSetSyntacticOperation → ℕ
  | .shift => 0
  | .free | .subst => 1

def shiftsFree : InternalSetSyntacticOperation → Bool
  | .shift | .free => true
  | .subst => false

end InternalSetSyntacticOperation

/-- Local action data, in the order K,n,Y,z,b,r,t. The extra r is used
only for the singleton bound-substitution graph in the substitution case. -/
def boundedInternalSetSyntacticOperationData (op : InternalSetSyntacticOperation) :
    Semisentence ℒₛₑₜ 7 :=
  match op with
  | .shift => boundedNumeralGraph 0 #1 ⋏
      (boundedInsertGraph #2 #0 #0 ⋏ boundedNumeralGraph 0 #4)
  | .free => boundedNumeralGraph 1 #1 ⋏
      (boundedInsertGraph #2 #0 #0 ⋏
        boundedSetCodeExprFiniteSetGraph ![.pair (.nat 0) (.pair (.nat 1) (.nat 0))] #4)
  | .subst => boundedNumeralGraph 1 #1 ⋏
      (Semiformula.rel Language.Eq.eq ![#2,#0] ⋏
        (boundedKPairGraph #5 #3 #6 ⋏
          (boundedSingletonGraph #4 #5 ⋏ boundedInternalSetTermGraph #0 #3 #6)))

theorem boundedInternalSetSyntacticOperationData_membershipBounded
    (op : InternalSetSyntacticOperation) :
    IsMembershipBounded (boundedInternalSetSyntacticOperationData op) := by
  cases op with
  | shift =>
      exact .and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedInsertGraph_membershipBounded _ _ _) (boundedNumeralGraph_membershipBounded _ _))
  | free =>
      exact .and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedInsertGraph_membershipBounded _ _ _)
          (boundedSetCodeExprFiniteSetGraph_membershipBounded _ _))
  | subst =>
      exact .and (boundedNumeralGraph_membershipBounded _ _)
        (.and (.rel _ _) (.and (boundedKPairGraph_membershipBounded _ _ _)
          (.and (boundedSingletonGraph_membershipBounded _ _) (boundedInternalSetTermGraph_membershipBounded _ _ _))))

/-- Output,term,input,common container. All twelve action/parser/seed
auxiliaries and all eight sparse-substitution auxiliaries are membership
bounded. In particular, no infinite free-name map is claimed to be HF. -/
def boundedInternalSetSyntacticOperationWitness (op : InternalSetSyntacticOperation) :
    Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #5 (membershipBex #6
    (membershipBex #7 (membershipBex #8 (membershipBex #9 (membershipBex #10
      (membershipBex #11 (membershipBex #12 (membershipBex #13 (membershipBex #14
        (boundedNaturalGraph #11 ⋏ (boundedNumeralGraph 0 #8 ⋏
          ((boundedInternalSetSyntacticOperationData op).subst ![#11,#10,#9,#8,#7,#0,#13] ⋏
            (boundedInternalSetFiniteFreeMapGraph op.shiftsFree #6 #11 #15 ⋏
              (boundedInternalSetFormulaWitness.subst ![#11,#10,#14,#2,#1] ⋏
                (boundedKPairGraph #3 #7 #6 ⋏ (boundedKPairGraph #4 #8 #3 ⋏
                  (boundedKPairGraph #5 #9 #4 ⋏
                    boundedInternalSetSubstContainerWitness.subst ![#12,#5,#14,#8,#15])))))))))))))))))))

theorem boundedInternalSetSyntacticOperationWitness_membershipBounded
    (op : InternalSetSyntacticOperation) :
    IsMembershipBounded (boundedInternalSetSyntacticOperationWitness op) :=
  .bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10
    (.bex #11 (.bex #12 (.bex #13 (.bex #14
      (.and (boundedNaturalGraph_membershipBounded _)
        (.and (boundedNumeralGraph_membershipBounded _ _)
          (.and ((boundedInternalSetSyntacticOperationData_membershipBounded op).subst _)
            (.and (boundedInternalSetFiniteFreeMapGraph_membershipBounded _ _ _ _)
              (.and (boundedInternalSetFormulaWitness_membershipBounded.subst _)
                (.and (boundedKPairGraph_membershipBounded _ _ _)
                  (.and (boundedKPairGraph_membershipBounded _ _ _)
                    (.and (boundedKPairGraph_membershipBounded _ _ _)
                      (boundedInternalSetSubstContainerWitness_membershipBounded.subst _))))))))))))))))))))

def internalSetSyntacticOperationCertificateGraph (op : InternalSetSyntacticOperation) :
    Semisentence ℒₛₑₜ 3 :=
  ∃⁰ (boundedInternalSetSyntacticOperationWitness op).subst ![#1,#2,#3,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

namespace InternalSetSyntacticOperation

noncomputable def target : InternalSetSyntacticOperation → V → V
  | .shift, K | .free, K => succ K
  | .subst, K => K

noncomputable def boundMap : InternalSetSyntacticOperation → V → V
  | .shift, _ => ∅
  | .free, _ => internalSetBoundSingletonMap (internalSetFvar (0 : V))
  | .subst, t => internalSetBoundSingletonMap t

def termCondition : InternalSetSyntacticOperation → V → V → Prop
  | .shift, _, _ | .free, _, _ => True
  | .subst, K, t => IsInternalSetTerm K (0 : V) t

end InternalSetSyntacticOperation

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

theorem eval_boundedInternalSetSyntacticOperationData_iff
    (op : InternalSetSyntacticOperation) (K n Y z b r t : V) (hz : z = ∅) :
    V ⊧/![K,n,Y,z,b,r,t] (boundedInternalSetSyntacticOperationData op) ↔
      n = (op.sourceContext : V) ∧ Y = op.target K ∧ b = op.boundMap t ∧
        op.termCondition K t ∧ (op = .subst → r = ⟨(0 : V),t⟩ₖ) := by
  cases op with
  | shift =>
      simp [boundedInternalSetSyntacticOperationData,InternalSetSyntacticOperation.sourceContext,
        InternalSetSyntacticOperation.target,InternalSetSyntacticOperation.boundMap,
        InternalSetSyntacticOperation.termCondition,eval_boundedNumeralGraph_iff,
        eval_boundedInsertGraph_iff,succ,zero_def]
  | free =>
      simp [boundedInternalSetSyntacticOperationData,InternalSetSyntacticOperation.sourceContext,
        InternalSetSyntacticOperation.target,InternalSetSyntacticOperation.boundMap,
        InternalSetSyntacticOperation.termCondition,eval_boundedNumeralGraph_iff,
        eval_boundedInsertGraph_iff,eval_boundedSetCodeExprFiniteSetGraph_iff,
        SetCodeExpr.value,internalSetBoundSingletonMap,internalSetFvar,succ,
        quoteInternalFiniteSet,Finset.univ_unique,Matrix.constant_eq_singleton]
  | subst =>
      simp [boundedInternalSetSyntacticOperationData,InternalSetSyntacticOperation.sourceContext,
        InternalSetSyntacticOperation.target,InternalSetSyntacticOperation.boundMap,
        InternalSetSyntacticOperation.termCondition,eval_boundedNumeralGraph_iff,
        eval_boundedKPairGraph_iff,eval_boundedSingletonGraph_iff,
        eval_boundedInternalSetTermGraph_iff,hz,internalSetBoundSingletonMap,zero_def,
        and_assoc,and_left_comm,and_comm]
      intro hY hn
      constructor
      · rintro ⟨hb,ht,hr⟩
        exact ⟨ht,hr,hr ▸ hb⟩
      · rintro ⟨ht,hr,hb⟩
        exact ⟨hr.symm ▸ hb,ht,hr⟩

variable [V ⊧ₘ* 𝗭𝗙]

namespace InternalSetSyntacticOperation

noncomputable def finiteValue (op : InternalSetSyntacticOperation) (K t p : V) : V :=
  internalSetSubst (op.target K) 0 (op.boundMap t)
    (internalSetFiniteFreeMap op.shiftsFree K) p

noncomputable def value : InternalSetSyntacticOperation → V → V → V
  | .shift, _, p => internalSetSyntacticShift p
  | .free, _, p => internalSetSyntacticFree p
  | .subst, t, p => internalSetSyntacticSubst t p

def guard (op : InternalSetSyntacticOperation) (t p : V) : Prop :=
  IsInternalSetFormula (ω : V) (op.sourceContext : V) p ∧ op.termCondition (ω : V) t

end InternalSetSyntacticOperation

/-- Exposing only the outer finite action data leaves the existing
parser and sparse substitution matrices intact, so evaluation is
compositional rather than an expansion of their certificate syntax. -/
theorem eval_boundedInternalSetSyntacticOperationWitness_iff
    (op : InternalSetSyntacticOperation) (y t p W : V) :
    V ⊧/![y,t,p,W] (boundedInternalSetSyntacticOperationWitness op) ↔
      ∃ K ∈ W, ∃ n ∈ W, ∃ Y ∈ W, ∃ z ∈ W, ∃ b ∈ W, ∃ f ∈ W,
        ∃ s ∈ W, ∃ v ∈ W, ∃ u ∈ W, ∃ P ∈ W, ∃ U ∈ W, ∃ r ∈ W,
          K ∈ (ω : V) ∧ z = ∅ ∧
            (V ⊧/![K,n,Y,z,b,r,t] (boundedInternalSetSyntacticOperationData op)) ∧
            (Semiformula.Evalm V ![f,K,W] Empty.elim
              (boundedInternalSetFiniteFreeMapGraph op.shiftsFree #0 #1 #2)) ∧
            (V ⊧/![K,n,p,P,U] boundedInternalSetFormulaWitness) ∧
            u = ⟨b,f⟩ₖ ∧ v = ⟨z,u⟩ₖ ∧ s = ⟨Y,v⟩ₖ ∧
              (V ⊧/![y,s,p,z,W] boundedInternalSetSubstContainerWitness) := by
  simp [-Defined.eval_iff,boundedInternalSetSyntacticOperationWitness,
    eval_boundedNaturalGraph_iff,eval_boundedNumeralGraph_iff,
    eval_boundedKPairGraph_iff,Matrix.constant_eq_singleton,
    eval_boundedInternalSetFiniteFreeMapGraph_iff,
    -eval_boundedInternalSetFormulaWitness_iff,zero_def]

theorem boundedInternalSetSyntacticOperationWitness_mono_support
    (op : InternalSetSyntacticOperation) {y t p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y,t,p,W] (boundedInternalSetSyntacticOperationWitness op)) :
    V ⊧/![y,t,p,D] (boundedInternalSetSyntacticOperationWitness op) := by
  obtain ⟨K,hK,n,hn,Y,hY,z,hz,b,hb,f,hf,s,hs,v,hv,u,hu,P,hP,U,hU,r,hr,
    hNat,hZero,hData,hMap,hParse,huEq,hvEq,hsEq,hSubst⟩ :=
      (eval_boundedInternalSetSyntacticOperationWitness_iff op _ _ _ _).mp h
  refine (eval_boundedInternalSetSyntacticOperationWitness_iff op _ _ _ _).mpr
    ⟨K,hWD _ hK,n,hWD _ hn,Y,hWD _ hY,z,hWD _ hz,b,hWD _ hb,f,hWD _ hf,
      s,hWD _ hs,v,hWD _ hv,u,hWD _ hu,P,hWD _ hP,U,hWD _ hU,r,hWD _ hr,
      hNat,hZero,hData,?_,hParse,huEq,hvEq,hsEq,?_⟩
  · exact boundedInternalSetFiniteFreeMapGraph_mono_support op.shiftsFree hWD hMap
  · obtain ⟨h,hh,A,hA,B,hB,C,hC,c,hc,E,hE,F,hF,g,hg,hBody⟩ :=
      (eval_boundedInternalSetSubstContainerWitness_iff _).mp hSubst
    exact (eval_boundedInternalSetSubstContainerWitness_iff _).mpr
      ⟨h,hWD _ hh,A,hWD _ hA,B,hWD _ hB,C,hWD _ hC,c,hWD _ hc,E,hWD _ hE,F,hWD _ hF,g,hWD _ hg,hBody⟩

namespace InternalSetSyntacticOperation

omit [V ⊧ₘ* 𝗭𝗙] in
theorem termCondition_mono (op : InternalSetSyntacticOperation) {K L t : V}
    (hKL : K ⊆ L) (ht : op.termCondition K t) : op.termCondition L t := by
  cases op with
  | shift | free => trivial
  | subst => exact ht.mono_free hKL

theorem guard_exists_finite_free_bound (op : InternalSetSyntacticOperation) {t p : V}
    (h : op.guard t p) :
    ∃ K ∈ (ω : V), IsInternalSetFormula K (op.sourceContext : V) p ∧ op.termCondition K t := by
  obtain ⟨K,hK,hp⟩ := h.1.exists_finite_free_bound
  cases op with
  | shift => exact ⟨K,hK,hp,True.intro⟩
  | free => exact ⟨K,hK,hp,True.intro⟩
  | subst =>
      obtain ⟨L,hL,ht⟩ := h.2.exists_finite_free_bound
      letI := IsOrdinal.nat hK
      letI := IsOrdinal.nat hL
      rcases IsOrdinal.subset_or_supset K L with hKL | hLK
      · exact ⟨L,hL,hp.mono_free hKL,ht⟩
      · exact ⟨K,hK,hp,ht.mono_free hLK⟩

theorem target_mem_cumulativeHierarchy_omega (op : InternalSetSyntacticOperation) {K : V}
    (hK : K ∈ (ω : V)) : op.target K ∈ cumulativeHierarchy (ω : V) := by
  cases op with
  | shift | free => exact mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hK)
  | subst => exact mem_cumulativeHierarchy_omega_of_mem_omega hK

theorem boundMap_mem_cumulativeHierarchy_omega (op : InternalSetSyntacticOperation) {K t : V}
    (hK : K ∈ (ω : V)) (ht : op.termCondition K t) :
    op.boundMap t ∈ cumulativeHierarchy (ω : V) := by
  cases op with
  | shift => exact isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  | free =>
      exact internalSetBoundSingletonMap_mem_cumulativeHierarchy_omega
        (internalSetFvar_mem_cumulativeHierarchy_omega
          (mem_cumulativeHierarchy_omega_of_mem_omega (V := V) zero_mem_ω))
  | subst =>
      exact internalSetBoundSingletonMap_mem_cumulativeHierarchy_omega
        (ht.mem_cumulativeHierarchy_omega_of_free_subset (IsOrdinal.ω.transitive K hK))

end InternalSetSyntacticOperation

theorem boundedInternalSetSyntacticOperationWitness_sound_finite
    (op : InternalSetSyntacticOperation) {y t p W : V}
    (h : V ⊧/![y,t,p,W] (boundedInternalSetSyntacticOperationWitness op)) :
    ∃ K ∈ (ω : V), IsInternalSetFormula K (op.sourceContext : V) p ∧
      op.termCondition K t ∧ y = op.finiteValue K t p := by
  obtain ⟨K,_hK,n,_hn,Y,_hY,z,_hz,b,_hb,f,_hf,s,_hs,v,_hv,u,_hu,P,_hP,U,_hU,r,_hr,
    hNat,hZero,hData,hMap,hParse,huEq,hvEq,hsEq,hSubst⟩ :=
      (eval_boundedInternalSetSyntacticOperationWitness_iff op _ _ _ _).mp h
  obtain ⟨hn,hY,hb,ht,_hr⟩ := (eval_boundedInternalSetSyntacticOperationData_iff op _ _ _ _ _ _ _ hZero).mp hData
  have hf := (eval_boundedInternalSetFiniteFreeMapGraph_iff op.shiftsFree #0 #1 #2 _ Empty.elim).mp hMap
  have hfEq : f = internalSetFiniteFreeMap op.shiftsFree K := hf.1
  have hp := boundedInternalSetFormulaWitness_sound hParse
  obtain ⟨h,_hh,A,_hA,B,_hB,C,_hC,c,_hc,D,_hD,E,_hE,g,_hg,hBody⟩ :=
    (eval_boundedInternalSetSubstContainerWitness_iff _).mp hSubst
  have hResult := boundedInternalSetSubstWitness_sound hBody
  have hy : y = internalSetSubstPackedAt s z p := hResult.2.2.2
  refine ⟨K,hNat,hn ▸ hp,ht,?_⟩
  simpa only [InternalSetSyntacticOperation.finiteValue,internalSetSubst,internalSetSubstAt,
    hsEq,hvEq,huEq,hY,hb,hZero,hfEq,zero_def] using hy

/-- Completeness uses native finite free bounds and native HF witnesses;
the fixed external vector below merely packs the finitely many auxiliary
objects, not the internally finite syntax or natural-number indices. -/
theorem exists_hf_boundedInternalSetSyntacticOperationWitness_finite
    (op : InternalSetSyntacticOperation) {K t p : V} (hK : K ∈ (ω : V))
    (hp : IsInternalSetFormula K (op.sourceContext : V) p) (ht : op.termCondition K t) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![op.finiteValue K t p,t,p,W] (boundedInternalSetSyntacticOperationWitness op) := by
  let n : V := (op.sourceContext : V)
  let Y : V := op.target K
  let z : V := ∅
  let b : V := op.boundMap t
  let f : V := internalSetFiniteFreeMap op.shiftsFree K
  let u : V := ⟨b,f⟩ₖ
  let v : V := ⟨z,u⟩ₖ
  let s : V := ⟨Y,v⟩ₖ
  let r : V := match op with | .subst => ⟨(0 : V),t⟩ₖ | _ => ∅
  have hZero : z ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  have hKHF := mem_cumulativeHierarchy_omega_of_mem_omega hK
  have hn : n ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω op.sourceContext)
  have hY : Y ∈ cumulativeHierarchy (ω : V) := op.target_mem_cumulativeHierarchy_omega hK
  have hb : b ∈ cumulativeHierarchy (ω : V) := op.boundMap_mem_cumulativeHierarchy_omega hK ht
  have hf : f ∈ cumulativeHierarchy (ω : V) :=
    internalSetFiniteFreeMap_mem_cumulativeHierarchy_omega op.shiftsFree hK
  have hu : u ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hb hf
  have hv : v ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hZero hu
  have hs : s ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hY hv
  have hr : r ∈ cumulativeHierarchy (ω : V) := by
    cases op with
    | shift | free => exact hZero
    | subst =>
        exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
          (ht.mem_cumulativeHierarchy_omega_of_free_subset (IsOrdinal.ω.transitive K hK))
  have hpHF := hp.mem_cumulativeHierarchy_omega_of_free_subset (IsOrdinal.ω.transitive K hK)
  obtain ⟨P,hP,U,hU,hParse⟩ := hp.exists_hf_bounded_certificate hpHF
  obtain ⟨C0,hC0,hMap⟩ := exists_hf_boundedInternalSetFiniteFreeMapGraph op.shiftsFree hK
  obtain ⟨h,hh,A,hA,B,hB,C,hC,c,hc,D,hD,E,hE,g,hg,hSubst⟩ :=
    exists_hf_boundedInternalSetSubstWitness hs hpHF zero_mem_ω
  let values : Fin 20 → V := ![K,n,Y,z,b,f,s,v,u,P,U,r,h,A,B,C,c,D,E,g]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hKHF,hn,hY,hZero,hb,hf,hs,hv,hu,hP,hU,hr,hh,hA,hB,hC,hc,hD,hE,hg,fun i ↦ Fin.elim0 i⟩
  let Q := quoteInternalFiniteSet values Finset.univ
  have hQ : Q ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  let W : V := Q ∪ C0
  have hW : W ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.union_mem_cumulativeHierarchy hQ hC0
  have hMem (i : Fin 20) : values i ∈ W :=
    mem_union_iff.mpr (.inl (mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  refine ⟨W,hW,(eval_boundedInternalSetSyntacticOperationWitness_iff op _ _ _ _).mpr ?_⟩
  refine ⟨K,hMem 0,n,hMem 1,Y,hMem 2,z,hMem 3,b,hMem 4,f,hMem 5,
    s,hMem 6,v,hMem 7,u,hMem 8,P,hMem 9,U,hMem 10,r,hMem 11,hK,rfl,?_,?_,hParse,rfl,rfl,rfl,?_⟩
  · apply (eval_boundedInternalSetSyntacticOperationData_iff op _ _ _ _ _ _ _ rfl).mpr
    refine ⟨rfl,rfl,rfl,ht,?_⟩
    cases op <;> simp [r]
  · exact boundedInternalSetFiniteFreeMapGraph_mono_support op.shiftsFree
      (fun x hx ↦ mem_union_iff.mpr (.inr hx)) hMap
  · apply (eval_boundedInternalSetSubstContainerWitness_iff _).mpr
    refine ⟨h,hMem 12,A,hMem 13,B,hMem 14,C,hMem 15,c,hMem 16,D,hMem 17,E,hMem 18,g,hMem 19,?_⟩
    simpa only [InternalSetSyntacticOperation.finiteValue,internalSetSubst,internalSetSubstAt,
      s,v,u,Y,z,b,f,zero_def] using hSubst

namespace InternalSetSyntacticOperation

theorem finiteValue_eq (op : InternalSetSyntacticOperation) {K t p : V}
    (hK : K ∈ (ω : V)) (hp : IsInternalSetFormula K (op.sourceContext : V) p)
    (ht : op.termCondition K t) : op.finiteValue K t p = op.value t p := by
  cases op with
  | shift =>
      change internalSetFiniteSyntacticShift K p = internalSetSyntacticShift p
      exact internalSetFiniteSyntacticShift_eq hK hp
  | free =>
      change internalSetFiniteSyntacticFree K p = internalSetSyntacticFree p
      exact internalSetFiniteSyntacticFree_eq hK hp
  | subst =>
      change internalSetFiniteSyntacticSubst K t p = internalSetSyntacticSubst t p
      exact internalSetFiniteSyntacticSubst_eq hK hp ht

end InternalSetSyntacticOperation

theorem boundedInternalSetSyntacticOperationWitness_sound
    (op : InternalSetSyntacticOperation) {y t p W : V}
    (h : V ⊧/![y,t,p,W] (boundedInternalSetSyntacticOperationWitness op)) :
    op.guard t p ∧ y = op.value t p := by
  obtain ⟨K,hK,hp,ht,hy⟩ := boundedInternalSetSyntacticOperationWitness_sound_finite op h
  have hKω : K ⊆ (ω : V) := IsOrdinal.ω.transitive K hK
  exact ⟨⟨hp.mono_free hKω,op.termCondition_mono hKω ht⟩,
    hy.trans (op.finiteValue_eq hK hp ht)⟩

theorem exists_hf_boundedInternalSetSyntacticOperationWitness
    (op : InternalSetSyntacticOperation) {t p : V} (h : op.guard t p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![op.value t p,t,p,W] (boundedInternalSetSyntacticOperationWitness op) := by
  obtain ⟨K,hK,hp,ht⟩ := op.guard_exists_finite_free_bound h
  obtain ⟨W,hW,hAccept⟩ := exists_hf_boundedInternalSetSyntacticOperationWitness_finite op hK hp ht
  exact ⟨W,hW,op.finiteValue_eq hK hp ht ▸ hAccept⟩

@[simp] theorem eval_internalSetSyntacticOperationCertificateGraph_iff
    (op : InternalSetSyntacticOperation) (e : Fin 3 → V) :
    V ⊧/e (internalSetSyntacticOperationCertificateGraph op) ↔
      op.guard (e 1) (e 2) ∧ e 0 = op.value (e 1) (e 2) := by
  have hEval : V ⊧/e (internalSetSyntacticOperationCertificateGraph op) ↔
      ∃ W, V ⊧/![e 0,e 1,e 2,W] (boundedInternalSetSyntacticOperationWitness op) := by
    simp [internalSetSyntacticOperationCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  constructor
  · rintro ⟨W,hAccept⟩
    exact boundedInternalSetSyntacticOperationWitness_sound op hAccept
  · rintro ⟨hGuard,hy⟩
    obtain ⟨W,_hW,hAccept⟩ := exists_hf_boundedInternalSetSyntacticOperationWitness op hGuard
    exact ⟨W,hy.symm ▸ hAccept⟩

instance internalSetSyntacticOperationCertificateGraph.defined (op : InternalSetSyntacticOperation) :
    ℒₛₑₜ-relation₃[V] (fun y t p ↦ op.guard t p ∧ y = op.value t p)
      via internalSetSyntacticOperationCertificateGraph op :=
  ⟨eval_internalSetSyntacticOperationCertificateGraph_iff op⟩

/-- Public zero-bound-context shift matrix, in the order y,p,W. -/
def boundedInternalSetSyntacticShiftWitness : Semisentence ℒₛₑₜ 3 :=
  (boundedInternalSetSyntacticOperationWitness .shift).subst ![#0,#1,#1,#2]

/-- Public one-bound-variable opening matrix, in the order y,p,W. -/
def boundedInternalSetSyntacticFreeWitness : Semisentence ℒₛₑₜ 3 :=
  (boundedInternalSetSyntacticOperationWitness .free).subst ![#0,#1,#1,#2]

/-- Public one-bound-variable substitution matrix, in the order y,t,p,W. -/
def boundedInternalSetSyntacticSubstWitness : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetSyntacticOperationWitness .subst

theorem boundedInternalSetSyntacticShiftWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSyntacticShiftWitness :=
  (boundedInternalSetSyntacticOperationWitness_membershipBounded .shift).subst _

theorem boundedInternalSetSyntacticFreeWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSyntacticFreeWitness :=
  (boundedInternalSetSyntacticOperationWitness_membershipBounded .free).subst _

theorem boundedInternalSetSyntacticSubstWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSyntacticSubstWitness :=
  boundedInternalSetSyntacticOperationWitness_membershipBounded .subst

def internalSetSyntacticShiftCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ boundedInternalSetSyntacticShiftWitness.subst ![#1,#2,#0]

def internalSetSyntacticFreeCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ boundedInternalSetSyntacticFreeWitness.subst ![#1,#2,#0]

def internalSetSyntacticSubstCertificateGraph : Semisentence ℒₛₑₜ 3 :=
  internalSetSyntacticOperationCertificateGraph .subst

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem eval_boundedInternalSetSyntacticShiftWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetSyntacticShiftWitness ↔
      V ⊧/![e 0,e 1,e 1,e 2] (boundedInternalSetSyntacticOperationWitness .shift) := by
  simp [boundedInternalSetSyntacticShiftWitness,Matrix.constant_eq_singleton]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem eval_boundedInternalSetSyntacticFreeWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetSyntacticFreeWitness ↔
      V ⊧/![e 0,e 1,e 1,e 2] (boundedInternalSetSyntacticOperationWitness .free) := by
  simp [boundedInternalSetSyntacticFreeWitness,Matrix.constant_eq_singleton]

@[simp] theorem eval_internalSetSyntacticShiftCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetSyntacticShiftCertificateGraph ↔
      IsInternalSetFormula (ω : V) (0 : V) (e 1) ∧ e 0 = internalSetSyntacticShift (e 1) := by
  have h := eval_internalSetSyntacticOperationCertificateGraph_iff .shift ![e 0,e 1,e 1]
  simpa [internalSetSyntacticShiftCertificateGraph,internalSetSyntacticOperationCertificateGraph,
    boundedInternalSetSyntacticShiftWitness,
    InternalSetSyntacticOperation.guard,InternalSetSyntacticOperation.sourceContext,
    InternalSetSyntacticOperation.termCondition,InternalSetSyntacticOperation.value,
    Matrix.constant_eq_singleton] using h

@[simp] theorem eval_internalSetSyntacticFreeCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetSyntacticFreeCertificateGraph ↔
      IsInternalSetFormula (ω : V) (1 : V) (e 1) ∧ e 0 = internalSetSyntacticFree (e 1) := by
  have h := eval_internalSetSyntacticOperationCertificateGraph_iff .free ![e 0,e 1,e 1]
  simpa [internalSetSyntacticFreeCertificateGraph,internalSetSyntacticOperationCertificateGraph,
    boundedInternalSetSyntacticFreeWitness,
    InternalSetSyntacticOperation.guard,InternalSetSyntacticOperation.sourceContext,
    InternalSetSyntacticOperation.termCondition,InternalSetSyntacticOperation.value,
    Matrix.constant_eq_singleton] using h

@[simp] theorem eval_internalSetSyntacticSubstCertificateGraph_iff (e : Fin 3 → V) :
    V ⊧/e internalSetSyntacticSubstCertificateGraph ↔
      (IsInternalSetFormula (ω : V) (1 : V) (e 2) ∧ IsInternalSetTerm (ω : V) (0 : V) (e 1)) ∧
        e 0 = internalSetSyntacticSubst (e 1) (e 2) := by
  simp [internalSetSyntacticSubstCertificateGraph,InternalSetSyntacticOperation.guard,
    InternalSetSyntacticOperation.sourceContext,InternalSetSyntacticOperation.termCondition,
    InternalSetSyntacticOperation.value]

theorem eval_internalSetSyntacticShiftCertificateGraph_iff_original {y p : V}
    (hp : IsInternalSetFormula (ω : V) (0 : V) p) :
    V ⊧/![y,p] internalSetSyntacticShiftCertificateGraph ↔
      V ⊧/![y,p] internalSetSyntacticShift.dfn := by simp [hp]

theorem eval_internalSetSyntacticFreeCertificateGraph_iff_original {y p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    V ⊧/![y,p] internalSetSyntacticFreeCertificateGraph ↔
      V ⊧/![y,p] internalSetSyntacticFree.dfn := by simp [hp]

theorem eval_internalSetSyntacticSubstCertificateGraph_iff_original {y t p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    V ⊧/![y,t,p] internalSetSyntacticSubstCertificateGraph ↔
      V ⊧/![y,t,p] internalSetSyntacticSubst.dfn := by simp [hp,ht]

instance internalSetSyntacticShiftCertificateGraph.defined :
    ℒₛₑₜ-relation[V] (fun y p ↦ IsInternalSetFormula (ω : V) (0 : V) p ∧
      y = internalSetSyntacticShift p) via internalSetSyntacticShiftCertificateGraph :=
  ⟨eval_internalSetSyntacticShiftCertificateGraph_iff⟩

instance internalSetSyntacticFreeCertificateGraph.defined :
    ℒₛₑₜ-relation[V] (fun y p ↦ IsInternalSetFormula (ω : V) (1 : V) p ∧
      y = internalSetSyntacticFree p) via internalSetSyntacticFreeCertificateGraph :=
  ⟨eval_internalSetSyntacticFreeCertificateGraph_iff⟩

instance internalSetSyntacticSubstCertificateGraph.defined :
    ℒₛₑₜ-relation₃[V] (fun y t p ↦
      (IsInternalSetFormula (ω : V) (1 : V) p ∧ IsInternalSetTerm (ω : V) (0 : V) t) ∧
        y = internalSetSyntacticSubst t p) via internalSetSyntacticSubstCertificateGraph :=
  ⟨eval_internalSetSyntacticSubstCertificateGraph_iff⟩

theorem boundedInternalSetSyntacticShiftWitness_sound {y p W : V}
    (h : V ⊧/![y,p,W] boundedInternalSetSyntacticShiftWitness) :
    IsInternalSetFormula (ω : V) (0 : V) p ∧ y = internalSetSyntacticShift p := by
  have hResult := boundedInternalSetSyntacticOperationWitness_sound .shift
    ((eval_boundedInternalSetSyntacticShiftWitness_iff _).mp h)
  exact ⟨hResult.1.1,hResult.2⟩

theorem boundedInternalSetSyntacticFreeWitness_sound {y p W : V}
    (h : V ⊧/![y,p,W] boundedInternalSetSyntacticFreeWitness) :
    IsInternalSetFormula (ω : V) (1 : V) p ∧ y = internalSetSyntacticFree p := by
  have hResult := boundedInternalSetSyntacticOperationWitness_sound .free
    ((eval_boundedInternalSetSyntacticFreeWitness_iff _).mp h)
  exact ⟨hResult.1.1,hResult.2⟩

theorem boundedInternalSetSyntacticSubstWitness_sound {y t p W : V}
    (h : V ⊧/![y,t,p,W] boundedInternalSetSyntacticSubstWitness) :
    (IsInternalSetFormula (ω : V) (1 : V) p ∧ IsInternalSetTerm (ω : V) (0 : V) t) ∧
      y = internalSetSyntacticSubst t p :=
  boundedInternalSetSyntacticOperationWitness_sound .subst h

theorem exists_hf_boundedInternalSetSyntacticShiftWitness {p : V}
    (hp : IsInternalSetFormula (ω : V) (0 : V) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSyntacticShift p,p,W] boundedInternalSetSyntacticShiftWitness := by
  obtain ⟨W,hW,hAccept⟩ := exists_hf_boundedInternalSetSyntacticOperationWitness
    .shift (t := p) ⟨hp,True.intro⟩
  exact ⟨W,hW,(eval_boundedInternalSetSyntacticShiftWitness_iff _).mpr hAccept⟩

theorem exists_hf_boundedInternalSetSyntacticFreeWitness {p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSyntacticFree p,p,W] boundedInternalSetSyntacticFreeWitness := by
  obtain ⟨W,hW,hAccept⟩ := exists_hf_boundedInternalSetSyntacticOperationWitness
    .free (t := p) ⟨hp,True.intro⟩
  exact ⟨W,hW,(eval_boundedInternalSetSyntacticFreeWitness_iff _).mpr hAccept⟩

theorem exists_hf_boundedInternalSetSyntacticSubstWitness {t p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSyntacticSubst t p,t,p,W] boundedInternalSetSyntacticSubstWitness :=
  exists_hf_boundedInternalSetSyntacticOperationWitness .subst ⟨hp,ht⟩

end LO.FirstOrder.SetTheory
