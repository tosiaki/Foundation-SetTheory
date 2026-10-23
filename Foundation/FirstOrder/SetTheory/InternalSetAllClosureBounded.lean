module

public import Foundation.FirstOrder.SetTheory.InternalSetAllClosure
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaConstructorsBounded
public import Foundation.FirstOrder.SetTheory.InternalSetHFCertifiedSupport
public import Foundation.FirstOrder.SetTheory.FiniteIterationCertificates

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A literal one-quantifier step. The fixed iteration parameter and the
local certificate slot are deliberately unused. No input grammar is assumed. -/
def boundedInternalSetAllClosureStep : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetAllGraph #0 #2

theorem boundedInternalSetAllClosureStep_membershipBounded :
    IsMembershipBounded boundedInternalSetAllClosureStep :=
  boundedInternalSetAllGraph_membershipBounded _ _

/-- Arguments y,p,k,h,K,U,c,A,B,g. The decoder certifies the initial raw
code HF, while the finite trace checks every actual native step up to k.
Its trace domain K is exactly succ k, including internally nonstandard k. -/
def boundedInternalSetAllClosureTraceWitness : Semisentence ℒₛₑₜ 10 :=
  boundedHFDecodeWitness.subst ![#1,#6,#7,#8,#9] ⋏
    (boundedFiniteIterationWitness boundedInternalSetAllClosureStep).subst
      ![#0,#1,#1,#2,#3,#4,#5]

theorem boundedInternalSetAllClosureTraceWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetAllClosureTraceWitness :=
  .and (boundedHFDecodeWitness_membershipBounded.subst _)
    ((boundedFiniteIterationWitness_membershipBounded
      boundedInternalSetAllClosureStep_membershipBounded).subst _)

/-- Arguments y,p,k,W. All seven trace/decoder auxiliaries are bounded
by the supplied common container. W need not be HF or transitive. -/
def boundedInternalSetAllClosureWitness : Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #5 (membershipBex #6
    (membershipBex #7 (membershipBex #8 (membershipBex #9
      (boundedInternalSetAllClosureTraceWitness.subst ![#7,#8,#9,#6,#5,#4,#3,#2,#1,#0])))))))

theorem boundedInternalSetAllClosureWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetAllClosureWitness :=
  .bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (boundedInternalSetAllClosureTraceWitness_membershipBounded.subst _)))))))

/-- Only the common container is existentially unbounded. The graph
retains its HF input and native-natural depth guards; it says nothing
about the old recursion default at nonnatural arguments. -/
def internalSetAllClosureCertificateGraph : Semisentence ℒₛₑₜ 3 :=
  ∃⁰ boundedInternalSetAllClosureWitness.subst ![#1,#2,#3,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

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

theorem eval_boundedInternalSetAllClosureStep_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetAllClosureStep ↔ e 0 = internalSetAll (e 2) := by
  simpa only [boundedInternalSetAllClosureStep] using
    eval_boundedInternalSetAllGraph_iff #0 #2 e Empty.elim

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedInternalSetAllClosureTraceWitness_iff (e : Fin 10 → V) :
    V ⊧/e boundedInternalSetAllClosureTraceWitness ↔
      (V ⊧/![e 1,e 6,e 7,e 8,e 9] boundedHFDecodeWitness) ∧
        V ⊧/![e 0,e 1,e 1,e 2,e 3,e 4,e 5]
          (boundedFiniteIterationWitness boundedInternalSetAllClosureStep) := by
  simp [-Defined.eval_iff,-eval_boundedHFDecodeWitness_iff,
    boundedInternalSetAllClosureTraceWitness,Matrix.constant_eq_singleton]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedInternalSetAllClosureWitness_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetAllClosureWitness ↔
      ∃ h ∈ e 3, ∃ K ∈ e 3, ∃ U ∈ e 3, ∃ c ∈ e 3,
        ∃ A ∈ e 3, ∃ B ∈ e 3, ∃ g ∈ e 3,
          V ⊧/![e 0,e 1,e 2,h,K,U,c,A,B,g] boundedInternalSetAllClosureTraceWitness := by
  simp [-Defined.eval_iff,boundedInternalSetAllClosureWitness,Matrix.constant_eq_singleton]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem boundedInternalSetAllClosureWitness_mono_support {y p k W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![y,p,k,W] boundedInternalSetAllClosureWitness) :
    V ⊧/![y,p,k,D] boundedInternalSetAllClosureWitness := by
  obtain ⟨h,hh,K,hK,U,hU,c,hc,A,hA,B,hB,g,hg,hBody⟩ :=
    (eval_boundedInternalSetAllClosureWitness_iff (V := V) ![y,p,k,W]).mp h
  exact (eval_boundedInternalSetAllClosureWitness_iff (V := V) ![y,p,k,D]).mpr
    ⟨h,hWD _ hh,K,hWD _ hK,U,hWD _ hU,c,hWD _ hc,A,hWD _ hA,
      B,hWD _ hB,g,hWD _ hg,hBody⟩

private theorem all_closure_parameter_definable (p : V) :
    ℒₛₑₜ-function₁[V] (internalSetAllClosure p : V → V) :=
  Language.DefinableFunction₂.comp (F := internalSetAllClosure)
    (Language.DefinableFunction.const p) (Language.DefinableFunction.projection 0)

variable [V ⊧ₘ* 𝗭𝗙]

/-- Native induction, rather than external iteration over a Lean natural,
gives the HF bound for every individual natural depth and every HF raw code. -/
theorem internalSetAllClosure_mem_cumulativeHierarchy_omega {p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    internalSetAllClosure p k ∈ cumulativeHierarchy (ω : V) := by
  letI hMem : ℒₛₑₜ-relation[V] (fun x y : V ↦ x ∈ y) := by definability
  have hP : ℒₛₑₜ-predicate[V]
      (fun i ↦ internalSetAllClosure p i ∈ cumulativeHierarchy (ω : V)) :=
    Language.DefinableRel.comp (P := fun x y : V ↦ x ∈ y)
      (all_closure_parameter_definable p)
      (Language.DefinableFunction.const (cumulativeHierarchy (ω : V)))
  apply naturalNumber_induction
    (P := fun i ↦ internalSetAllClosure p i ∈ cumulativeHierarchy (ω : V)) hP ?_ ?_ k hk
  · simpa only [internalSetAllClosure_zero] using hp
  · intro i hi ih
    rw [internalSetAllClosure_succ p hi]
    exact internalSetAll_mem_cumulativeHierarchy_omega ih

theorem boundedInternalSetAllClosureTraceWitness_sound {y p k h K U c A B g : V}
    (hAccept : V ⊧/![y,p,k,h,K,U,c,A,B,g] boundedInternalSetAllClosureTraceWitness) :
    p ∈ cumulativeHierarchy (ω : V) ∧ k ∈ (ω : V) ∧ y = internalSetAllClosure p k := by
  obtain ⟨hHF,hIter⟩ :=
    (eval_boundedInternalSetAllClosureTraceWitness_iff (V := V) ![y,p,k,h,K,U,c,A,B,g]).mp hAccept
  have hSound := boundedFiniteIterationWitness_sound boundedInternalSetAllClosureStep
    (fun _ x : V ↦ internalSetAll x) p
    (fun y Y x c hStep ↦
      (eval_boundedInternalSetAllClosureStep_iff (V := V) ![y,Y,x,c]).mp hStep)
    (internalSetAllClosure p) (all_closure_parameter_definable p)
    (a := p) (y := y) (k := k) (h := h) (K := K) (U := U)
    (internalSetAllClosure_zero p)
    (fun i hi ↦ internalSetAllClosure_succ p hi) hIter
  exact ⟨boundedHFDecodeWitness_output_mem_cumulativeHierarchy_omega hHF,hSound⟩

theorem boundedInternalSetAllClosureWitness_sound {y p k W : V}
    (hAccept : V ⊧/![y,p,k,W] boundedInternalSetAllClosureWitness) :
    p ∈ cumulativeHierarchy (ω : V) ∧ k ∈ (ω : V) ∧ y = internalSetAllClosure p k := by
  obtain ⟨h,_hh,K,_hK,U,_hU,c,_hc,A,_hA,B,_hB,g,_hg,hBody⟩ :=
    (eval_boundedInternalSetAllClosureWitness_iff (V := V) ![y,p,k,W]).mp hAccept
  exact boundedInternalSetAllClosureTraceWitness_sound
    (V := V) (y := y) (p := p) (k := k) (h := h) (K := K) (U := U)
    (c := c) (A := A) (B := B) (g := g) hBody

theorem exists_hf_boundedInternalSetAllClosureTraceWitness {p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    ∃ h ∈ cumulativeHierarchy (ω : V), ∃ K ∈ cumulativeHierarchy (ω : V),
      ∃ U ∈ cumulativeHierarchy (ω : V), ∃ c ∈ cumulativeHierarchy (ω : V),
        ∃ A ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
          ∃ g ∈ cumulativeHierarchy (ω : V),
            V ⊧/![internalSetAllClosure p k,p,k,h,K,U,c,A,B,g]
              boundedInternalSetAllClosureTraceWitness := by
  have hValues : ∀ i ∈ (ω : V),
      internalSetAllClosure p i ∈ cumulativeHierarchy (ω : V) :=
    fun _ hi ↦ internalSetAllClosure_mem_cumulativeHierarchy_omega hp hi
  have hSteps : ∀ i ∈ (ω : V), ∃ c ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetAllClosure p (succ i),p,internalSetAllClosure p i,c]
        boundedInternalSetAllClosureStep := by
    intro i hi
    exact ⟨∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
      (eval_boundedInternalSetAllClosureStep_iff (V := V)
        ![internalSetAllClosure p (succ i),p,internalSetAllClosure p i,(∅ : V)]).mpr
          (internalSetAllClosure_succ p hi)⟩
  obtain ⟨h,hh,K,hK,U,hU,hIter⟩ := exists_hf_boundedFiniteIterationWitness
    boundedInternalSetAllClosureStep p (internalSetAllClosure p)
    (all_closure_parameter_definable p) hValues hSteps hk
  obtain ⟨c,hc,A,hA,B,hB,g,hg,hDecode⟩ := exists_hf_boundedHFMembershipWitness hp
  refine ⟨h,hh,K,hK,U,hU,c,hc,A,hA,B,hB,g,hg,
    (eval_boundedInternalSetAllClosureTraceWitness_iff (V := V)
      ![internalSetAllClosure p k,p,k,h,K,U,c,A,B,g]).mpr ⟨hDecode,?_⟩⟩
  simpa only [internalSetAllClosure_zero] using hIter

theorem exists_hf_boundedInternalSetAllClosureWitness {p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetAllClosure p k,p,k,W] boundedInternalSetAllClosureWitness := by
  obtain ⟨h,hh,K,hK,U,hU,c,hc,A,hA,B,hB,g,hg,hAccept⟩ :=
    exists_hf_boundedInternalSetAllClosureTraceWitness hp hk
  let values : Fin 7 → V := ![h,K,U,c,A,B,g]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hh,hK,hU,hc,hA,hB,hg,fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hMem (i : Fin 7) : values i ∈ W := mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ⟨W,hW,(eval_boundedInternalSetAllClosureWitness_iff (V := V)
    ![internalSetAllClosure p k,p,k,W]).mpr
      ⟨h,hMem 0,K,hMem 1,U,hMem 2,c,hMem 3,A,hMem 4,B,hMem 5,g,hMem 6,hAccept⟩⟩

theorem internalSetAllClosure_eq_iff_hf_bounded_certificate {p k y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    y = internalSetAllClosure p k ↔ ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y,p,k,W] boundedInternalSetAllClosureWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetAllClosureWitness hp hk
  · rintro ⟨_W,_hW,hAccept⟩
    exact (boundedInternalSetAllClosureWitness_sound
      (V := V) (y := y) (p := p) (k := k) (W := _W) hAccept).2.2

@[simp] theorem eval_internalSetAllClosureCertificateGraph_iff (e : Fin 3 → V) :
    V ⊧/e internalSetAllClosureCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ (ω : V) ∧
        e 0 = internalSetAllClosure (e 1) (e 2) := by
  have hEval : V ⊧/e internalSetAllClosureCertificateGraph ↔
      ∃ W, V ⊧/![e 0,e 1,e 2,W] boundedInternalSetAllClosureWitness := by
    simp [-Defined.eval_iff,internalSetAllClosureCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  constructor
  · rintro ⟨W,hAccept⟩
    exact boundedInternalSetAllClosureWitness_sound
      (V := V) (y := e 0) (p := e 1) (k := e 2) (W := W) hAccept
  · rintro ⟨hp,hk,hy⟩
    obtain ⟨W,_hW,hAccept⟩ := exists_hf_boundedInternalSetAllClosureWitness hp hk
    exact ⟨W,hy.symm ▸ hAccept⟩

instance internalSetAllClosureCertificateGraph.defined :
    ℒₛₑₜ-relation₃[V] (fun y p k ↦ p ∈ cumulativeHierarchy (ω : V) ∧
      k ∈ (ω : V) ∧ y = internalSetAllClosure p k) via internalSetAllClosureCertificateGraph :=
  ⟨eval_internalSetAllClosureCertificateGraph_iff⟩

theorem eval_internalSetAllClosureCertificateGraph_iff_original {y p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y,p,k] internalSetAllClosureCertificateGraph ↔
      V ⊧/![y,p,k] IsInternalSetAllClosure.dfn := by
  simp [hp,IsInternalSetAllClosure]

end LO.FirstOrder.SetTheory
