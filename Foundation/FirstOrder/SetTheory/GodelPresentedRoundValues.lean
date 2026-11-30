module

public import Foundation.FirstOrder.SetTheory.InternalGodelIndependentEqualityRelation
public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionDepth

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Ambient denotation of a raw presentation. This function is used to
state correctness, not as a parameter of the local comparison. -/
noncomputable def godelPresentationValue (A p : V) : V :=
  internalGodelEval
    (internalGodelInputAssignment A (kpair.π₁ (kpair.π₁ p)) (kpair.π₂ p))
    (kpair.π₂ (kpair.π₁ p))

instance godelPresentationValue.definable : ℒₛₑₜ-function₂[V] godelPresentationValue := by
  unfold godelPresentationValue
  definability

@[simp] theorem godelPresentationValue_code (A n c v : V) :
    godelPresentationValue A (internalGodelPresentationCode n c v) =
      internalGodelEval (internalGodelInputAssignment A n v) c := by
  simp only [godelPresentationValue,internalGodelPresentationCode,internalGodelSubsetQuery,
    kpair.π₁_kpair,kpair.π₂_kpair]

/-- Full output is unique on the guarded native presentation pool. -/
theorem isInternalGodelPresentationOf_iff_value {A p x : V}
    (hp : p ∈ internalGodelPresentationPool A) :
    IsInternalGodelPresentationOf A p x ↔ x = godelPresentationValue A p := by
  obtain ⟨_,n,c,v,rfl,hc,hv,_⟩ := mem_internalGodelPresentationPool_iff.mp hp
  simp only [isInternalGodelPresentationOf_code_iff,godelPresentationValue_code,hc,hv,true_and]

/-- Equality in the collected relation is equality of the full
denotations, not equality of syntax or of traces in the input carrier. -/
theorem kpair_mem_internalGodelIndependentEqualityQueries_iff_value {A p q : V}
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A) :
    (⟨p,q⟩ₖ : V) ∈ internalGodelIndependentEqualityQueries A ↔
      godelPresentationValue A p = godelPresentationValue A q := by
  obtain ⟨_,n,c,v,rfl,hc,hv,_⟩ := mem_internalGodelPresentationPool_iff.mp hp
  obtain ⟨_,m,d,w,rfl,hd,hw,_⟩ := mem_internalGodelPresentationPool_iff.mp hq
  simp only [internalGodelIndependentEqualityQuery_mem_iff,
    godelPresentationValue_code,hc,hv,hd,hw,true_and]

/-- Depth is a bound on this actual code, not an existential assertion
that its output has some shallow presentation. -/
def IsGodelRoundPresentation (A k p : V) : Prop :=
  p ∈ internalGodelPresentationPool A ∧
    internalGodelExpressionDepth (kpair.π₂ (kpair.π₁ p)) ⊆ k

instance IsGodelRoundPresentation.definable : ℒₛₑₜ-relation₃[V] IsGodelRoundPresentation := by
  unfold IsGodelRoundPresentation
  definability

theorem isGodelRoundPresentation_code_iff {A k n c v : V} :
    IsGodelRoundPresentation A k (internalGodelPresentationCode n c v) ↔
      IsInternalGodelExpression (succ n) c ∧ IsInternalAssignment A n v ∧
        internalGodelExpressionDepth c ⊆ k := by
  have hRead : kpair.π₂ (kpair.π₁ (internalGodelPresentationCode n c v)) = c := by
    simp only [internalGodelPresentationCode,internalGodelSubsetQuery,kpair.π₁_kpair,kpair.π₂_kpair]
  rw [IsGodelRoundPresentation,mem_internalGodelPresentationPool_iff,hRead]
  constructor
  · rintro ⟨⟨_,hx⟩,hk⟩
    obtain ⟨hc,hv,_⟩ := isInternalGodelPresentationOf_code_iff.mp hx
    exact ⟨hc,hv,hk⟩
  · rintro ⟨hc,hv,hk⟩
    exact ⟨⟨_,isInternalGodelPresentationOf_code_iff.mpr ⟨hc,hv,rfl⟩⟩,hk⟩

theorem IsGodelRoundPresentation.value_mem_closureStage {A k p : V}
    (hp : IsGodelRoundPresentation A k p) (hk : k ∈ (ω : V)) :
    godelPresentationValue A p ∈ godelClosureStage (A ∪ ({A} : V)) k := by
  obtain ⟨_,n,c,v,rfl,_hc,_hv,_⟩ := mem_internalGodelPresentationPool_iff.mp hp.1
  obtain ⟨hc,hv,hDepth⟩ := isGodelRoundPresentation_code_iff.mp hp
  exact (mem_godelClosureStage_iff_internalGodelDepthPresentation hk).mpr
    ⟨n,c,v,hc,hv,hDepth,godelPresentationValue_code A n c v⟩

/-- Every old round value is denoted by an actual typed code of bounded
depth. This supplies representations, not an injection of old values. -/
theorem exists_godelRoundPresentation_iff {A k x : V} (hk : k ∈ (ω : V)) :
    (∃ p, IsGodelRoundPresentation A k p ∧ godelPresentationValue A p = x) ↔
      x ∈ godelClosureStage (A ∪ ({A} : V)) k := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp.value_mem_closureStage hk
  · intro hx
    obtain ⟨n,c,v,hc,hv,hDepth,hxEq⟩ :=
      (mem_godelClosureStage_iff_internalGodelDepthPresentation hk).mp hx
    exact ⟨internalGodelPresentationCode n c v,
      isGodelRoundPresentation_code_iff.mpr ⟨hc,hv,hDepth⟩,
      (godelPresentationValue_code A n c v).trans hxEq.symm⟩

/-- The two arguments of any original operation code have bounded-depth
presentations in one shared context. Amalgamation does not move either
full output or increase either presentation's depth. -/
theorem exists_shared_godelRoundPresentations {A k x y : V}
    (hk : k ∈ (ω : V)) (hx : x ∈ godelClosureStage (A ∪ ({A} : V)) k)
    (hy : y ∈ godelClosureStage (A ∪ ({A} : V)) k) :
    ∃ n c d v : V, IsGodelRoundPresentation A k (internalGodelPresentationCode n c v) ∧
      IsGodelRoundPresentation A k (internalGodelPresentationCode n d v) ∧
      godelPresentationValue A (internalGodelPresentationCode n c v) = x ∧
      godelPresentationValue A (internalGodelPresentationCode n d v) = y := by
  obtain ⟨n,c,v,hc,hv,hC,hxEq⟩ := (mem_godelClosureStage_iff_internalGodelDepthPresentation hk).mp hx
  obtain ⟨m,d,w,hd,hw,hD,hyEq⟩ := (mem_godelClosureStage_iff_internalGodelDepthPresentation hk).mp hy
  obtain ⟨j,u,ρ,χ,hu,hρ,hχ,hρEq,hχEq⟩ := hv.amalgamate_godelInputs hw
  refine ⟨j,internalGodelReindex ρ c,internalGodelReindex χ d,u,?_,?_,?_,?_⟩
  · exact isGodelRoundPresentation_code_iff.mpr
      ⟨hc.reindex (ω_succ_closed hu.1) hρ,hu,by rwa [internalGodelExpressionDepth_reindex hc]⟩
  · exact isGodelRoundPresentation_code_iff.mpr
      ⟨hd.reindex (ω_succ_closed hu.1) hχ,hu,by rwa [internalGodelExpressionDepth_reindex hd]⟩
  · rw [godelPresentationValue_code,hc.eval_reindex (fun i hi ↦ (hρEq i hi).symm),← hxEq]
  · rw [godelPresentationValue_code,hd.eval_reindex (fun i hi ↦ (hχEq i hi).symm),← hyEq]

end LO.FirstOrder.SetTheory
