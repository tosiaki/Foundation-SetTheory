module

public import Foundation.FirstOrder.SetTheory.GodelPresentedRoundValues
public import Foundation.FirstOrder.SetTheory.InternalGodelPresentationConstructorLocal
public import Foundation.FirstOrder.SetTheory.OrderedImagePresentationLift
public import Foundation.FirstOrder.SetTheory.GodelOrderingRoundComparison
public import Foundation.FirstOrder.SetTheory.GodelOrderingLeastCode

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A proposed primitive code has slots label, first argument
presentation, second argument presentation, and result presentation.
Both arguments are retained even for unary evaluation. -/
def IsGodelPresentedPrimitiveCode (A k : V) (c : Fin 4 → V) : Prop :=
  IsGodelRoundPresentation A k (c 1) ∧ IsGodelRoundPresentation A k (c 2) ∧
    IsGodelPresentationPrimitiveOperation (c 0) (c 1) (c 2) (c 3)

/-- Interpret a presented primitive code as the original
`((label,second argument),first argument)` code. -/
noncomputable def godelPresentedPrimitiveCodeValue (A : V) (c : Fin 4 → V) : V :=
  ⟨⟨c 0,godelPresentationValue A (c 2)⟩ₖ,godelPresentationValue A (c 1)⟩ₖ

/-- The supplied previous-round comparison T compares the actual
denotations of all pairs of presentations of depth at most k. No
comparison among duplicate syntax codes is required. -/
def IsGodelRoundOrderPullback (A k T R : V) : Prop :=
  ∀ p, IsGodelRoundPresentation A k p → ∀ q, IsGodelRoundPresentation A k q →
    ((⟨p,q⟩ₖ : V) ∈ T ↔ (⟨godelPresentationValue A p,godelPresentationValue A q⟩ₖ : V) ∈ R)

/-- Original argument-first comparison on representatives: first
argument, second argument, then operation label. The tie tests use the
whole full-output equality relation, not raw syntax equality. -/
def godelPresentedPrimitiveCodeLt (A T : V) (c d : Fin 4 → V) : Prop :=
  (⟨c 1,d 1⟩ₖ : V) ∈ T ∨
    ((⟨c 1,d 1⟩ₖ : V) ∈ internalGodelIndependentEqualityQueries A ∧
      ((⟨c 2,d 2⟩ₖ : V) ∈ T ∨
        ((⟨c 2,d 2⟩ₖ : V) ∈ internalGodelIndependentEqualityQueries A ∧
          (⟨c 0,d 0⟩ₖ : V) ∈ (godelOrderingLabelOrder : V))))

theorem IsGodelPresentedPrimitiveCode.label_mem {A k : V} {c : Fin 4 → V}
    (hc : IsGodelPresentedPrimitiveCode A k c) : c 0 ∈ (godelOrderingLabelDomain : V) := by
  obtain ⟨_,_,_,_,_,_,hL,_⟩ := hc.2.2
  exact hL

theorem IsGodelPresentedPrimitiveCode.value_mem_codeDomain {A k : V} {c : Fin 4 → V}
    (hk : k ∈ (ω : V)) (hc : IsGodelPresentedPrimitiveCode A k c) :
    godelPresentedPrimitiveCodeValue A c ∈ godelOrderingCodeDomain (godelClosureStage (A ∪ {A}) k) :=
  godelOrderingCodeDomain_code_iff.mpr
    ⟨hc.label_mem,hc.2.1.value_mem_closureStage hk,hc.1.value_mem_closureStage hk⟩

/-- Every original operation code lifts to a guarded presentation code.
The two arguments are amalgamated into one common parameter graph
without changing their outputs or depth bounds. -/
theorem exists_godelPresentedPrimitiveCode_of_mem_codeDomain {A k z : V}
    (hk : k ∈ (ω : V)) (hz : z ∈ godelOrderingCodeDomain (godelClosureStage (A ∪ {A}) k)) :
    ∃ c : Fin 4 → V, IsGodelPresentedPrimitiveCode A k c ∧
      godelPresentedPrimitiveCodeValue A c = z := by
  obtain ⟨p,hp,x,hx,rfl⟩ := mem_prod_iff.mp hz
  obtain ⟨l,hl,y,hy,rfl⟩ := mem_prod_iff.mp hp
  obtain ⟨n,a,b,v,hA,hB,hxEq,hyEq⟩ := exists_shared_godelRoundPresentations hk hx hy
  let c : Fin 4 → V := ![l,internalGodelPresentationCode n a v,internalGodelPresentationCode n b v,
    internalGodelPresentationCode n (godelPresentationPrimitiveExpression l a b) v]
  refine ⟨c,⟨hA,hB,⟨n,a,b,v,rfl,rfl,hl,rfl⟩⟩,?_⟩
  change (⟨⟨l,godelPresentationValue A (internalGodelPresentationCode n b v)⟩ₖ,
    godelPresentationValue A (internalGodelPresentationCode n a v)⟩ₖ : V) = ⟨⟨l,y⟩ₖ,x⟩ₖ
  rw [hxEq,hyEq]

/-- Syntax construction gives the full original output, with no
requirement that the result be in the seed or local carrier. -/
theorem IsGodelPresentedPrimitiveCode.result_mem_pool_and_value {A k : V} {c : Fin 4 → V}
    (hc : IsGodelPresentedPrimitiveCode A k c) :
    c 3 ∈ internalGodelPresentationPool A ∧
      godelPresentationValue A (c 3) = godelOrderingCodeValue (godelPresentedPrimitiveCodeValue A c) := by
  obtain ⟨n,a,b,v,ha,hb,hl,ht⟩ := hc.2.2
  refine ⟨hc.2.2.output_mem_pool hc.1.1 hc.2.1.1,?_⟩
  rw [ht,godelPresentationValue_code]
  unfold godelPresentedPrimitiveCodeValue godelOrderingCodeValue
  simp only [kpair.π₁_kpair,kpair.π₂_kpair,ha,hb,godelPresentationValue_code,
    eval_godelPresentationPrimitiveExpression]

theorem isInternalGodelPresentationOf_result_iff_codeEvaluation {A k y : V} {c : Fin 4 → V}
    (hk : k ∈ (ω : V)) (hc : IsGodelPresentedPrimitiveCode A k c) :
    IsInternalGodelPresentationOf A (c 3) y ↔
      (⟨godelPresentedPrimitiveCodeValue A c,y⟩ₖ : V) ∈
        godelOrderingEvaluation (godelClosureStage (A ∪ {A}) k) := by
  obtain ⟨hPool,hValue⟩ := hc.result_mem_pool_and_value
  rw [isInternalGodelPresentationOf_iff_value hPool,hValue,kpair_mem_godelOrderingEvaluation]
  exact ⟨fun h ↦ ⟨hc.value_mem_codeDomain hk,h⟩,And.right⟩

theorem godelPresentedPrimitiveCodeLt_iff_codeOrder {A k T R : V} {c d : Fin 4 → V}
    (hk : k ∈ (ω : V)) (hT : IsGodelRoundOrderPullback A k T R)
    (hc : IsGodelPresentedPrimitiveCode A k c) (hd : IsGodelPresentedPrimitiveCode A k d) :
    godelPresentedPrimitiveCodeLt A T c d ↔
      (⟨godelPresentedPrimitiveCodeValue A c,godelPresentedPrimitiveCodeValue A d⟩ₖ : V) ∈
        godelOrderingCodeOrder R (godelClosureStage (A ∪ {A}) k) := by
  unfold godelPresentedPrimitiveCodeLt godelPresentedPrimitiveCodeValue
  rw [godelOrderingCodeOrder_code_iff hc.label_mem hd.label_mem
    (hc.1.value_mem_closureStage hk) (hd.1.value_mem_closureStage hk)
    (hc.2.1.value_mem_closureStage hk) (hd.2.1.value_mem_closureStage hk)]
  rw [hT _ hc.1 _ hd.1,hT _ hc.2.1 _ hd.2.1,
    kpair_mem_internalGodelIndependentEqualityQueries_iff_value hc.1.1 hd.1.1,
    kpair_mem_internalGodelIndependentEqualityQueries_iff_value hc.2.1.1 hd.2.1.1]

/-- Least among presentations of the target's full output. Using
`not less` is essential: literally different presentations may be
the very same original code. -/
def IsLeastGodelPresentedPrimitiveCode (A k T p : V) (c : Fin 4 → V) : Prop :=
  IsLeastLiftedFiberCode (IsGodelPresentedPrimitiveCode A k)
    (fun u p ↦ (⟨u 3,p⟩ₖ : V) ∈ internalGodelIndependentEqualityQueries A)
    (godelPresentedPrimitiveCodeLt A T) c p

theorem isLeastGodelPresentedPrimitiveCode_iff_lifted {A k T p : V} {c : Fin 4 → V}
    (hp : p ∈ internalGodelPresentationPool A) :
    IsLeastGodelPresentedPrimitiveCode A k T p c ↔
      IsLeastLiftedFiberCode (IsGodelPresentedPrimitiveCode A k)
        (fun u y ↦ IsInternalGodelPresentationOf A (u 3) y)
        (godelPresentedPrimitiveCodeLt A T) c (godelPresentationValue A p) := by
  have hF (u : Fin 4 → V) (hu : IsGodelPresentedPrimitiveCode A k u) :
      (⟨u 3,p⟩ₖ : V) ∈ internalGodelIndependentEqualityQueries A ↔
        IsInternalGodelPresentationOf A (u 3) (godelPresentationValue A p) := by
    have hU := hu.result_mem_pool_and_value.1
    rw [kpair_mem_internalGodelIndependentEqualityQueries_iff_value hU hp,
      isInternalGodelPresentationOf_iff_value hU,eq_comm]
  unfold IsLeastGodelPresentedPrimitiveCode IsLeastLiftedFiberCode
  refine and_congr_right (fun hc ↦ ?_)
  exact and_congr (hF c hc) (forall_congr' (fun u ↦
    imp_congr_right (fun hu ↦ imp_congr (hF u hu) Iff.rfl)))

/-- For a unary least code the projected second argument is the
actual least value of the old round, not a copy of the first argument
or a tie-breaking choice of syntax. -/
theorem IsLeastGodelPresentedPrimitiveCode.unary_second_value_isLeast
    {A k T R p : V} {c : Fin 4 → V}
    (hc : IsLeastGodelPresentedPrimitiveCode A k T p c)
    (hk : k ∈ (ω : V)) (hR : IsWellOrderOn R (godelClosureStage (A ∪ {A}) k))
    (hT : IsGodelRoundOrderPullback A k T R) (hp : p ∈ internalGodelPresentationPool A)
    (hUnary : kpair.π₂ (c 0) ≠ (0 : V)) :
    IsLeastOf R (godelClosureStage (A ∪ {A}) k) (godelPresentationValue A (c 2)) := by
  have hLift := (isLeastGodelPresentedPrimitiveCode_iff_lifted hp).mp hc
  have hCode := ((isLeastLiftedFiberCode_iff
    (IsGodelPresentedPrimitiveCode A k)
    (fun u y ↦ IsInternalGodelPresentationOf A (u 3) y)
    (godelPresentedPrimitiveCodeLt A T) (godelPresentedPrimitiveCodeValue A)
    (godelOrderingCodeOrder_isWellOrderOn hR).1
    (fun _ hu ↦ hu.value_mem_codeDomain hk)
    (fun _ hz ↦ exists_godelPresentedPrimitiveCode_of_mem_codeDomain hk hz)
    (fun _ hu _ ↦ isInternalGodelPresentationOf_result_iff_codeEvaluation hk hu)
    (fun _ hu _ hv ↦ godelPresentedPrimitiveCodeLt_iff_codeOrder hk hT hu hv)
    c (godelPresentationValue A p)).mp hLift).2
  exact hCode.godelOrdering_unary_secondArgument_isLeast hR.1 hUnary

/-- The same-round selector compares least original operation codes
using only their presentations and the previous-round pullback. -/
def godelPresentedNewRoundLt (A k T p q : V) : Prop :=
  ∃ c d : Fin 4 → V, IsLeastGodelPresentedPrimitiveCode A k T p c ∧
    IsLeastGodelPresentedPrimitiveCode A k T q d ∧ godelPresentedPrimitiveCodeLt A T c d

theorem godelPresentedNewRoundLt_iff_orderedImageLt {A k T R p q : V}
    (hk : k ∈ (ω : V)) (hR : IsWellOrderOn R (godelClosureStage (A ∪ {A}) k))
    (hT : IsGodelRoundOrderPullback A k T R)
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A) :
    godelPresentedNewRoundLt A k T p q ↔
      orderedImageLt (godelOrderingCodeOrder R (godelClosureStage (A ∪ {A}) k))
        (godelOrderingCodeDomain (godelClosureStage (A ∪ {A}) k))
        (godelOrderingEvaluation (godelClosureStage (A ∪ {A}) k))
        (godelPresentationValue A p) (godelPresentationValue A q) := by
  rw [orderedImageLt_iff_exists_liftedFiberCodes
    (IsGodelPresentedPrimitiveCode A k)
    (fun c y ↦ IsInternalGodelPresentationOf A (c 3) y)
    (godelPresentedPrimitiveCodeLt A T) (godelPresentedPrimitiveCodeValue A)
    (godelOrderingCodeOrder_isWellOrderOn hR).1
    (fun _ hc ↦ hc.value_mem_codeDomain hk)
    (fun _ hz ↦ exists_godelPresentedPrimitiveCode_of_mem_codeDomain hk hz)
    (fun _ hc _ ↦ isInternalGodelPresentationOf_result_iff_codeEvaluation hk hc)
    (fun _ hc _ hd ↦ godelPresentedPrimitiveCodeLt_iff_codeOrder hk hT hc hd)]
  unfold godelPresentedNewRoundLt
  exact exists_congr (fun c ↦ exists_congr (fun d ↦
    and_congr (isLeastGodelPresentedPrimitiveCode_iff_lifted hp)
      (and_congr (isLeastGodelPresentedPrimitiveCode_iff_lifted hq) Iff.rfl)))

/-- On values first admitted together, the presentation comparison is
literally the comparison in the unchanged canonical hull order. The
previous-round order is supplied on presentations, not reconstructed
by this one-round theorem. -/
theorem godelPresentedNewRoundLt_iff_hullOrder {A k T R p q : V}
    (hk : k ∈ (ω : V)) (hR : IsWellOrderOn R (A ∪ {A}))
    (hT : IsGodelRoundOrderPullback A k T (kpair.π₂ (godelOrderingState R (A ∪ {A}) k)))
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A)
    (hx : godelPresentationValue A p ∈ godelOrderingNew (godelClosureStage (A ∪ {A}) k))
    (hy : godelPresentationValue A q ∈ godelOrderingNew (godelClosureStage (A ∪ {A}) k)) :
    godelPresentedNewRoundLt A k T p q ↔
      (⟨godelPresentationValue A p,godelPresentationValue A q⟩ₖ : V) ∈
        godelOrderingHullOrder R (A ∪ {A}) :=
  (godelPresentedNewRoundLt_iff_orderedImageLt hk (godelOrderingState_isWellOrderOn hR hk)
    hT hp hq).trans (kpair_mem_godelOrderingHullOrder_new_round_iff hR hk hx hy).symm

end LO.FirstOrder.SetTheory
