module

public import Foundation.FirstOrder.SetTheory.GodelWellOrderStepComplexity
public import Foundation.FirstOrder.SetTheory.GodelWellOrderClosure
public import Foundation.FirstOrder.SetTheory.GodelBoundedSeparation
public import Foundation.FirstOrder.SetTheory.GodelFiniteSupport
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

namespace IsClosedUnderGodelOperations

/-- A bounded subset is available only after its actual containing set
and all parameters have been supplied in the operation-closed class. -/
theorem boundedSubset {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {n : ℕ} (φ : Semisentence ℒₛₑₜ (n+1)) (hφ : IsMembershipBounded φ)
    {X Y : V} (hX : U X) (e : Fin n → V) (he : ∀ i, U (e i))
    (hY : ∀ z, z ∈ Y ↔ z ∈ X ∧ V ⊧/(z :> e) φ) : U Y := by
  obtain ⟨Z,hZ,hMem⟩ := hU.exists_bounded_separation φ hφ hX e he
  have hEq : Z = Y := mem_ext (fun z ↦ (hMem z).trans (hY z).symm)
  exact hEq ▸ hZ

/-- Binary bounded comprehension, with an explicit rectangular support.
This does not infer set membership from definability of the graph. -/
theorem boundedPairSubset {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {n : ℕ} (ψ : Semisentence ℒₛₑₜ (n+2)) (hψ : IsMembershipBounded ψ)
    {A B Q : V} (hA : U A) (hB : U B) (e : Fin n → V) (he : ∀ i, U (e i))
    (hSub : Q ⊆ A ×ˢ B)
    (hPair : ∀ x ∈ A, ∀ y ∈ B,
      ⟨x,y⟩ₖ ∈ Q ↔ V ⊧/(x :> y :> e) ψ) : U Q := by
  let σ : Fin (n+2) → Semiterm ℒₛₑₜ Empty (n+3) :=
    Fin.cases #0 (Fin.cases #1 (fun i ↦ #(i.succ.succ.succ)))
  let φ : Semisentence ℒₛₑₜ (n+1) := boundedPairComponents #0 (ψ.subst σ)
  have hφ : IsMembershipBounded φ :=
    boundedPairComponents_membershipBounded #0 (hψ.subst σ)
  have hEval (p : V) : V ⊧/(p :> e) φ ↔
      ∃ x y : V, p = ⟨x,y⟩ₖ ∧ V ⊧/(x :> y :> e) ψ := by
    rw [show φ = boundedPairComponents #0 (ψ.subst σ) from rfl,
      eval_boundedPairComponents]
    apply exists_congr
    intro x
    apply exists_congr
    intro y
    apply and_congr Iff.rfl
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (σ i).valm V (x :> y :> p :> e) Empty.elim) =
        (x :> y :> e) := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
    rw [hEnv]
  apply hU.boundedSubset φ hφ (hU.prod hA hB) e he
  intro p
  rw [hEval]
  constructor
  · intro hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (hSub p hp)
    exact ⟨kpair_mem_iff.mpr ⟨hx,hy⟩,x,y,rfl,(hPair x hx y hy).mp hp⟩
  · rintro ⟨hp,x,y,rfl,hψ⟩
    have hxy := kpair_mem_iff.mp hp
    exact (hPair x hxy.1 y hxy.2).mpr hψ

/-- Arbitrary intersections are taken inside the union of the input;
the empty intersection is the repository's empty-set convention. -/
theorem localSInter {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {p : V} (hp : U p) : U (⋂ˢ p) := by
  apply hU.boundedSubset (boundedSInterMem #0 #1)
    (boundedSInterMem_membershipBounded _ _) (hU.sUnion hp) ![p]
    (by intro i; fin_cases i; exact hp)
  intro z
  rw [eval_boundedSInterMem_iff]
  constructor
  · intro hz
    obtain ⟨⟨y,hy⟩,hAll⟩ := mem_sInter_iff.mp hz
    exact ⟨mem_sUnion_iff.mpr ⟨y,hy,hAll y hy⟩,hz⟩
  · exact And.right

/-- The total raw first projection is available even on non-pairs. -/
theorem localPi1 {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {p : V} (hp : U p) : U (kpair.π₁ p) :=
  hU.sUnion (hU.localSInter hp)

/-- The total raw second projection is available even on non-pairs. -/
theorem localPi2 {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {p : V} (hp : U p) : U (kpair.π₂ p) := by
  have hSel : U {x ∈ ⋃ˢ p; x ∈ ⋂ˢ p → ⋃ˢ p = ⋂ˢ p} := by
    apply hU.boundedSubset
      (.rel Language.Set.Rel.mem ![#0,#1] ➝ .rel Language.Set.Rel.eq ![#2,#1])
      (.imp (.rel _ _) (.rel _ _)) (hU.sUnion hp) ![⋂ˢ p,⋃ˢ p]
      (by intro i; fin_cases i; exact hU.localSInter hp; exact hU.sUnion hp)
    intro z
    simp only [mem_sep_iff,Semiformula.eval_rel₂,LogicalConnective.HomClass.map_imply,
      Semiterm.val_bvar]
    rfl
  exact hU.sUnion hSel

theorem localOrderProd {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {R X S Y : V} (hR : U R) (hX : U X) (hS : U S) (hY : U Y) :
    U (orderProdRel R X S Y) := by
  apply hU.boundedPairSubset (boundedOrderProdComparison #0 #1)
    (boundedOrderProdComparison_membershipBounded _ _) (hU.prod hX hY) (hU.prod hX hY)
    ![R,S] (by intro i; fin_cases i; exact hR; exact hS)
    (orderProdRel_subset_prod _ _ _ _)
  intro a ha b hb
  rw [eval_boundedOrderProdComparison]
  obtain ⟨x₁,hx₁,y₁,hy₁,rfl⟩ := mem_prod_iff.mp ha
  obtain ⟨x₂,hx₂,y₂,hy₂,rfl⟩ := mem_prod_iff.mp hb
  constructor
  · intro h
    exact ⟨x₁,y₁,rfl,x₂,y₂,rfl,(kpair_mem_orderProdRel_iff.mp h).2.2.2.2⟩
  · rintro ⟨u₁,v₁,h₁,u₂,v₂,h₂,hlt⟩
    obtain ⟨rfl,rfl⟩ := kpair_iff.mp h₁
    obtain ⟨rfl,rfl⟩ := kpair_iff.mp h₂
    exact kpair_mem_orderProdRel_iff.mpr ⟨hx₁,hy₁,hx₂,hy₂,hlt⟩

theorem localOrderedUnion {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {R X S Y : V} (hR : U R) (hX : U X) (hS : U S) (hY : U Y) :
    U (orderedUnionRel R X S Y) := by
  apply hU.boundedPairSubset (boundedOrderedUnionComparison #0 #1 #2 #3)
    (boundedOrderedUnionComparison_membershipBounded _ _ _ _)
    (hU.binaryUnion hX hY) (hU.binaryUnion hX hY)
    ![R,X,S,Y] (by intro i; fin_cases i; exact hR; exact hX; exact hS; exact hY)
    (orderedUnionRel_subset_prod _ _ _ _)
  intro a ha b hb
  rw [eval_boundedOrderedUnionComparison,kpair_mem_orderedUnionRel_iff]
  exact ⟨fun h ↦ h.2.2,fun h ↦ ⟨ha,hb,h⟩⟩

theorem localOrderedImage {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {R D f : V} (hR : U R) (hD : U D) (hf : U f) :
    U (orderedImageOrder R D f) := by
  have hRange : U (range f) := by simpa only [domain_inverse] using hU.domain (hU.inverse hf)
  apply hU.boundedPairSubset (boundedLeastFiberLtGraph #0 #1 #4 #3 #2)
    (boundedLeastFiberLtGraph_membershipBounded _ _ _ _ _) hRange hRange
    ![R,D,f] (by intro i; fin_cases i; exact hR; exact hD; exact hf)
    (orderedImageOrder_subset_prod _ _ _)
  intro x hx y hy
  rw [eval_boundedLeastFiberLtGraph,kpair_mem_orderedImageOrder]
  exact ⟨fun h ↦ h.2.2,fun h ↦ ⟨hx,hy,h⟩⟩

private theorem local_memRelOn_eq (X : V) :
    IsOrdinal.memRelOn X = LO.FirstOrder.SetTheory.membershipRestriction X X := by
  apply mem_ext
  intro p
  constructor
  · intro hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (IsOrdinal.memRelOn_subset_prod X p hp)
    exact kpair_mem_membershipRestriction_iff.mpr (IsOrdinal.kpair_mem_memRelOn_iff.mp hp)
  · intro hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (membershipRestriction_subset_prod X X p hp)
    exact IsOrdinal.kpair_mem_memRelOn_iff.mpr (kpair_mem_membershipRestriction_iff.mp hp)

variable [V ⊧ₘ* 𝗭𝗙]

/-- The evaluation graph has an actual rectangular bound, provided by
the one simultaneous operation-image step rather than a truth definition. -/
theorem localOrderingEvaluation {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {S : V} (hD : U (godelOrderingCodeDomain S)) (hNext : U (godelClosureStep S)) :
    U (godelOrderingEvaluation S) := by
  apply hU.boundedPairSubset (boundedGodelOrderingOutput #1 #0)
    (boundedGodelOrderingOutput_membershipBounded _ _) hD hNext ![] (fun i ↦ Fin.elim0 i)
  · intro p hp
    obtain ⟨c,hc,rfl⟩ := mem_godelOrderingEvaluation.mp hp
    apply kpair_mem_iff.mpr
    refine ⟨hc,?_⟩
    have hr : godelOrderingCodeValue c ∈ range (godelOrderingEvaluation S) :=
      mem_range_iff.mpr ⟨c,kpair_mem_godelOrderingEvaluation.mpr ⟨hc,rfl⟩⟩
    rw [mem_range_godelOrderingEvaluation] at hr
    exact mem_godelClosureStep.mpr (Or.inr hr)
  · intro c hc y _
    rw [eval_boundedGodelOrderingOutput #1 #0 (c :> y :> ![]) Empty.elim S hc,
      kpair_mem_godelOrderingEvaluation]
    exact ⟨fun h ↦ h.2,fun h ↦ ⟨hc,h⟩⟩

/-- All sixteen concrete primitive-step witnesses belong to the carrier.
The additional hypothesis is the actual setwise operation-image bound;
it is not inferred from primitive pointwise closure or from Δ0 graphs. -/
theorem localOrderingStepWitnesses {M R S : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hR : R ∈ M) (hS : S ∈ M)
    (hNext : godelClosureStep S ∈ M) :
    ∀ i : Fin 16, godelOrderingStepWitnesses R S i ∈ M := by
  have h5 : (5 : V) ∈ M := hM.naturals_subset hEmpty _ (ofNat_mem_ω 5)
  have h2 : (2 : V) ∈ M := hM.naturals_subset hEmpty _ (ofNat_mem_ω 2)
  have hL : godelOrderingLabelDomain (V := V) ∈ M := hM.prod h5 h2
  have hR5 : IsOrdinal.memRelOn (5 : V) ∈ M := by
    rw [local_memRelOn_eq (5 : V)]
    exact hM.membershipRestriction h5 h5
  have hR2 : IsOrdinal.memRelOn (2 : V) ∈ M := by
    rw [local_memRelOn_eq (2 : V)]
    exact hM.membershipRestriction h2 h2
  have hLR : godelOrderingLabelOrder (V := V) ∈ M := hM.localOrderProd hR5 h5 hR2 h2
  have hLS : godelOrderingLabelDomain ×ˢ S ∈ M := hM.prod hL hS
  have hD : godelOrderingCodeDomain S ∈ M := hM.prod hLS hS
  have hInner : orderProdRel godelOrderingLabelOrder godelOrderingLabelDomain R S ∈ M :=
    hM.localOrderProd hLR hL hR hS
  have hC : godelOrderingCodeOrder R S ∈ M := hM.localOrderProd hInner hLS hR hS
  have hE : godelOrderingEvaluation S ∈ M := hM.localOrderingEvaluation hD hNext
  have hRange : range (godelOrderingEvaluation S) ∈ M := by
    simpa only [domain_inverse] using hM.domain (hM.inverse hE)
  have hNew : godelOrderingNew S ∈ M := hM.diff hRange hS
  have hImage : orderedImageOrder (godelOrderingCodeOrder R S)
      (godelOrderingCodeDomain S) (godelOrderingEvaluation S) ∈ M :=
    hM.localOrderedImage hC hD hE
  have hRestrict := hM.inter hImage (hM.prod hNew hNew)
  have hUnion := hM.binaryUnion hS hNew
  intro i
  fin_cases i
  · exact h5
  · exact h2
  · exact hL
  · exact hR5
  · exact hR2
  · exact hLR
  · exact hLS
  · exact hD
  · exact hInner
  · exact hC
  · exact hE
  · exact hRange
  · exact hNew
  · exact hImage
  · exact hRestrict
  · exact hUnion

theorem localOrderingStep {M R S : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hR : R ∈ M) (hS : S ∈ M)
    (hNext : godelClosureStep S ∈ M) : godelOrderingStep R S ∈ M := by
  have hw := hM.localOrderingStepWitnesses hEmpty hR hS hNext
  exact hM.localOrderedUnion hR hS (hw 14) (hw 12)

/-- Closure of the actual total raw state step. Neither the input being
a genuine ordered state nor a local ZF assumption is required. -/
theorem localOrderingStateStep {M : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M)
    (hNext : ∀ S ∈ M, godelClosureStep S ∈ M)
    {p : V} (hp : p ∈ M) : godelOrderingStateStep p ∈ M := by
  have hS := hM.localPi1 hp
  have hR := hM.localPi2 hp
  exact hM.kpair (hNext _ hS) (hM.localOrderingStep hEmpty hR hS (hNext _ hS))

end IsClosedUnderGodelOperations

variable [V ⊧ₘ* 𝗭𝗙]

/-- Local truth of the fixed Σ1 primitive-step formula, with its concrete
sixteen witnesses obtained from actual closure assumptions. -/
theorem evalInSet_godelOrderingStepFormula_of_closure {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (e : Fin 3 → V) (he : ∀ i, e i ∈ M)
    (hNext : godelClosureStep (e 2) ∈ M) :
    evalInSet M e Empty.elim godelOrderingStepFormula ↔
      e 0 = godelOrderingStep (e 1) (e 2) :=
  evalInSet_godelOrderingStepFormula hTrans e he
    (hM.localOrderingStepWitnesses hEmpty (he 1) (he 2) hNext)

end LO.FirstOrder.SetTheory
