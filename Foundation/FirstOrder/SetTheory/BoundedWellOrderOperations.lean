module

public import Foundation.FirstOrder.SetTheory.BoundedOrderedImage
public import Foundation.FirstOrder.SetTheory.BoundedPairEnumeration

@[expose] public section
namespace LO.FirstOrder.SetTheory
universe u v
variable {ξ : Type u} {n : ℕ}

/-- Bounded comprehension of a binary relation on a supplied carrier.
The body receives (left,right,old); all output rows must be genuine pairs. -/
def boundedBinaryRelationGraph (T B : Semiterm ℒₛₑₜ ξ n)
    (ψ : Semiformula ℒₛₑₜ ξ (n+2)) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall T (membershipBex (Rew.bShift B)
    (membershipBex (Rew.bShift (Rew.bShift B))
      (boundedKPairGraph #2 #1 #0 ⋏
        ψ.subst (Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ.succ))))))) ⋏
    membershipBall B (membershipBall (Rew.bShift B)
      (ψ.subst (Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ)))) ➝
        boundedPairMemGraph (Rew.bShift (Rew.bShift T)) #1 #0))

theorem boundedBinaryRelationGraph_membershipBounded (T B : Semiterm ℒₛₑₜ ξ n)
    {ψ : Semiformula ℒₛₑₜ ξ (n+2)} (hψ : IsMembershipBounded ψ) :
    IsMembershipBounded (boundedBinaryRelationGraph T B ψ) :=
  .and (.ball T (.bex _ (.bex _ (.and (boundedKPairGraph_membershipBounded _ _ _)
    (hψ.rew _)))))
    (.ball B (.ball _ ((hψ.rew _).imp (boundedPairMemGraph_membershipBounded _ _ _))))

/-- Literal union graph, without a power-set or collection witness. -/
def boundedOrderCarrierUnionGraph (B X Y : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall B (.rel Language.Set.Rel.mem ![#0,Rew.bShift X] ⋎
    .rel Language.Set.Rel.mem ![#0,Rew.bShift Y]) ⋏
    membershipBall X (.rel Language.Set.Rel.mem ![#0,Rew.bShift B]) ⋏
    membershipBall Y (.rel Language.Set.Rel.mem ![#0,Rew.bShift B])

theorem boundedOrderCarrierUnionGraph_membershipBounded (B X Y : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedOrderCarrierUnionGraph B X Y) :=
  .and (.ball B (.or (.rel _ _) (.rel _ _)))
    (.and (.ball X (.rel _ _)) (.ball Y (.rel _ _)))

/-- Existing lexicographic product gives priority to the second
coordinate. Pair decoding is bounded intrinsically by its arguments. -/
def boundedOrderProdComparison (R S : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ (n+2) :=
  boundedPairComponents #0 (boundedPairComponents #3
    (boundedPairMemGraph (boundedLiftTerm 6 S) #3 #1 ⋎
      (.rel Language.Set.Rel.eq ![#3,#1] ⋏
        boundedPairMemGraph (boundedLiftTerm 6 R) #2 #0)))

theorem boundedOrderProdComparison_membershipBounded (R S : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedOrderProdComparison R S) :=
  boundedPairComponents_membershipBounded #0
    (boundedPairComponents_membershipBounded #3
      (.or (boundedPairMemGraph_membershipBounded _ _ _)
        (.and (.rel _ _) (boundedPairMemGraph_membershipBounded _ _ _))))

/-- The existing raw three-case ordered union, without a disjointness or
well-order validity guard. -/
def boundedOrderedUnionComparison (R X S Y : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ (n+2) :=
  (.rel Language.Set.Rel.mem ![#0,boundedLiftTerm 2 X] ⋏
    .rel Language.Set.Rel.mem ![#1,boundedLiftTerm 2 X] ⋏
    boundedPairMemGraph (boundedLiftTerm 2 R) #0 #1) ⋎
  (.rel Language.Set.Rel.mem ![#0,boundedLiftTerm 2 X] ⋏
    .rel Language.Set.Rel.mem ![#1,boundedLiftTerm 2 Y]) ⋎
  (.rel Language.Set.Rel.mem ![#0,boundedLiftTerm 2 Y] ⋏
    .rel Language.Set.Rel.mem ![#1,boundedLiftTerm 2 Y] ⋏
    boundedPairMemGraph (boundedLiftTerm 2 S) #0 #1)

theorem boundedOrderedUnionComparison_membershipBounded (R X S Y : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedOrderedUnionComparison R X S Y) :=
  .or (.and (.rel _ _) (.and (.rel _ _) (boundedPairMemGraph_membershipBounded _ _ _)))
    (.or (.and (.rel _ _) (.rel _ _))
      (.and (.rel _ _) (.and (.rel _ _) (boundedPairMemGraph_membershipBounded _ _ _))))

def boundedOrderProdGraph (T R X S Y B : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedProdGraph B X Y ⋏ boundedBinaryRelationGraph T B (boundedOrderProdComparison R S)

def boundedOrderedUnionGraph (T R X S Y B : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedOrderCarrierUnionGraph B X Y ⋏
    boundedBinaryRelationGraph T B (boundedOrderedUnionComparison R X S Y)

def boundedRelationRestrictionGraph (T R X : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedBinaryRelationGraph T X (boundedPairMemGraph (boundedLiftTerm 2 R) #0 #1)

theorem boundedOrderProdGraph_membershipBounded (T R X S Y B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedOrderProdGraph T R X S Y B) :=
  .and (boundedProdGraph_membershipBounded _ _ _)
    (boundedBinaryRelationGraph_membershipBounded _ _ (boundedOrderProdComparison_membershipBounded _ _))

theorem boundedOrderedUnionGraph_membershipBounded (T R X S Y B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedOrderedUnionGraph T R X S Y B) :=
  .and (boundedOrderCarrierUnionGraph_membershipBounded _ _ _)
    (boundedBinaryRelationGraph_membershipBounded _ _
      (boundedOrderedUnionComparison_membershipBounded _ _ _ _))

theorem boundedRelationRestrictionGraph_membershipBounded (T R X : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedRelationRestrictionGraph T R X) :=
  boundedBinaryRelationGraph_membershipBounded _ _ (boundedPairMemGraph_membershipBounded _ _ _)

def orderProdRelFormula : Semisentence ℒₛₑₜ 5 :=
  ∃⁰ boundedOrderProdGraph #1 #2 #3 #4 #5 #0

def orderedUnionRelFormula : Semisentence ℒₛₑₜ 5 :=
  ∃⁰ boundedOrderedUnionGraph #1 #2 #3 #4 #5 #0

def relationRestrictionFormula : Semisentence ℒₛₑₜ 3 :=
  boundedRelationRestrictionGraph #0 #1 #2

theorem orderProdRelFormula_sigmaOne : IsLevyFormula.{0,v} 𝚺 1 orderProdRelFormula :=
  ((IsLevyFormula.of_bounded 𝚺 (boundedOrderProdGraph_membershipBounded _ _ _ _ _ _)).of_zero).exs

theorem orderedUnionRelFormula_sigmaOne : IsLevyFormula.{0,v} 𝚺 1 orderedUnionRelFormula :=
  ((IsLevyFormula.of_bounded 𝚺 (boundedOrderedUnionGraph_membershipBounded _ _ _ _ _ _)).of_zero).exs

theorem relationRestrictionFormula_membershipBounded : IsMembershipBounded relationRestrictionFormula :=
  boundedRelationRestrictionGraph_membershipBounded _ _ _

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedBinaryRelationGraph (T B : Semiterm ℒₛₑₜ ξ n)
    (ψ : Semiformula ℒₛₑₜ ξ (n+2)) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedBinaryRelationGraph T B ψ) ↔
      (∀ p ∈ T.valm V e ε, ∃ x ∈ B.valm V e ε, ∃ y ∈ B.valm V e ε,
        p = ⟨x,y⟩ₖ ∧ Semiformula.Evalm V (x :> y :> e) ε ψ) ∧
      ∀ x ∈ B.valm V e ε, ∀ y ∈ B.valm V e ε,
        Semiformula.Evalm V (x :> y :> e) ε ψ → ⟨x,y⟩ₖ ∈ T.valm V e ε := by
  have hRow (p x y : V) : Semiformula.Evalm V (y :> x :> p :> e) ε
      (ψ.subst (Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ.succ))))) ↔
        Semiformula.Evalm V (x :> y :> e) ε ψ := by
    rw [Semiformula.eval_substs]
    have he : (fun i : Fin (n+2) ↦
      ((Fin.cases #1 (Fin.cases #0 (fun j ↦ #(j.succ.succ.succ))) :
        Fin (n+2) → Semiterm ℒₛₑₜ ξ (n+3)) i).valm V (y :> x :> p :> e) ε) =
        (x :> y :> e) := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
    rw [he]
  have hReverse (x y : V) : Semiformula.Evalm V (y :> x :> e) ε
      (ψ.subst (Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ))))) ↔
        Semiformula.Evalm V (x :> y :> e) ε ψ := by
    rw [Semiformula.eval_substs]
    have he : (fun i : Fin (n+2) ↦
      ((Fin.cases #1 (Fin.cases #0 (fun j ↦ #(j.succ.succ))) :
        Fin (n+2) → Semiterm ℒₛₑₜ ξ (n+2)) i).valm V (y :> x :> e) ε) =
        (x :> y :> e) := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
    rw [he]
  simp only [boundedBinaryRelationGraph,LogicalConnective.HomClass.map_and,
    eval_membershipBall,eval_membershipBex,eval_boundedKPairGraph_iff,
    LogicalConnective.HomClass.map_imply,eval_boundedPairMemGraph_iff,
    Semiterm.val_bShift,Semiterm.val_bvar,Matrix.cons_val_zero,hRow,hReverse]
  rfl

private theorem binaryRelationGraph_eq (T B : Semiterm ℒₛₑₜ ξ n)
    (ψ : Semiformula ℒₛₑₜ ξ (n+2)) (e : Fin n → V) (ε : ξ → V) (Q : V)
    (hSub : Q ⊆ B.valm V e ε ×ˢ B.valm V e ε)
    (hPair : ∀ x y : V, ⟨x,y⟩ₖ ∈ Q ↔
      x ∈ B.valm V e ε ∧ y ∈ B.valm V e ε ∧ Semiformula.Evalm V (x :> y :> e) ε ψ) :
    Semiformula.Evalm V e ε (boundedBinaryRelationGraph T B ψ) ↔ T.valm V e ε = Q := by
  rw [eval_boundedBinaryRelationGraph]
  constructor
  · rintro ⟨hRows,hTotal⟩
    apply mem_ext
    intro p
    constructor
    · intro hp
      obtain ⟨x,hx,y,hy,rfl,hψ⟩ := hRows p hp
      exact (hPair x y).mpr ⟨hx,hy,hψ⟩
    · intro hp
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (hSub p hp)
      exact hTotal x hx y hy ((hPair x y).mp hp).2.2
  · intro hT
    rw [hT]
    refine ⟨?_,fun x hx y hy hψ ↦ (hPair x y).mpr ⟨hx,hy,hψ⟩⟩
    intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (hSub p hp)
    exact ⟨x,hx,y,hy,rfl,((hPair x y).mp hp).2.2⟩

theorem eval_boundedOrderCarrierUnionGraph (B X Y : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedOrderCarrierUnionGraph B X Y) ↔
      B.valm V e ε = X.valm V e ε ∪ Y.valm V e ε := by
  have hRaw : Semiformula.Evalm V e ε (boundedOrderCarrierUnionGraph B X Y) ↔
      (∀ z ∈ B.valm V e ε, z ∈ X.valm V e ε ∨ z ∈ Y.valm V e ε) ∧
      (∀ z ∈ X.valm V e ε, z ∈ B.valm V e ε) ∧
      ∀ z ∈ Y.valm V e ε, z ∈ B.valm V e ε := by
    simp only [boundedOrderCarrierUnionGraph,LogicalConnective.HomClass.map_and,
      LogicalConnective.HomClass.map_or,eval_membershipBall,Semiformula.eval_rel₂,
      Semiterm.val_bShift,Semiterm.val_bvar]
    rfl
  rw [hRaw]
  constructor
  · rintro ⟨hSub,hX,hY⟩
    apply mem_ext
    intro z
    exact ⟨fun hz ↦ mem_union_iff.mpr (hSub z hz),fun hz ↦
      (mem_union_iff.mp hz).elim (hX z) (hY z)⟩
  · intro hB
    rw [hB]
    exact ⟨fun _ hz ↦ mem_union_iff.mp hz,fun _ hz ↦ mem_union_iff.mpr (Or.inl hz),
      fun _ hz ↦ mem_union_iff.mpr (Or.inr hz)⟩

theorem eval_boundedOrderProdComparison (R S : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) (a b : V) :
    Semiformula.Evalm V (a :> b :> e) ε (boundedOrderProdComparison R S) ↔
      ∃ x₁ y₁ : V, a = ⟨x₁,y₁⟩ₖ ∧ ∃ x₂ y₂ : V, b = ⟨x₂,y₂⟩ₖ ∧
        (⟨y₁,y₂⟩ₖ ∈ S.valm V e ε ∨ (y₁ = y₂ ∧ ⟨x₁,x₂⟩ₖ ∈ R.valm V e ε)) := by
  have hInner (x₁ y₁ x₂ y₂ : V) :
      Semiformula.Evalm V (x₂ :> y₂ :> x₁ :> y₁ :> a :> b :> e) ε
        (boundedPairMemGraph (boundedLiftTerm 6 S) #3 #1 ⋎
          (.rel Language.Set.Rel.eq ![#3,#1] ⋏
            boundedPairMemGraph (boundedLiftTerm 6 R) #2 #0)) ↔
      (⟨y₁,y₂⟩ₖ ∈ S.valm V e ε ∨ (y₁ = y₂ ∧ ⟨x₁,x₂⟩ₖ ∈ R.valm V e ε)) := by
    have hLift (t : Semiterm ℒₛₑₜ ξ n) :
        (boundedLiftTerm 6 t).valm V (x₂ :> y₂ :> x₁ :> y₁ :> a :> b :> e) ε =
          t.valm V e ε := eval_boundedLiftTerm 6 ![x₂,y₂,x₁,y₁,a,b] e ε t
    simp only [LogicalConnective.HomClass.map_or,LogicalConnective.HomClass.map_and,
      eval_boundedPairMemGraph_iff,Semiformula.eval_rel₂,hLift,Semiterm.val_bvar]
    rfl
  simp only [boundedOrderProdComparison,eval_boundedPairComponents,Semiterm.val_bvar,
    Matrix.cons_val_zero,hInner]
  rfl

theorem eval_boundedOrderedUnionComparison (R X S Y : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) (a b : V) :
    Semiformula.Evalm V (a :> b :> e) ε (boundedOrderedUnionComparison R X S Y) ↔
      (a ∈ X.valm V e ε ∧ b ∈ X.valm V e ε ∧ ⟨a,b⟩ₖ ∈ R.valm V e ε) ∨
      (a ∈ X.valm V e ε ∧ b ∈ Y.valm V e ε) ∨
      (a ∈ Y.valm V e ε ∧ b ∈ Y.valm V e ε ∧ ⟨a,b⟩ₖ ∈ S.valm V e ε) := by
  have hLift (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 2 t).valm V (a :> b :> e) ε = t.valm V e ε :=
    eval_boundedLiftTerm 2 ![a,b] e ε t
  simp only [boundedOrderedUnionComparison,LogicalConnective.HomClass.map_or,
    LogicalConnective.HomClass.map_and,eval_boundedPairMemGraph_iff,
    Semiformula.eval_rel₂,Semiterm.val_bvar,hLift]
  rfl

theorem eval_boundedOrderProdGraph (T R X S Y B : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedOrderProdGraph T R X S Y B) ↔
      B.valm V e ε = X.valm V e ε ×ˢ Y.valm V e ε ∧
      T.valm V e ε = orderProdRel (R.valm V e ε) (X.valm V e ε)
        (S.valm V e ε) (Y.valm V e ε) := by
  rw [boundedOrderProdGraph,LogicalConnective.HomClass.map_and,eval_boundedProdGraph_iff]
  apply and_congr_right
  intro hB
  apply binaryRelationGraph_eq
  · rw [hB]
    exact orderProdRel_subset_prod _ _ _ _
  · intro a b
    rw [eval_boundedOrderProdComparison]
    constructor
    · intro hp
      have hBoth := kpair_mem_iff.mp (orderProdRel_subset_prod _ _ _ _ _ hp)
      obtain ⟨x₁,hx₁,y₁,hy₁,rfl⟩ := mem_prod_iff.mp hBoth.1
      obtain ⟨x₂,hx₂,y₂,hy₂,rfl⟩ := mem_prod_iff.mp hBoth.2
      exact ⟨hB.symm ▸ kpair_mem_iff.mpr ⟨hx₁,hy₁⟩,
        hB.symm ▸ kpair_mem_iff.mpr ⟨hx₂,hy₂⟩,
        x₁,y₁,rfl,x₂,y₂,rfl,(kpair_mem_orderProdRel_iff.mp hp).2.2.2.2⟩
    · rintro ⟨ha,hb,x₁,y₁,rfl,x₂,y₂,rfl,hlt⟩
      have ha := kpair_mem_iff.mp (hB ▸ ha)
      have hb := kpair_mem_iff.mp (hB ▸ hb)
      exact kpair_mem_orderProdRel_iff.mpr ⟨ha.1,ha.2,hb.1,hb.2,hlt⟩

theorem eval_boundedOrderedUnionGraph (T R X S Y B : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedOrderedUnionGraph T R X S Y B) ↔
      B.valm V e ε = X.valm V e ε ∪ Y.valm V e ε ∧
      T.valm V e ε = orderedUnionRel (R.valm V e ε) (X.valm V e ε)
        (S.valm V e ε) (Y.valm V e ε) := by
  rw [boundedOrderedUnionGraph,LogicalConnective.HomClass.map_and,eval_boundedOrderCarrierUnionGraph]
  apply and_congr_right
  intro hB
  have hCarrier : B.valm V e ε = orderedUnionCarrier (X.valm V e ε) (Y.valm V e ε) := hB
  apply binaryRelationGraph_eq
  · rw [hCarrier]
    exact orderedUnionRel_subset_prod _ _ _ _
  · intro a b
    rw [eval_boundedOrderedUnionComparison,hCarrier,kpair_mem_orderedUnionRel_iff]

theorem eval_boundedRelationRestrictionGraph (T R X : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedRelationRestrictionGraph T R X) ↔
      T.valm V e ε = R.valm V e ε ∩ (X.valm V e ε ×ˢ X.valm V e ε) := by
  apply binaryRelationGraph_eq
  · exact fun p hp ↦ (mem_inter_iff.mp hp).2
  · intro a b
    have hLift : (boundedLiftTerm 2 R).valm V (a :> b :> e) ε = R.valm V e ε :=
      eval_boundedLiftTerm 2 ![a,b] e ε R
    rw [eval_boundedPairMemGraph_iff,hLift,mem_inter_iff,kpair_mem_iff]
    exact ⟨fun h ↦ ⟨h.2.1,h.2.2,h.1⟩,fun h ↦ ⟨h.2.2,h.1,h.2.1⟩⟩

theorem eval_orderProdRelFormula (e : Fin 5 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε orderProdRelFormula ↔
      e 0 = orderProdRel (e 1) (e 2) (e 3) (e 4) := by
  simp only [orderProdRelFormula,Semiformula.eval_ex,eval_boundedOrderProdGraph,
    Semiterm.val_bvar,Matrix.cons_val_zero]
  exact ⟨fun ⟨_B,_hB,hT⟩ ↦ hT,fun hT ↦ ⟨e 2 ×ˢ e 4,rfl,hT⟩⟩

theorem eval_orderedUnionRelFormula (e : Fin 5 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε orderedUnionRelFormula ↔
      e 0 = orderedUnionRel (e 1) (e 2) (e 3) (e 4) := by
  simp only [orderedUnionRelFormula,Semiformula.eval_ex,eval_boundedOrderedUnionGraph,
    Semiterm.val_bvar,Matrix.cons_val_zero]
  exact ⟨fun ⟨_B,_hB,hT⟩ ↦ hT,fun hT ↦ ⟨e 2 ∪ e 4,rfl,hT⟩⟩

theorem eval_relationRestrictionFormula (e : Fin 3 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε relationRestrictionFormula ↔
      e 0 = e 1 ∩ (e 2 ×ˢ e 2) :=
  eval_boundedRelationRestrictionGraph #0 #1 #2 e ε

/-- Local correctness uses only the particular carrier product witness.
It does not require the local structure to satisfy any set-theory axioms. -/
theorem evalInSet_orderProdRelFormula {M : V} (hTrans : IsTransitive M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M) (hB : e 2 ×ˢ e 4 ∈ M) :
    evalInSet M e Empty.elim orderProdRelFormula ↔
      e 0 = orderProdRel (e 1) (e 2) (e 3) (e 4) := by
  have hBound : IsMembershipBounded
      (boundedOrderProdGraph (#1 : Semiterm ℒₛₑₜ Empty 6) #2 #3 #4 #5 #0) :=
    boundedOrderProdGraph_membershipBounded _ _ _ _ _ _
  have hAbs (B : V) (hBM : B ∈ M) := hBound.evalInSet_iff
    (fun a ha b hb ↦ hTrans.transitive a ha b hb) (B :> e) Empty.elim
    (Fin.cases hBM he) (fun j ↦ nomatch j)
  rw [orderProdRelFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨B,hBM,h⟩
    exact ((eval_boundedOrderProdGraph #1 #2 #3 #4 #5 #0 (B :> e) Empty.elim).mp
      ((hAbs B hBM).mp h)).2
  · intro h
    exact ⟨e 2 ×ˢ e 4,hB,(hAbs _ hB).mpr
      ((eval_boundedOrderProdGraph #1 #2 #3 #4 #5 #0 _ Empty.elim).mpr ⟨rfl,h⟩)⟩

theorem evalInSet_orderedUnionRelFormula {M : V} (hTrans : IsTransitive M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M) (hB : e 2 ∪ e 4 ∈ M) :
    evalInSet M e Empty.elim orderedUnionRelFormula ↔
      e 0 = orderedUnionRel (e 1) (e 2) (e 3) (e 4) := by
  have hBound : IsMembershipBounded
      (boundedOrderedUnionGraph (#1 : Semiterm ℒₛₑₜ Empty 6) #2 #3 #4 #5 #0) :=
    boundedOrderedUnionGraph_membershipBounded _ _ _ _ _ _
  have hAbs (B : V) (hBM : B ∈ M) := hBound.evalInSet_iff
    (fun a ha b hb ↦ hTrans.transitive a ha b hb) (B :> e) Empty.elim
    (Fin.cases hBM he) (fun j ↦ nomatch j)
  rw [orderedUnionRelFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨B,hBM,h⟩
    exact ((eval_boundedOrderedUnionGraph #1 #2 #3 #4 #5 #0 (B :> e) Empty.elim).mp
      ((hAbs B hBM).mp h)).2
  · intro h
    exact ⟨e 2 ∪ e 4,hB,(hAbs _ hB).mpr
      ((eval_boundedOrderedUnionGraph #1 #2 #3 #4 #5 #0 _ Empty.elim).mpr ⟨rfl,h⟩)⟩

theorem evalInSet_relationRestrictionFormula {M : V} (hTrans : IsTransitive M)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim relationRestrictionFormula ↔
      e 0 = e 1 ∩ (e 2 ×ˢ e 2) :=
  (relationRestrictionFormula_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hTrans.transitive a ha b hb) e Empty.elim he
    (fun j ↦ nomatch j)).trans (eval_relationRestrictionFormula e Empty.elim)

theorem orderProdRelFormula_deltaOne :
    IsLevyFormula.{0,v} 𝚺 1 orderProdRelFormula ∧ IsLevyFormula.{0,v} 𝚷 1 orderProdRelFormula := by
  apply orderProdRelFormula_sigmaOne.graph_isDelta
  · intro V _ _ _ _ e ε P Q hP hQ
    exact ((eval_orderProdRelFormula (P :> e) ε).mp hP).trans
      ((eval_orderProdRelFormula (Q :> e) ε).mp hQ).symm
  · intro V _ _ _ _ e ε
    exact ⟨orderProdRel (e 0) (e 1) (e 2) (e 3),
      (eval_orderProdRelFormula _ ε).mpr rfl⟩

theorem orderedUnionRelFormula_deltaOne :
    IsLevyFormula.{0,v} 𝚺 1 orderedUnionRelFormula ∧ IsLevyFormula.{0,v} 𝚷 1 orderedUnionRelFormula := by
  apply orderedUnionRelFormula_sigmaOne.graph_isDelta
  · intro V _ _ _ _ e ε P Q hP hQ
    exact ((eval_orderedUnionRelFormula (P :> e) ε).mp hP).trans
      ((eval_orderedUnionRelFormula (Q :> e) ε).mp hQ).symm
  · intro V _ _ _ _ e ε
    exact ⟨orderedUnionRel (e 0) (e 1) (e 2) (e 3),
      (eval_orderedUnionRelFormula _ ε).mpr rfl⟩

end LO.FirstOrder.SetTheory
