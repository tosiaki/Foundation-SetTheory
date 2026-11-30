module

public import Foundation.FirstOrder.SetTheory.OrderedImageWellOrder
public import Foundation.FirstOrder.SetTheory.BoundedSetRelations
public import Foundation.FirstOrder.SetTheory.LevyUniformFunctionClosure
public import Foundation.FirstOrder.SetTheory.InternalGodelLocalGeneration

@[expose] public section
namespace LO.FirstOrder.SetTheory

universe u v
variable {ξ : Type u} {n : ℕ}

/-- A least element of a definable fiber, with its comparison restricted
to a supplied set. The predicate has one leading variable and the order
predicate has two, in candidate-first order. -/
def levyMinimumFormula (D : Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n+1)) (ρ : Semiformula ℒₛₑₜ ξ (n+2)) :
    Semiformula ℒₛₑₜ ξ (n+1) :=
  .rel Language.Set.Rel.mem ![#0,Rew.bShift D] ⋏ φ ⋏
    membershipBall (Rew.bShift D)
      ((φ.subst (Fin.cases #0 (fun i ↦ #(i.succ.succ)))) ➝
        (.rel Language.Set.Rel.eq ![#0,#1] ⋎
          ρ.subst (Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ))))))

theorem levyMinimumFormula_membershipBounded (D : Semiterm ℒₛₑₜ ξ n)
    {φ : Semiformula ℒₛₑₜ ξ (n+1)} {ρ : Semiformula ℒₛₑₜ ξ (n+2)}
    (hφ : IsMembershipBounded φ) (hρ : IsMembershipBounded ρ) :
    IsMembershipBounded (levyMinimumFormula D φ ρ) :=
  .and (.rel _ _) (.and hφ (.ball _ ((hφ.rew _).imp (.or (.rel _ _) (hρ.rew _)))))

/-- Delta predicates admit minimum comparisons at the same Levy level.
The bounded universal condition uses the opposite classification of the
fiber predicate; it is not silently treated as a positive occurrence. -/
theorem IsLevyFormula.minimum {Γ : Polarity} {s : ℕ}
    (D : Semiterm ℒₛₑₜ ξ n)
    {φ : Semiformula ℒₛₑₜ ξ (n+1)} {ρ : Semiformula ℒₛₑₜ ξ (n+2)}
    (hφ : IsLevyFormula.{u,v} Γ s φ) (hφDual : IsLevyFormula.{u,v} Γ.alt s φ)
    (hρ : IsLevyFormula.{u,v} Γ s ρ) :
    IsLevyFormula.{u,v} Γ s (levyMinimumFormula D φ ρ) :=
  (IsLevyFormula.mem Γ s #0 (Rew.bShift D)).and
    (hφ.and ((IsLevyFormula.imp (hφDual.rew (Rew.subst _))
      ((IsLevyFormula.equal Γ s #0 #1).or (hρ.rew (Rew.subst _)))).ball _))

theorem IsLevyFormula.existsMinimum {s : ℕ} (D : Semiterm ℒₛₑₜ ξ n)
    {φ : Semiformula ℒₛₑₜ ξ (n+1)} {ρ : Semiformula ℒₛₑₜ ξ (n+2)}
    (hφ : IsLevyFormula.{u,v} 𝚺 (s+1) φ) (hφDual : IsLevyFormula.{u,v} 𝚷 (s+1) φ)
    (hρ : IsLevyFormula.{u,v} 𝚺 (s+1) ρ) :
    IsLevyFormula.{u,v} 𝚺 (s+1) (∃⁰ levyMinimumFormula D φ ρ) :=
  (hφ.minimum D hφDual hρ).exs

/-- Literal bounded least-fiber code. The graph and relation may be raw:
functionhood or well-foundedness is needed for existence, not checking. -/
def boundedLeastFiberGraph (c y f D R : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  .rel Language.Set.Rel.mem ![c,D] ⋏ boundedPairMemGraph f c y ⋏
    membershipBall D
      (boundedPairMemGraph (Rew.bShift f) #0 (Rew.bShift y) ➝
        (.rel Language.Set.Rel.eq ![#0,Rew.bShift c] ⋎
          boundedPairMemGraph (Rew.bShift R) (Rew.bShift c) #0))

theorem boundedLeastFiberGraph_membershipBounded (c y f D R : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedLeastFiberGraph c y f D R) :=
  .and (.rel _ _) (.and (boundedPairMemGraph_membershipBounded _ _ _)
    (.ball D ((boundedPairMemGraph_membershipBounded _ _ _).imp
      (.or (.rel _ _) (boundedPairMemGraph_membershipBounded _ _ _)))))

/-- Compare images by their least codes, with both code witnesses bounded
by the supplied domain. -/
def boundedLeastFiberLtGraph (x y f D R : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBex D (membershipBex (Rew.bShift D)
    (boundedLeastFiberGraph #1 (Rew.bShift (Rew.bShift x))
        (Rew.bShift (Rew.bShift f)) (Rew.bShift (Rew.bShift D))
        (Rew.bShift (Rew.bShift R)) ⋏
      boundedLeastFiberGraph #0 (Rew.bShift (Rew.bShift y))
        (Rew.bShift (Rew.bShift f)) (Rew.bShift (Rew.bShift D))
        (Rew.bShift (Rew.bShift R)) ⋏
      boundedPairMemGraph (Rew.bShift (Rew.bShift R)) #1 #0))

theorem boundedLeastFiberLtGraph_membershipBounded (x y f D R : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedLeastFiberLtGraph x y f D R) :=
  .bex D (.bex _ (.and (boundedLeastFiberGraph_membershipBounded _ _ _ _ _)
    (.and (boundedLeastFiberGraph_membershipBounded _ _ _ _ _)
      (boundedPairMemGraph_membershipBounded _ _ _))))

/-- Every row of the output relation is genuine and has bounded image
coordinates; conversely every comparison among these coordinates occurs. -/
def boundedOrderedImageGraph (P R D f B : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBall P (membershipBex (Rew.bShift B)
    (membershipBex (Rew.bShift (Rew.bShift B))
      (boundedKPairGraph #2 #1 #0 ⋏
        boundedLeastFiberLtGraph #1 #0 (Rew.bShift (Rew.bShift (Rew.bShift f)))
          (Rew.bShift (Rew.bShift (Rew.bShift D)))
          (Rew.bShift (Rew.bShift (Rew.bShift R)))))) ⋏
    membershipBall B (membershipBall (Rew.bShift B)
      (boundedLeastFiberLtGraph #1 #0 (Rew.bShift (Rew.bShift f))
        (Rew.bShift (Rew.bShift D)) (Rew.bShift (Rew.bShift R)) ➝
          boundedPairMemGraph (Rew.bShift (Rew.bShift P)) #1 #0))

theorem boundedOrderedImageGraph_membershipBounded (P R D f B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedOrderedImageGraph P R D f B) :=
  .and (.ball P (.bex _ (.bex _ (.and (boundedKPairGraph_membershipBounded _ _ _)
    (boundedLeastFiberLtGraph_membershipBounded _ _ _ _ _)))))
    (.ball B (.ball _ ((boundedLeastFiberLtGraph_membershipBounded _ _ _ _ _).imp
      (boundedPairMemGraph_membershipBounded _ _ _))))

/-- Fixed graph of ordered-image construction, in output-first order
(P,R,D,f). Only the actual range is an unbounded set witness. -/
def orderedImageOrderFormula : Semisentence ℒₛₑₜ 4 :=
  ∃⁰ (boundedRangeGraph #0 #4 ⋏ boundedOrderedImageGraph #1 #2 #3 #4 #0)

theorem orderedImageOrderFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 orderedImageOrderFormula :=
  ((IsLevyFormula.of_bounded 𝚺 (.and (boundedRangeGraph_membershipBounded _ _)
    (boundedOrderedImageGraph_membershipBounded _ _ _ _ _))).of_zero).exs

variable {V : Type*} [SetStructure V]

theorem eval_levyMinimumFormula (D : Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n+1)) (ρ : Semiformula ℒₛₑₜ ξ (n+2))
    (e : Fin n → V) (ε : ξ → V) (c : V) :
    Semiformula.Evalm V (c :> e) ε (levyMinimumFormula D φ ρ) ↔
      c ∈ D.valm V e ε ∧ Semiformula.Evalm V (c :> e) ε φ ∧
        ∀ z ∈ D.valm V e ε, Semiformula.Evalm V (z :> e) ε φ →
          z = c ∨ Semiformula.Evalm V (c :> z :> e) ε ρ := by
  have hFiber (z : V) : Semiformula.Evalm V (z :> c :> e) ε
      (φ.subst (Fin.cases #0 (fun i ↦ #(i.succ.succ)))) ↔
        Semiformula.Evalm V (z :> e) ε φ := by
    rw [Semiformula.eval_substs]
    have he : (fun i : Fin (n+1) ↦
        ((Fin.cases #0 (fun i ↦ #(i.succ.succ)) :
          Fin (n+1) → Semiterm ℒₛₑₜ ξ (n+2)) i).valm V (z :> c :> e) ε) =
        (z :> e) := by funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [he]
  have hOrder (z : V) : Semiformula.Evalm V (z :> c :> e) ε
      (ρ.subst (Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ))))) ↔
        Semiformula.Evalm V (c :> z :> e) ε ρ := by
    rw [Semiformula.eval_substs]
    have he : (fun i : Fin (n+2) ↦
        ((Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ))) :
          Fin (n+2) → Semiterm ℒₛₑₜ ξ (n+2)) i).valm V
          (z :> c :> e) ε) = (c :> z :> e) := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
    rw [he]
  simp only [levyMinimumFormula,LogicalConnective.HomClass.map_and,
    eval_membershipBall,LogicalConnective.HomClass.map_imply,
    LogicalConnective.HomClass.map_or,hFiber,hOrder,Semiformula.eval_rel₂,
    Semiterm.val_bShift,Semiterm.val_bvar]
  rfl

variable [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedLeastFiberGraph (c y f D R : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedLeastFiberGraph c y f D R) ↔
      IsLeastFiberCode (R.valm V e ε) (D.valm V e ε) (f.valm V e ε)
        (c.valm V e ε) (y.valm V e ε) := by
  simp only [boundedLeastFiberGraph,IsLeastFiberCode,LogicalConnective.HomClass.map_and,
    eval_boundedPairMemGraph_iff,eval_membershipBall,LogicalConnective.HomClass.map_imply,
    LogicalConnective.HomClass.map_or,Semiformula.eval_rel₂,Semiterm.val_bShift,
    Semiterm.val_bvar]
  rfl

theorem eval_boundedLeastFiberLtGraph (x y f D R : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedLeastFiberLtGraph x y f D R) ↔
      orderedImageLt (R.valm V e ε) (D.valm V e ε) (f.valm V e ε)
        (x.valm V e ε) (y.valm V e ε) := by
  simp [boundedLeastFiberLtGraph,eval_boundedLeastFiberGraph,orderedImageLt]

theorem eval_boundedOrderedImageGraph_rows (P R D f B : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedOrderedImageGraph P R D f B) ↔
      (∀ p ∈ P.valm V e ε, ∃ x ∈ B.valm V e ε, ∃ y ∈ B.valm V e ε,
        p = ⟨x,y⟩ₖ ∧ orderedImageLt (R.valm V e ε) (D.valm V e ε) (f.valm V e ε) x y) ∧
      ∀ x ∈ B.valm V e ε, ∀ y ∈ B.valm V e ε,
        orderedImageLt (R.valm V e ε) (D.valm V e ε) (f.valm V e ε) x y →
          ⟨x,y⟩ₖ ∈ P.valm V e ε := by
  simp [boundedOrderedImageGraph,eval_boundedLeastFiberLtGraph,eval_boundedKPairGraph_iff]

/-- Supplied range bounds yield the exact native order, on all raw inputs.
In particular malformed rows in an alleged output are not ignored. -/
theorem eval_boundedOrderedImageGraph (P R D f B : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) (hB : B.valm V e ε = range (f.valm V e ε)) :
    Semiformula.Evalm V e ε (boundedOrderedImageGraph P R D f B) ↔
      P.valm V e ε = orderedImageOrder (R.valm V e ε) (D.valm V e ε) (f.valm V e ε) := by
  rw [eval_boundedOrderedImageGraph_rows]
  constructor
  · rintro ⟨hRows,hTotal⟩
    apply mem_ext
    intro p
    constructor
    · intro hp
      obtain ⟨x,hx,y,hy,rfl,hlt⟩ := hRows p hp
      exact kpair_mem_orderedImageOrder.mpr ⟨hB ▸ hx,hB ▸ hy,hlt⟩
    · intro hp
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp
        (orderedImageOrder_subset_prod _ _ _ p hp)
      exact hTotal x (hB.symm ▸ hx) y (hB.symm ▸ hy)
        (kpair_mem_orderedImageOrder.mp hp).2.2
  · intro hP
    rw [hP]
    constructor
    · intro p hp
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp
        (orderedImageOrder_subset_prod _ _ _ p hp)
      exact ⟨x,hB.symm ▸ hx,y,hB.symm ▸ hy,rfl,
        (kpair_mem_orderedImageOrder.mp hp).2.2⟩
    · intro x hx y hy hlt
      exact kpair_mem_orderedImageOrder.mpr ⟨hB ▸ hx,hB ▸ hy,hlt⟩

theorem eval_orderedImageOrderFormula (e : Fin 4 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε orderedImageOrderFormula ↔
      e 0 = orderedImageOrder (e 1) (e 2) (e 3) := by
  rw [orderedImageOrderFormula,Semiformula.eval_ex]
  constructor
  · rintro ⟨B,h⟩
    obtain ⟨hRange,hOrder⟩ := (LogicalConnective.HomClass.map_and _ _ _).mp h
    have hRange := (eval_boundedRangeGraph_iff #0 #4 (B :> e) ε).mp hRange
    exact (eval_boundedOrderedImageGraph #1 #2 #3 #4 #0 (B :> e) ε hRange).mp hOrder
  · intro h
    refine ⟨range (e 3),?_⟩
    exact ⟨(eval_boundedRangeGraph_iff #0 #4 (range (e 3) :> e) ε).mpr rfl,
      (eval_boundedOrderedImageGraph #1 #2 #3 #4 #0 (range (e 3) :> e) ε rfl).mpr h⟩

/-- Local correctness only needs the specific range witness to exist in
the carrier. The carrier need not satisfy any axioms of set theory. -/
theorem evalInSet_orderedImageOrderFormula {M : V} (hTrans : IsTransitive M)
    (e : Fin 4 → V) (he : ∀ i, e i ∈ M) (hRange : range (e 3) ∈ M) :
    evalInSet M e Empty.elim orderedImageOrderFormula ↔
      e 0 = orderedImageOrder (e 1) (e 2) (e 3) := by
  have hMatrix : IsMembershipBounded
      (boundedRangeGraph (#0 : Semiterm ℒₛₑₜ Empty 5) #4 ⋏
        boundedOrderedImageGraph #1 #2 #3 #4 #0) :=
    .and (boundedRangeGraph_membershipBounded _ _)
      (boundedOrderedImageGraph_membershipBounded _ _ _ _ _)
  have hAbs (B : V) (hB : B ∈ M) := hMatrix.evalInSet_iff
    (fun a ha b hb ↦ hTrans.transitive a ha b hb) (B :> e) Empty.elim
    (Fin.cases hB he) (fun i ↦ nomatch i)
  rw [orderedImageOrderFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨B,hB,h⟩
    apply (eval_orderedImageOrderFormula e Empty.elim).mp
    exact ⟨B,(hAbs B hB).mp h⟩
  · intro h
    refine ⟨range (e 3),hRange,(hAbs _ hRange).mpr ?_⟩
    exact ⟨(eval_boundedRangeGraph_iff #0 #4 (range (e 3) :> e) Empty.elim).mpr rfl,
      (eval_boundedOrderedImageGraph #1 #2 #3 #4 #0
        (range (e 3) :> e) Empty.elim rfl).mpr h⟩

theorem orderedImageOrderFormula_singleValued :
    ZFFormulaSingleValued.{0,v} orderedImageOrderFormula := by
  intro V _ _ _ _ e ε P Q hP hQ
  exact ((eval_orderedImageOrderFormula (P :> e) ε).mp hP).trans
    ((eval_orderedImageOrderFormula (Q :> e) ε).mp hQ).symm

theorem orderedImageOrderFormula_total : ZFFormulaTotal.{0,v} orderedImageOrderFormula := by
  intro V _ _ _ _ e ε
  refine ⟨orderedImageOrder (e 0) (e 1) (e 2),?_⟩
  exact (eval_orderedImageOrderFormula _ ε).mpr rfl

theorem orderedImageOrderFormula_deltaOne :
    IsLevyFormula.{0,v} 𝚺 1 orderedImageOrderFormula ∧
      IsLevyFormula.{0,v} 𝚷 1 orderedImageOrderFormula :=
  orderedImageOrderFormula_sigmaOne.graph_isDelta
    orderedImageOrderFormula_singleValued orderedImageOrderFormula_total

end LO.FirstOrder.SetTheory
