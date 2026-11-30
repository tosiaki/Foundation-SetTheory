module

public import Foundation.FirstOrder.SetTheory.LevyGodelClosure
public import Foundation.FirstOrder.SetTheory.BoundedSetNaturals
public import Foundation.FirstOrder.SetTheory.LevyUniformFunctionClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory

private theorem closureMatrixConj_bounded (p : Fin m → Semiformula ℒₛₑₜ ξ n)
    (hp : ∀ i, IsMembershipBounded (p i)) : IsMembershipBounded (Matrix.conj p) := by
  induction m with
  | zero => exact .verum
  | succ m ih => exact .and (hp 0) (ih (fun i ↦ p i.succ) (fun i ↦ hp i.succ))

private theorem closureMatrixDisj_bounded (p : Fin m → Semiformula ℒₛₑₜ ξ n)
    (hp : ∀ i, IsMembershipBounded (p i)) : IsMembershipBounded (Matrix.disj p) := by
  induction m with
  | zero => exact .falsum
  | succ m ih => exact .or (hp 0) (ih (fun i ↦ p i.succ) (fun i ↦ hp i.succ))

/-- An intrinsic bounded name for native omega: its members are naturals,
it contains zero, and it is closed under the actual successor graph. -/
def boundedOmegaGraph (W : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall W (boundedNaturalGraph #0) ⋏
    (membershipBex W (boundedNumeralGraph 0 #0) ⋏
      membershipBall W (membershipBex (Rew.bShift W) (boundedInsertGraph #0 #1 #1)))

theorem boundedOmegaGraph_membershipBounded (W : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedOmegaGraph W) :=
  .and (.ball W (boundedNaturalGraph_membershipBounded #0))
    (.and (.bex W (boundedNumeralGraph_membershipBounded 0 #0))
      (.ball W (.bex _ (boundedInsertGraph_membershipBounded _ _ _))))

/-- Membership in one simultaneous primitive closure step. Every input
is bounded by the previous stage; the primitive selector is fixed finite syntax. -/
def boundedGodelClosureMember (S z : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  .rel Language.Set.Rel.mem ![z,S] ⋎
    (membershipBex S (membershipBex (Rew.bShift S)
      (Matrix.disj fun i : Fin 5 ↦ boundedGodelBinaryGraph i (boundedLiftTerm 2 z) #1 #0)) ⋎
    membershipBex S
      (Matrix.disj fun i : Fin 5 ↦ boundedGodelUnaryGraph i (Rew.bShift z) #0))

theorem boundedGodelClosureMember_membershipBounded (S z : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelClosureMember S z) :=
  .or (.rel _ _) (.or
    (.bex S (.bex _ (closureMatrixDisj_bounded _
      (fun i ↦ boundedGodelBinaryGraph_membershipBounded i _ _ _))))
    (.bex S (closureMatrixDisj_bounded _
      (fun i ↦ boundedGodelUnaryGraph_membershipBounded i _ _))))

/-- Exact equality to a simultaneous step is Delta-zero. Besides excluding
junk outputs, it requires every primitive result on every old input tuple. -/
def boundedGodelClosureStepGraph (T S : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBall T (boundedGodelClosureMember (Rew.bShift S) #0) ⋏
    (membershipBall S (.rel Language.Set.Rel.mem ![#0,Rew.bShift T]) ⋏
      ((Matrix.conj fun i : Fin 5 ↦ membershipBall S (membershipBall (Rew.bShift S)
        (membershipBex (boundedLiftTerm 2 T) (boundedGodelBinaryGraph i #0 #2 #1)))) ⋏
      (Matrix.conj fun i : Fin 5 ↦ membershipBall S
        (membershipBex (Rew.bShift T) (boundedGodelUnaryGraph i #0 #1)))))

theorem boundedGodelClosureStepGraph_membershipBounded (T S : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelClosureStepGraph T S) :=
  .and (.ball T (boundedGodelClosureMember_membershipBounded _ _))
    (.and (.ball S (.rel _ _)) (.and
      (closureMatrixConj_bounded _ (fun i ↦ .ball S (.ball _
        (.bex _ (boundedGodelBinaryGraph_membershipBounded i _ _ _)))))
      (closureMatrixConj_bounded _ (fun i ↦ .ball S
        (.bex _ (boundedGodelUnaryGraph_membershipBounded i _ _))))))

section Semantics
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedOmegaGraph (W : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedOmegaGraph W) ↔ W.valm V e ε = (ω : V) := by
  have hRaw : Semiformula.Evalm V e ε (boundedOmegaGraph W) ↔
      (∀ x ∈ W.valm V e ε, x ∈ (ω : V)) ∧
        (∃ x ∈ W.valm V e ε, x = (0 : V)) ∧
        ∀ x ∈ W.valm V e ε, ∃ y ∈ W.valm V e ε, y = succ x := by
    simp only [boundedOmegaGraph, LogicalConnective.HomClass.map_and,
      eval_membershipBall, eval_membershipBex, eval_boundedNaturalGraph_iff,
      eval_boundedNumeralGraph_iff, eval_boundedInsertGraph_iff,
      Semiterm.val_bShift, Semiterm.val_bvar]
    rfl
  rw [hRaw]
  constructor
  · rintro ⟨hSub, ⟨z,hz,rfl⟩, hSucc⟩
    apply subset_antisymm hSub
    apply naturalNumber_induction (P := fun x ↦ x ∈ W.valm V e ε) (by definability) hz
    intro x _ hx
    obtain ⟨y,hy,rfl⟩ := hSucc x hx
    exact hy
  · intro h
    rw [h]
    exact ⟨fun _ hx ↦ hx, ⟨0,zero_mem_ω,rfl⟩,
      fun x hx ↦ ⟨succ x,ω_succ_closed hx,rfl⟩⟩

theorem eval_boundedGodelClosureMember (S z : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelClosureMember S z) ↔
      IsGodelClosureStepMember (S.valm V e ε) (z.valm V e ε) := by
  have hLift (a b : V) :
      (boundedLiftTerm 2 z).valm V (b :> a :> e) ε = z.valm V e ε :=
    eval_boundedLiftTerm 2 ![b,a] e ε z
  simp only [boundedGodelClosureMember, IsGodelClosureStepMember,
    IsGodelBinaryOutput, IsGodelUnaryOutput, LogicalConnective.HomClass.map_or,
    eval_membershipBex, Matrix.disj_hom_prop, eval_boundedGodelBinaryGraph,
    eval_boundedGodelUnaryGraph, hLift, Semiterm.val_bShift, Semiterm.val_bvar,
    Semiformula.eval_rel₂]
  rfl

variable [V ⊧ₘ* 𝗭𝗙]

theorem eval_boundedGodelClosureStepGraph (T S : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelClosureStepGraph T S) ↔
      T.valm V e ε = godelClosureStep (S.valm V e ε) := by
  have hLift (a b : V) :
      (boundedLiftTerm 2 T).valm V (b :> a :> e) ε = T.valm V e ε :=
    eval_boundedLiftTerm 2 ![b,a] e ε T
  have hBinary (i : Fin 5) : Semiformula.Evalm V e ε
      (membershipBall S (membershipBall (Rew.bShift S)
        (membershipBex (boundedLiftTerm 2 T) (boundedGodelBinaryGraph i #0 #2 #1)))) ↔
      ∀ a ∈ S.valm V e ε, ∀ b ∈ S.valm V e ε,
        godelBinaryOperation i a b ∈ T.valm V e ε := by
    simp [eval_membershipBall, eval_membershipBex, eval_boundedGodelBinaryGraph,
      hLift, Matrix.cons_val_one]
  have hUnary (i : Fin 5) : Semiformula.Evalm V e ε
      (membershipBall S (membershipBex (Rew.bShift T) (boundedGodelUnaryGraph i #0 #1))) ↔
      ∀ a ∈ S.valm V e ε, godelUnaryOperation i a ∈ T.valm V e ε := by
    simp [eval_membershipBall, eval_membershipBex, eval_boundedGodelUnaryGraph,
      Matrix.cons_val_one]
  have hRaw : Semiformula.Evalm V e ε (boundedGodelClosureStepGraph T S) ↔
      (∀ z ∈ T.valm V e ε, IsGodelClosureStepMember (S.valm V e ε) z) ∧
      (∀ z ∈ S.valm V e ε, z ∈ T.valm V e ε) ∧
      (∀ i : Fin 5, ∀ a ∈ S.valm V e ε, ∀ b ∈ S.valm V e ε,
        godelBinaryOperation i a b ∈ T.valm V e ε) ∧
      ∀ i : Fin 5, ∀ a ∈ S.valm V e ε, godelUnaryOperation i a ∈ T.valm V e ε := by
    simp only [boundedGodelClosureStepGraph, LogicalConnective.HomClass.map_and,
      Matrix.conj_hom_prop, hBinary, hUnary, eval_membershipBall,
      eval_boundedGodelClosureMember, Semiterm.val_bShift, Semiterm.val_bvar,
      Semiformula.eval_rel₂]
    rfl
  rw [hRaw, mem_ext_iff]
  constructor
  · rintro ⟨hOut,hOld,hBinary,hUnary⟩ z
    rw [mem_godelClosureStep]
    refine ⟨hOut z, ?_⟩
    intro hz
    rcases hz with hz | ⟨a,ha,b,hb,i,rfl⟩ | ⟨a,ha,i,rfl⟩
    · exact hOld z hz
    · exact hBinary i a ha b hb
    · exact hUnary i a ha
  · intro h
    refine ⟨fun z hz ↦ mem_godelClosureStep.mp ((h z).mp hz), ?_, ?_, ?_⟩
    · intro z hz
      exact (h z).mpr (subset_godelClosureStep _ z hz)
    · intro i a ha b hb
      exact (h _).mpr (godelBinaryOperation_mem_step i ha hb)
    · intro i a ha
      exact (h _).mpr (godelUnaryOperation_mem_step i ha)

end Semantics

/-- A whole native-omega history, with explicit omega and range bounds.
Only members of these sets are used to check the initial and next stages. -/
def boundedGodelClosureHistoryGraph (f X W R : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedFunctionGraph f W R ⋏
    (membershipBex W (boundedNumeralGraph 0 #0 ⋏
      boundedValueGraph (Rew.bShift X) (Rew.bShift f) #0) ⋏
    membershipBall W (membershipBex (Rew.bShift W)
      (boundedInsertGraph #0 #1 #1 ⋏
        membershipBex (boundedLiftTerm 2 R)
          (boundedValueGraph #0 (boundedLiftTerm 3 f) #2 ⋏
            membershipBex (boundedLiftTerm 3 R)
              (boundedValueGraph #0 (boundedLiftTerm 4 f) #2 ⋏
                boundedGodelClosureStepGraph #0 #1)))))

theorem boundedGodelClosureHistoryGraph_membershipBounded
    (f X W R : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelClosureHistoryGraph f X W R) :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.and (.bex W (.and (boundedNumeralGraph_membershipBounded 0 #0)
      (boundedValueGraph_membershipBounded _ _ _)))
      (.ball W (.bex _ (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.bex _ (.and (boundedValueGraph_membershipBounded _ _ _)
          (.bex _ (.and (boundedValueGraph_membershipBounded _ _ _)
            (boundedGodelClosureStepGraph_membershipBounded _ _)))))))))

/-- The bounded part of the whole-hull graph. The explicit range is
both the history's value bound and the argument of its final union. -/
def boundedGodelClosureWitnessGraph (Y X W R f : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedOmegaGraph W ⋏ (boundedRangeGraph R f ⋏
    (boundedGodelClosureHistoryGraph f X W R ⋏ boundedSUnionGraph Y R))

theorem boundedGodelClosureWitnessGraph_membershipBounded
    (Y X W R f : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelClosureWitnessGraph Y X W R f) :=
  .and (boundedOmegaGraph_membershipBounded _)
    (.and (boundedRangeGraph_membershipBounded _ _)
      (.and (boundedGodelClosureHistoryGraph_membershipBounded _ _ _ _)
        (boundedSUnionGraph_membershipBounded _ _)))

/-- One fixed formula for the whole simultaneous Gödel hull. Its only
unbounded witnesses are omega, the range, and the complete history graph. -/
def godelClosureFormula : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ (∃⁰ (∃⁰ (boundedGodelClosureWitnessGraph #3 #4 #2 #1 #0)))

section HistorySemantics
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem eval_boundedGodelClosureHistoryGraph (f X W R : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) (hW : W.valm V e ε = (ω : V)) :
    Semiformula.Evalm V e ε (boundedGodelClosureHistoryGraph f X W R) ↔
      f.valm V e ε ∈ R.valm V e ε ^ (ω : V) ∧
        (f.valm V e ε) ‘ (0 : V) = X.valm V e ε ∧
        ∀ m ∈ (ω : V), (f.valm V e ε) ‘ (succ m) =
          godelClosureStep ((f.valm V e ε) ‘ m) := by
  have hLift2 (a b : V) :
      (boundedLiftTerm 2 R).valm V (b :> a :> e) ε = R.valm V e ε :=
    eval_boundedLiftTerm 2 ![b,a] e ε R
  have hLift3 (a b c : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 3 t).valm V (c :> b :> a :> e) ε = t.valm V e ε :=
    eval_boundedLiftTerm 3 ![c,b,a] e ε t
  have hLift4 (a b c d : V) :
      (boundedLiftTerm 4 f).valm V (d :> c :> b :> a :> e) ε = f.valm V e ε :=
    eval_boundedLiftTerm 4 ![d,c,b,a] e ε f
  have hRaw : Semiformula.Evalm V e ε (boundedGodelClosureHistoryGraph f X W R) ↔
      f.valm V e ε ∈ R.valm V e ε ^ W.valm V e ε ∧
      (∃ z ∈ W.valm V e ε, z = (0 : V) ∧ X.valm V e ε = (f.valm V e ε) ‘ z) ∧
      ∀ m ∈ W.valm V e ε, ∃ s ∈ W.valm V e ε, s = succ m ∧
        ∃ a ∈ R.valm V e ε, a = (f.valm V e ε) ‘ m ∧
          ∃ b ∈ R.valm V e ε, b = (f.valm V e ε) ‘ s ∧ b = godelClosureStep a := by
    simp only [boundedGodelClosureHistoryGraph, LogicalConnective.HomClass.map_and,
      eval_boundedFunctionGraph_iff, eval_membershipBex, eval_membershipBall,
      eval_boundedNumeralGraph_iff, eval_boundedValueGraph_iff,
      eval_boundedInsertGraph_iff, eval_boundedGodelClosureStepGraph,
      Semiterm.val_bShift, Semiterm.val_bvar, hLift2, hLift3, hLift4]
    rfl
  rw [hRaw, hW]
  constructor
  · rintro ⟨hf,⟨z,hz,rfl,hZero⟩,hNext⟩
    refine ⟨hf,hZero.symm,?_⟩
    intro m hm
    obtain ⟨s,hs,rfl,a,ha,rfl,b,hb,rfl,hStep⟩ := hNext m hm
    exact hStep
  · rintro ⟨hf,hZero,hNext⟩
    refine ⟨hf,⟨0,zero_mem_ω,rfl,hZero.symm⟩,?_⟩
    intro m hm
    exact ⟨succ m,ω_succ_closed hm,rfl,
      (f.valm V e ε) ‘ m,range_subset_of_mem_function hf _ (value_mem_range hf hm),rfl,
      (f.valm V e ε) ‘ (succ m),
        range_subset_of_mem_function hf _ (value_mem_range hf (ω_succ_closed hm)),rfl,hNext m hm⟩

theorem eval_boundedGodelClosureWitnessGraph (Y X W R f : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelClosureWitnessGraph Y X W R f) ↔
      W.valm V e ε = (ω : V) ∧ R.valm V e ε = range (f.valm V e ε) ∧
        (f.valm V e ε ∈ R.valm V e ε ^ (ω : V) ∧
          (f.valm V e ε) ‘ (0 : V) = X.valm V e ε ∧
          ∀ m ∈ (ω : V), (f.valm V e ε) ‘ (succ m) =
            godelClosureStep ((f.valm V e ε) ‘ m)) ∧
        Y.valm V e ε = ⋃ˢ (R.valm V e ε) := by
  simp only [boundedGodelClosureWitnessGraph, LogicalConnective.HomClass.map_and,
    eval_boundedOmegaGraph, eval_boundedRangeGraph_iff, eval_boundedSUnionGraph_iff]
  constructor
  · rintro ⟨hW,hR,hHistory,hY⟩
    exact ⟨hW,hR,(eval_boundedGodelClosureHistoryGraph f X W R e ε hW).mp hHistory,hY⟩
  · rintro ⟨hW,hR,hHistory,hY⟩
    exact ⟨hW,hR,(eval_boundedGodelClosureHistoryGraph f X W R e ε hW).mpr hHistory,hY⟩

/-- Exact semantics of the fixed literal formula, including arbitrary
native omega indices in a possibly nonstandard ambient model. -/
theorem eval_godelClosureFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε godelClosureFormula ↔ e 0 = godelClosure (e 1) := by
  have hRaw : Semiformula.Evalm V e ε godelClosureFormula ↔
      ∃ W R f : V, W = (ω : V) ∧ R = range f ∧
        (f ∈ R ^ (ω : V) ∧ f ‘ (0 : V) = e 1 ∧
          ∀ m ∈ (ω : V), f ‘ (succ m) = godelClosureStep (f ‘ m)) ∧
        e 0 = ⋃ˢ R := by
    simp only [godelClosureFormula, Semiformula.eval_ex,
      eval_boundedGodelClosureWitnessGraph, Semiterm.val_bvar]
    rfl
  rw [hRaw]
  constructor
  · rintro ⟨W,R,f,hW,rfl,⟨hf,hZero,hNext⟩,hY⟩
    have hIteration : IsOmegaClassIteration godelClosureStep (e 1) f :=
      ⟨IsFunction.of_mem hf,domain_eq_of_mem_function hf,hZero,hNext⟩
    have hfEq := hIteration.unique (godelClosureStages_spec (e 1))
    rw [hfEq] at hY
    exact hY
  · intro hY
    let f := godelClosureStages (e 1)
    have hSpec := godelClosureStages_spec (e 1)
    letI := hSpec.1
    have hf : f ∈ range f ^ (ω : V) := by
      rw [← hSpec.2.1]
      exact IsFunction.mem_function f
    exact ⟨ω,range f,f,rfl,rfl,⟨hf,hSpec.2.2.1,hSpec.2.2.2⟩,hY⟩

end HistorySemantics

universe v

theorem godelClosureFormula_sigmaOne : IsLevyFormula.{0,v} 𝚺 1 godelClosureFormula := by
  have hBound : IsMembershipBounded
      (boundedGodelClosureWitnessGraph (#3 : Semiterm ℒₛₑₜ Empty 5) #4 #2 #1 #0) :=
    boundedGodelClosureWitnessGraph_membershipBounded _ _ _ _ _
  exact (IsLevyFormula.of_bounded 𝚷 hBound).sigma.exs.exs

theorem godelClosureFormula_singleValued : ZFFormulaSingleValued.{0,v} godelClosureFormula := by
  intro V _ _ _ _ e ε y z hy hz
  have hyEq := (eval_godelClosureFormula (y :> e) ε).mp hy
  have hzEq := (eval_godelClosureFormula (z :> e) ε).mp hz
  exact hyEq.trans hzEq.symm

theorem godelClosureFormula_total : ZFFormulaTotal.{0,v} godelClosureFormula := by
  intro V _ _ _ _ e ε
  refine ⟨godelClosure (e 0),?_⟩
  exact (eval_godelClosureFormula (godelClosure (e 0) :> e) ε).mpr rfl

/-- The graph has both uniform complexity classifications. This does not
assert that a whole hull belongs to an arbitrary limit constructible stage. -/
theorem godelClosureFormula_deltaOne :
    IsLevyFormula.{0,v} 𝚺 1 godelClosureFormula ∧ IsLevyFormula.{0,v} 𝚷 1 godelClosureFormula :=
  godelClosureFormula_sigmaOne.graph_isDelta
    godelClosureFormula_singleValued godelClosureFormula_total

end LO.FirstOrder.SetTheory
