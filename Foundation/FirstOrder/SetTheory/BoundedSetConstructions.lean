module

public import Foundation.FirstOrder.SetTheory.MembershipBoundedRewriting

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Direct bounded graph builders accept actual membership-language
terms. They do not use formula-as-function notation, whose graph-call
wrappers would introduce unbounded quantifiers. -/
def boundedDoubletonGraph {ξ : Type*} {n : ℕ}
    (z x y : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  Semiformula.rel Language.Set.Rel.mem ![x, z] ⋏
    (Semiformula.rel Language.Set.Rel.mem ![y, z] ⋏
      membershipBall z
        (Semiformula.rel Language.Set.Rel.eq ![#0, Rew.bShift x] ⋎
          Semiformula.rel Language.Set.Rel.eq ![#0, Rew.bShift y]))

def boundedSingletonGraph {ξ : Type*} {n : ℕ}
    (z x : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedDoubletonGraph z x x

def boundedInsertGraph {ξ : Type*} {n : ℕ}
    (z x y : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  Semiformula.rel Language.Set.Rel.mem ![x, z] ⋏
    (membershipBall y (Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift z]) ⋏
      membershipBall z
        (Semiformula.rel Language.Set.Rel.eq ![#0, Rew.bShift x] ⋎
          Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift y]))

/-- Both intermediate pair components are bounded by the output z.
No external carrier or power-set witness is needed. -/
def boundedKPairGraph {ξ : Type*} {n : ℕ}
    (z x y : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex z (membershipBex (Rew.bShift z)
    (boundedSingletonGraph #1 (Rew.bShift (Rew.bShift x)) ⋏
      (boundedDoubletonGraph #0 (Rew.bShift (Rew.bShift x)) (Rew.bShift (Rew.bShift y)) ⋏
        boundedDoubletonGraph (Rew.bShift (Rew.bShift z)) #1 #0)))

theorem boundedDoubletonGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (z x y : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedDoubletonGraph z x y) :=
  .and (.rel _ _) (.and (.rel _ _) (.ball z (.or (.rel _ _) (.rel _ _))))

theorem boundedSingletonGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (z x : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedSingletonGraph z x) :=
  boundedDoubletonGraph_membershipBounded z x x

theorem boundedInsertGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (z x y : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInsertGraph z x y) :=
  .and (.rel _ _) (.and (.ball y (.rel _ _)) (.ball z (.or (.rel _ _) (.rel _ _))))

theorem boundedKPairGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (z x y : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedKPairGraph z x y) :=
  .bex z (.bex (Rew.bShift z)
    (.and (boundedSingletonGraph_membershipBounded _ _)
      (.and (boundedDoubletonGraph_membershipBounded _ _ _)
        (boundedDoubletonGraph_membershipBounded _ _ _))))

/-- Fixed output-first graphs. These are new genuinely bounded formulas,
not boundedness claims about the old unbounded graph definitions. -/
def boundedDoubleton : Semisentence ℒₛₑₜ 3 := boundedDoubletonGraph #0 #1 #2

def boundedSingleton : Semisentence ℒₛₑₜ 2 := boundedSingletonGraph #0 #1

def boundedInsert : Semisentence ℒₛₑₜ 3 := boundedInsertGraph #0 #1 #2

def boundedKPair : Semisentence ℒₛₑₜ 3 := boundedKPairGraph #0 #1 #2

theorem boundedDoubleton_membershipBounded : IsMembershipBounded boundedDoubleton :=
  boundedDoubletonGraph_membershipBounded _ _ _

theorem boundedSingleton_membershipBounded : IsMembershipBounded boundedSingleton :=
  boundedSingletonGraph_membershipBounded _ _

theorem boundedInsert_membershipBounded : IsMembershipBounded boundedInsert :=
  boundedInsertGraph_membershipBounded _ _ _

theorem boundedKPair_membershipBounded : IsMembershipBounded boundedKPair :=
  boundedKPairGraph_membershipBounded _ _ _

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedDoubletonGraph_iff {ξ : Type*} {n : ℕ}
    (z x y : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedDoubletonGraph z x y) ↔
      z.valm V e ε = doubleton (x.valm V e ε) (y.valm V e ε) := by
  have hEval : Semiformula.Evalm V e ε (boundedDoubletonGraph z x y) ↔
      x.valm V e ε ∈ z.valm V e ε ∧ y.valm V e ε ∈ z.valm V e ε ∧
        ∀ w ∈ z.valm V e ε, w = x.valm V e ε ∨ w = y.valm V e ε := by
    simp [boundedDoubletonGraph, eval_membershipBall]
    rfl
  rw [hEval]
  constructor
  · rintro ⟨hx, hy, hBound⟩
    apply mem_ext_iff.mpr
    intro w
    rw [mem_doubleton_iff]
    constructor
    · exact hBound w
    · rintro (rfl | rfl)
      · exact hx
      · exact hy
  · intro h
    rw [h]
    simp

theorem eval_boundedSingletonGraph_iff {ξ : Type*} {n : ℕ}
    (z x : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedSingletonGraph z x) ↔
      z.valm V e ε = ({x.valm V e ε} : V) := by
  simpa only [boundedSingletonGraph, singleton_def] using
    eval_boundedDoubletonGraph_iff z x x e ε

theorem eval_boundedInsertGraph_iff {ξ : Type*} {n : ℕ}
    (z x y : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInsertGraph z x y) ↔
      z.valm V e ε = insert (x.valm V e ε) (y.valm V e ε) := by
  have hEval : Semiformula.Evalm V e ε (boundedInsertGraph z x y) ↔
      x.valm V e ε ∈ z.valm V e ε ∧
        (∀ w ∈ y.valm V e ε, w ∈ z.valm V e ε) ∧
        ∀ w ∈ z.valm V e ε, w = x.valm V e ε ∨ w ∈ y.valm V e ε := by
    simp [boundedInsertGraph, eval_membershipBall]
    rfl
  rw [hEval]
  constructor
  · rintro ⟨hx, hSub, hBound⟩
    apply mem_ext_iff.mpr
    intro w
    rw [mem_insert]
    constructor
    · exact hBound w
    · rintro (rfl | hw)
      · exact hx
      · exact hSub w hw
  · intro h
    rw [h]
    refine ⟨mem_insert.mpr (Or.inl rfl), ?_, ?_⟩
    · intro w hw
      exact mem_insert.mpr (Or.inr hw)
    · intro w hw
      exact mem_insert.mp hw

theorem eval_boundedKPairGraph_iff {ξ : Type*} {n : ℕ}
    (z x y : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedKPairGraph z x y) ↔
      z.valm V e ε = ⟨x.valm V e ε, y.valm V e ε⟩ₖ := by
  have hEval : Semiformula.Evalm V e ε (boundedKPairGraph z x y) ↔
      ∃ s ∈ z.valm V e ε, ∃ t ∈ z.valm V e ε,
        s = ({x.valm V e ε} : V) ∧
        t = doubleton (x.valm V e ε) (y.valm V e ε) ∧
        z.valm V e ε = doubleton s t := by
    simp [boundedKPairGraph, eval_membershipBex, eval_boundedSingletonGraph_iff,
      eval_boundedDoubletonGraph_iff]
  rw [hEval]
  constructor
  · rintro ⟨s, _hs, t, _ht, hs, ht, hEq⟩
    rw [hs, ht] at hEq
    simpa [kpair, ← pair_eq_doubleton] using hEq
  · intro h
    refine ⟨{x.valm V e ε}, ?_, doubleton (x.valm V e ε) (y.valm V e ε), ?_,
      rfl, rfl, ?_⟩
    · simp [h, kpair]
    · simp [h, kpair, ← pair_eq_doubleton]
    · simpa [kpair, ← pair_eq_doubleton] using h

theorem eval_boundedDoubleton_iff (e : Fin 3 → V) :
    V ⊧/e boundedDoubleton ↔ e 0 = doubleton (e 1) (e 2) :=
  eval_boundedDoubletonGraph_iff #0 #1 #2 e Empty.elim

theorem eval_boundedSingleton_iff (e : Fin 2 → V) :
    V ⊧/e boundedSingleton ↔ e 0 = ({e 1} : V) :=
  eval_boundedSingletonGraph_iff #0 #1 e Empty.elim

theorem eval_boundedInsert_iff (e : Fin 3 → V) :
    V ⊧/e boundedInsert ↔ e 0 = insert (e 1) (e 2) :=
  eval_boundedInsertGraph_iff #0 #1 #2 e Empty.elim

theorem eval_boundedKPair_iff (e : Fin 3 → V) :
    V ⊧/e boundedKPair ↔ e 0 = ⟨e 1, e 2⟩ₖ :=
  eval_boundedKPairGraph_iff #0 #1 #2 e Empty.elim

instance boundedDoubleton.defined :
    ℒₛₑₜ-function₂[V] doubleton via boundedDoubleton :=
  ⟨eval_boundedDoubleton_iff⟩

instance boundedSingleton.defined :
    ℒₛₑₜ-function₁[V] singleton via boundedSingleton :=
  ⟨eval_boundedSingleton_iff⟩

instance boundedInsert.defined :
    ℒₛₑₜ-function₂[V] insert via boundedInsert :=
  ⟨eval_boundedInsert_iff⟩

instance boundedKPair.defined :
    ℒₛₑₜ-function₂[V] kpair via boundedKPair :=
  ⟨eval_boundedKPair_iff⟩

end LO.FirstOrder.SetTheory

