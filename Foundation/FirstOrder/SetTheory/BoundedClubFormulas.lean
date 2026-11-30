module

public import Foundation.FirstOrder.SetTheory.BoundedSetPredicates
public import Foundation.FirstOrder.SetTheory.BoundedSetEvaluation
public import Foundation.FirstOrder.SetTheory.MembershipBoundedRewriting
public import Foundation.FirstOrder.SetTheory.OrdinalClub

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Membership-bounded limit-point predicate for ordinal subsets. -/
def boundedOrdinalLimitPointGraph {ξ : Type*} {n : ℕ}
    (A δ : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  (Rew.bind ![δ] Empty.elim ▹ IsOrdinal.dfn) ⋏
    (membershipBex δ ⊤ ⋏
      membershipBall δ
        (membershipBex (Rew.bShift A)
          (Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift (Rew.bShift δ)] ⋏
            Semiformula.rel Language.Set.Rel.mem ![#1, #0])))

/-- Membership-bounded closed-subset predicate on an ordinal. -/
def boundedClosedInOrdinalGraph {ξ : Type*} {n : ℕ}
    (A α : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  (Rew.bind ![α] Empty.elim ▹ IsOrdinal.dfn) ⋏
    (membershipBall A (Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift α]) ⋏
      membershipBall α
        (boundedOrdinalLimitPointGraph (Rew.bShift A) #0 ➝
          Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift A]))

/-- Membership-bounded unbounded-subset predicate on an ordinal. -/
def boundedUnboundedInOrdinalGraph {ξ : Type*} {n : ℕ}
    (A α : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  (Rew.bind ![α] Empty.elim ▹ IsOrdinal.dfn) ⋏
    (membershipBall A (Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift α]) ⋏
      membershipBall α
        (membershipBex (Rew.bShift A)
          (Semiformula.rel Language.Set.Rel.mem ![#1, #0])))

/-- Membership-bounded club predicate on an ordinal. -/
def boundedClubInOrdinalGraph {ξ : Type*} {n : ℕ}
    (A α : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedClosedInOrdinalGraph A α ⋏ boundedUnboundedInOrdinalGraph A α

def boundedClubInOrdinal : Semisentence ℒₛₑₜ 2 :=
  boundedClubInOrdinalGraph #0 #1

/-- Membership-bounded test for `a ∩ x ≠ y`, avoiding an unbounded intersection graph. -/
def boundedInterNeqGraph {ξ : Type*} {n : ℕ}
    (a x y : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex a
      (Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift x] ⋏
        Semiformula.nrel Language.Set.Rel.mem ![#0, Rew.bShift y]) ⋎
    membershipBex y
      (Semiformula.nrel Language.Set.Rel.mem ![#0, Rew.bShift a] ⋎
        Semiformula.nrel Language.Set.Rel.mem ![#0, Rew.bShift x])

theorem boundedOrdinalLimitPointGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (A δ : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedOrdinalLimitPointGraph A δ) :=
  .and (isOrdinal_membershipBounded.apply ![δ])
    (.and (.bex δ .verum) (.ball δ (.bex _ (.and (.rel _ _) (.rel _ _)))))

theorem boundedClosedInOrdinalGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (A α : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedClosedInOrdinalGraph A α) :=
  .and (isOrdinal_membershipBounded.apply ![α])
    (.and (.ball A (.rel _ _))
      (.ball α ((boundedOrdinalLimitPointGraph_membershipBounded _ _).imp (.rel _ _))))

theorem boundedUnboundedInOrdinalGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (A α : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedUnboundedInOrdinalGraph A α) :=
  .and (isOrdinal_membershipBounded.apply ![α])
    (.and (.ball A (.rel _ _)) (.ball α (.bex _ (.rel _ _))))

theorem boundedClubInOrdinalGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (A α : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedClubInOrdinalGraph A α) :=
  .and (boundedClosedInOrdinalGraph_membershipBounded A α)
    (boundedUnboundedInOrdinalGraph_membershipBounded A α)

theorem boundedClubInOrdinal_membershipBounded :
    IsMembershipBounded boundedClubInOrdinal :=
  boundedClubInOrdinalGraph_membershipBounded #0 #1

theorem boundedInterNeqGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (a x y : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInterNeqGraph a x y) :=
  .or (.bex a (.and (.rel _ _) (.nrel _ _)))
    (.bex y (.or (.nrel _ _) (.nrel _ _)))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedOrdinalLimitPointGraph_iff {ξ : Type*} {n : ℕ}
    (A δ : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedOrdinalLimitPointGraph A δ) ↔
      IsOrdinalLimitPoint (A.valm V e ε) (δ.valm V e ε) := by
  have hEval : Semiformula.Evalm V e ε (boundedOrdinalLimitPointGraph A δ) ↔
      IsOrdinal (δ.valm V e ε) ∧
        (∃ x, x ∈ δ.valm V e ε) ∧
        ∀ y ∈ δ.valm V e ε, ∃ x ∈ A.valm V e ε, x ∈ δ.valm V e ε ∧ y ∈ x := by
    simp [boundedOrdinalLimitPointGraph, Semiformula.eval_rew, Function.comp_def,
      Empty.eq_elim, Matrix.constant_eq_singleton]
    exact fun _ _ _ ↦ Iff.rfl
  rw [hEval, IsOrdinalLimitPoint]
  constructor
  · rintro ⟨hδ, ⟨x₀, hx₀⟩, hCof⟩
    refine ⟨hδ, ?_, subset_antisymm ?_ ?_⟩
    · simpa only [zero_def] using ne_empty_iff_isNonempty.mpr ⟨x₀, hx₀⟩
    · intro y hy
      obtain ⟨x, hx, hyx⟩ := mem_sUnion_iff.mp hy
      exact hδ.transitive x (mem_inter_iff.mp hx).2 y hyx
    · intro y hy
      obtain ⟨x, hxA, hxδ, hyx⟩ := hCof y hy
      exact mem_sUnion_iff.mpr ⟨x, mem_inter_iff.mpr ⟨hxA, hxδ⟩, hyx⟩
  · rintro ⟨hδ, hNe, hEq⟩
    obtain ⟨x₀, hx₀⟩ := ne_empty_iff_isNonempty.mp (by simpa only [zero_def] using hNe)
    refine ⟨hδ, ⟨x₀, hx₀⟩, ?_⟩
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_sUnion_iff.mp (hEq.symm ▸ hy)
    obtain ⟨hxA, hxδ⟩ := mem_inter_iff.mp hx
    exact ⟨x, hxA, hxδ, hyx⟩

theorem eval_boundedClosedInOrdinalGraph_iff {ξ : Type*} {n : ℕ}
    (A α : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedClosedInOrdinalGraph A α) ↔
      IsClosedInOrdinal (A.valm V e ε) (α.valm V e ε) := by
  simp [boundedClosedInOrdinalGraph, eval_boundedOrdinalLimitPointGraph_iff,
    Semiformula.eval_rew, Function.comp_def, Empty.eq_elim, Matrix.constant_eq_singleton,
    IsClosedInOrdinal, subset_def]
  exact fun _ ↦ Iff.rfl

theorem eval_boundedUnboundedInOrdinalGraph_iff {ξ : Type*} {n : ℕ}
    (A α : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedUnboundedInOrdinalGraph A α) ↔
      IsUnboundedInOrdinal (A.valm V e ε) (α.valm V e ε) := by
  have hEval : Semiformula.Evalm V e ε (boundedUnboundedInOrdinalGraph A α) ↔
      IsOrdinal (α.valm V e ε) ∧ A.valm V e ε ⊆ α.valm V e ε ∧
        ∀ y ∈ α.valm V e ε, ∃ x ∈ A.valm V e ε, y ∈ x := by
    simp [boundedUnboundedInOrdinalGraph, Semiformula.eval_rew, Function.comp_def,
      Empty.eq_elim, Matrix.constant_eq_singleton, subset_def]
    exact fun _ ↦ Iff.rfl
  rw [hEval, IsUnboundedInOrdinal, IsCofinal]
  constructor
  · rintro ⟨hα, hSub, hCof⟩
    refine ⟨hα, hSub, subset_antisymm ?_ ?_⟩
    · intro y hy
      obtain ⟨x, hx, hyx⟩ := mem_sUnion_iff.mp hy
      exact hα.transitive x (hSub x hx) y hyx
    · intro y hy
      obtain ⟨x, hx, hyx⟩ := hCof y hy
      exact mem_sUnion_iff.mpr ⟨x, hx, hyx⟩
  · rintro ⟨hα, hSub, hEq⟩
    refine ⟨hα, hSub, ?_⟩
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_sUnion_iff.mp (hEq.symm ▸ hy)
    exact ⟨x, hx, hyx⟩

theorem eval_boundedClubInOrdinalGraph_iff {ξ : Type*} {n : ℕ}
    (A α : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedClubInOrdinalGraph A α) ↔
      IsClubInOrdinal (A.valm V e ε) (α.valm V e ε) := by
  simp [boundedClubInOrdinalGraph, eval_boundedClosedInOrdinalGraph_iff,
    eval_boundedUnboundedInOrdinalGraph_iff, IsClubInOrdinal]

@[simp] theorem eval_boundedClubInOrdinal_iff (e : Fin 2 → V) :
    V ⊧/e boundedClubInOrdinal ↔ IsClubInOrdinal (e 0) (e 1) :=
  eval_boundedClubInOrdinalGraph_iff #0 #1 e Empty.elim

instance boundedClubInOrdinal.defined :
    ℒₛₑₜ-relation[V] IsClubInOrdinal via boundedClubInOrdinal :=
  ⟨eval_boundedClubInOrdinal_iff⟩

theorem eval_boundedInterNeqGraph_iff {ξ : Type*} {n : ℕ}
    (a x y : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInterNeqGraph a x y) ↔
      a.valm V e ε ∩ x.valm V e ε ≠ y.valm V e ε := by
  have hEval : Semiformula.Evalm V e ε (boundedInterNeqGraph a x y) ↔
      (∃ z ∈ a.valm V e ε, z ∈ x.valm V e ε ∧ z ∉ y.valm V e ε) ∨
      (∃ z ∈ y.valm V e ε, z ∉ a.valm V e ε ∨ z ∉ x.valm V e ε) := by
    simp [boundedInterNeqGraph]
    rfl
  rw [hEval]
  constructor
  · rintro (⟨z, hza, hzx, hzy⟩ | ⟨z, hzy, hzn⟩) hEq
    · exact hzy (hEq ▸ mem_inter_iff.mpr ⟨hza, hzx⟩)
    · have hz := mem_inter_iff.mp (hEq.symm ▸ hzy)
      exact hzn.elim (fun h ↦ h hz.1) (fun h ↦ h hz.2)
  · intro hNe
    by_contra hNot
    push_neg at hNot
    apply hNe
    apply mem_ext
    intro z
    rw [mem_inter_iff]
    exact ⟨fun ⟨hza, hzx⟩ ↦ hNot.1 z hza hzx, fun hzy ↦ hNot.2 z hzy⟩

end LO.FirstOrder.SetTheory
