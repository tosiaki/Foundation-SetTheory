module

public import Foundation.FirstOrder.SetTheory.BoundedSetConstructions
public import Foundation.FirstOrder.SetTheory.BoundedSetPredicates

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Direct bounded empty-or-successor test; the predecessor is bounded by t. -/
def boundedZeroOrSuccessorGraph (t : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall t ⊥ ⋎ membershipBex t (boundedInsertGraph (Rew.bShift t) #0 #0)

theorem boundedZeroOrSuccessorGraph_membershipBounded (t : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedZeroOrSuccessorGraph t) :=
  .or (.ball t .falsum) (.bex t (boundedInsertGraph_membershipBounded _ _ _))

/-- The outer empty-or-successor condition is necessary: omega itself
has only empty-or-successor elements but is not a native natural. -/
def boundedNaturalGraph (t : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  (Rew.bind ![t] Empty.elim ▹ IsOrdinal.dfn) ⋏
    (boundedZeroOrSuccessorGraph t ⋏ membershipBall t (boundedZeroOrSuccessorGraph #0))

theorem boundedNaturalGraph_membershipBounded (t : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedNaturalGraph t) :=
  .and (isOrdinal_membershipBounded.apply ![t])
    (.and (boundedZeroOrSuccessorGraph_membershipBounded t)
      (.ball t (boundedZeroOrSuccessorGraph_membershipBounded #0)))

def boundedNatural : Semisentence ℒₛₑₜ 1 := boundedNaturalGraph #0

theorem boundedNatural_membershipBounded : IsMembershipBounded boundedNatural :=
  boundedNaturalGraph_membershipBounded #0

/-- External recursion builds the fixed finite numeral template. The
native tested set remains arbitrary; no unbounded naming formula is used. -/
def boundedNumeralGraph {ξ : Type*} {n : ℕ} (k : ℕ)
    (t : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  match k with
  | 0 => membershipBall t ⊥
  | k + 1 => membershipBex t
      (boundedNumeralGraph k #0 ⋏ boundedInsertGraph (Rew.bShift t) #0 #0)

theorem boundedNumeralGraph_membershipBounded {ξ : Type*} {n : ℕ} (k : ℕ)
    (t : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedNumeralGraph k t) := by
  induction k generalizing n with
  | zero => exact .ball t .falsum
  | succ k ih => exact .bex t (.and (ih #0) (boundedInsertGraph_membershipBounded _ _ _))

def boundedNumeral (k : ℕ) : Semisentence ℒₛₑₜ 1 := boundedNumeralGraph k #0

theorem boundedNumeral_membershipBounded (k : ℕ) : IsMembershipBounded (boundedNumeral k) :=
  boundedNumeralGraph_membershipBounded k #0

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedZeroOrSuccessorGraph_iff (t : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedZeroOrSuccessorGraph t) ↔
      t.valm V e ε = ∅ ∨ ∃ u ∈ t.valm V e ε, t.valm V e ε = succ u := by
  have hEval : Semiformula.Evalm V e ε (boundedZeroOrSuccessorGraph t) ↔
      IsEmpty (t.valm V e ε) ∨ ∃ u ∈ t.valm V e ε, t.valm V e ε = insert u u := by
    simp [boundedZeroOrSuccessorGraph,eval_boundedInsertGraph_iff,IsEmpty]
  simpa only [isEmpty_iff_eq_empty,SetTheory.succ] using hEval

private theorem native_natural_zero_or_successor {a : V} (ha : a ∈ (ω : V)) :
    a = ∅ ∨ ∃ u ∈ a, a = succ u := by
  apply naturalNumber_induction
    (P := fun a : V ↦ a = ∅ ∨ ∃ u ∈ a, a = succ u) (by definability) ?_ ?_ a ha
  · exact Or.inl rfl
  · intro u _hu _ih
    exact Or.inr ⟨u,mem_succ_self u,rfl⟩

private theorem omega_not_zero_or_successor :
    ¬ ((ω : V) = ∅ ∨ ∃ u ∈ (ω : V), (ω : V) = succ u) := by
  rintro (hZero | ⟨u,hu,hSucc⟩)
  · exact not_mem_empty (hZero ▸ empty_mem_ω (V := V))
  · have hNext := ω_succ_closed hu
    rw [← hSucc] at hNext
    exact mem_irrefl (ω : V) hNext

theorem eval_boundedNaturalGraph_iff (t : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedNaturalGraph t) ↔ t.valm V e ε ∈ (ω : V) := by
  have hEval : Semiformula.Evalm V e ε (boundedNaturalGraph t) ↔
      IsOrdinal (t.valm V e ε) ∧
        (t.valm V e ε = ∅ ∨ ∃ u ∈ t.valm V e ε, t.valm V e ε = succ u) ∧
        ∀ a ∈ t.valm V e ε, a = ∅ ∨ ∃ u ∈ a, a = succ u := by
    simp [boundedNaturalGraph,eval_boundedZeroOrSuccessorGraph_iff,
      Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.constant_eq_singleton]
  rw [hEval]
  constructor
  · rintro ⟨hOrd,hOuter,hEach⟩
    letI := hOrd
    rcases IsOrdinal.mem_trichotomy (α := t.valm V e ε) (β := (ω : V)) with
      hNat | hEq | hOmega
    · exact hNat
    · exact (omega_not_zero_or_successor (hEq ▸ hOuter)).elim
    · exact (omega_not_zero_or_successor (hEach _ hOmega)).elim
  · intro hNat
    refine ⟨IsOrdinal.nat hNat,native_natural_zero_or_successor hNat,?_⟩
    intro a ha
    exact native_natural_zero_or_successor (IsOrdinal.ω.transitive _ hNat a ha)

@[simp] theorem eval_boundedNatural_iff (e : Fin 1 → V) :
    V ⊧/e boundedNatural ↔ e 0 ∈ (ω : V) :=
  eval_boundedNaturalGraph_iff #0 e Empty.elim

instance boundedNatural.defined :
    ℒₛₑₜ-predicate[V] (fun a : V ↦ a ∈ (ω : V)) via boundedNatural :=
  ⟨eval_boundedNatural_iff⟩

theorem eval_boundedNumeralGraph_iff {ξ : Type*} {n : ℕ} (k : ℕ)
    (t : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedNumeralGraph k t) ↔ t.valm V e ε = (k : V) := by
  induction k generalizing n with
  | zero =>
    rw [boundedNumeralGraph,eval_membershipBall]
    change (∀ x ∈ t.valm V e ε, False) ↔ t.valm V e ε = (0 : V)
    rw [zero_def,← isEmpty_iff_eq_empty]
    rfl
  | succ k ih =>
    have hEval : Semiformula.Evalm V e ε (boundedNumeralGraph (k+1) t) ↔
        ∃ u ∈ t.valm V e ε, u = (k : V) ∧ t.valm V e ε = insert u u := by
      simp [boundedNumeralGraph,ih,eval_boundedInsertGraph_iff]
    rw [hEval,num_succ_def]
    constructor
    · rintro ⟨u,_hu,rfl,heq⟩
      exact heq
    · intro heq
      exact ⟨(k : V),heq ▸ mem_succ_self (k : V),rfl,heq⟩

@[simp] theorem eval_boundedNumeral_iff (k : ℕ) (e : Fin 1 → V) :
    V ⊧/e (boundedNumeral k) ↔ e 0 = (k : V) :=
  eval_boundedNumeralGraph_iff k #0 e Empty.elim

instance boundedNumeral.defined (k : ℕ) :
    ℒₛₑₜ-function₀[V] (k : V) via boundedNumeral k :=
  ⟨eval_boundedNumeral_iff k⟩

end LO.FirstOrder.SetTheory
