module

public import Foundation.FirstOrder.SetTheory.GodelBoundedComprehension

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- In the pure membership language with no free names, a term is
exactly one of the existing bound variables. -/
def closedSetTermIndex {ξ : Type*} [_root_.IsEmpty ξ] {n : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) : Fin n :=
  match t with
  | .bvar i => i
  | .fvar i => _root_.IsEmpty.elim inferInstance i
  | .func f _ => Empty.elim f

variable {V : Type*} [SetStructure V]

@[simp] theorem eval_closedSetTermIndex {ξ : Type*} [_root_.IsEmpty ξ] {n : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    t.valm V e ε = e (closedSetTermIndex t) := by
  cases t with
  | bvar i => rfl
  | fvar i => exact _root_.IsEmpty.elim inferInstance i
  | func f _ => exact Empty.elim f

variable [Nonempty V] [V ⊧ₘ* 𝗭]

theorem godelAtomicTupleRepresentable {ξ : Type*} [_root_.IsEmpty ξ] {n k : ℕ}
    (r : (ℒₛₑₜ).Rel k) (v : Fin k → Semiterm ℒₛₑₜ ξ (n + 1)) (ε : ξ → V) :
    IsGodelTupleRepresentable
      (fun e : Fin (n + 1) → V ↦ Semiformula.Evalm V e ε (.rel r v)) := by
  cases r with
  | eq =>
    apply (IsGodelTupleRepresentable.equality (closedSetTermIndex (v 0))
      (closedSetTermIndex (v 1))).congr
    intro e
    change _ ↔ (v 0).valm V e ε = (v 1).valm V e ε
    simp only [eval_closedSetTermIndex]
  | mem =>
    apply (IsGodelTupleRepresentable.membership (closedSetTermIndex (v 0))
      (closedSetTermIndex (v 1))).congr
    intro e
    change _ ↔ (v 0).valm V e ε ∈ (v 1).valm V e ε
    simp only [eval_closedSetTermIndex]

/-- The positive-arity comprehension property. At arity zero there is
no input from which the ten positive-arity operations could construct a
constant, so no assertion is made. This arity-uniform form permits a
direct induction on the existing bounded syntax, without normalization. -/
def GodelFormulaRepresentable {ξ : Type*} :
    {n : ℕ} → Semiformula ℒₛₑₜ ξ n → (ξ → V) → Prop
  | 0, _, _ => True
  | n + 1, φ, ε => IsGodelTupleRepresentable
      (fun e : Fin (n + 1) → V ↦ Semiformula.Evalm V e ε φ)

theorem IsMembershipBounded.godelFormulaRepresentable {ξ : Type*} {n : ℕ}
    {φ : Semiformula ℒₛₑₜ ξ n} (hφ : IsMembershipBounded φ) :
    ∀ (_ : _root_.IsEmpty ξ) (ε : ξ → V), GodelFormulaRepresentable φ ε := by
  induction hφ with
  | @verum ξ n =>
    intro hξ ε
    cases n with
    | zero => trivial
    | succ n => exact IsGodelTupleRepresentable.truth
  | @falsum ξ n =>
    intro hξ ε
    cases n with
    | zero => trivial
    | succ n => exact IsGodelTupleRepresentable.falsity
  | @rel k ξ n r v =>
    intro hξ ε
    letI := hξ
    cases n with
    | zero => trivial
    | succ n => exact godelAtomicTupleRepresentable r v ε
  | @nrel k ξ n r v =>
    intro hξ ε
    letI := hξ
    cases n with
    | zero => trivial
    | succ n => exact (godelAtomicTupleRepresentable r v ε).neg
  | @and ξ n φ ψ _ _ ihφ ihψ =>
    intro hξ ε
    cases n with
    | zero => trivial
    | succ n => exact (ihφ hξ ε).and (ihψ hξ ε)
  | @or ξ n φ ψ _ _ ihφ ihψ =>
    intro hξ ε
    cases n with
    | zero => trivial
    | succ n => exact (ihφ hξ ε).or (ihψ hξ ε)
  | @ball ξ n t φ _ ih =>
    intro hξ ε
    letI := hξ
    cases n with
    | zero => trivial
    | succ n =>
      exact ((ih hξ ε).boundedForall (closedSetTermIndex t)).congr
        (fun e ↦ by simp only [eval_membershipBall,eval_closedSetTermIndex])
  | @bex ξ n t φ _ ih =>
    intro hξ ε
    letI := hξ
    cases n with
    | zero => trivial
    | succ n =>
      exact ((ih hξ ε).boundedExists (closedSetTermIndex t)).congr
        (fun e ↦ by simp only [eval_membershipBex,eval_closedSetTermIndex])

/-- Every fixed membership-bounded predicate on a positive finite tuple
is represented, on all carrier boxes at once, by a finite expression in
the ten operations. Repeated or unused variables need no extra premise. -/
theorem IsMembershipBounded.godelTupleRepresentable {n : ℕ}
    {φ : Semisentence ℒₛₑₜ (n + 1)} (hφ : IsMembershipBounded φ) :
    IsGodelTupleRepresentable (fun e : Fin (n + 1) → V ↦ V ⊧/e φ) :=
  hφ.godelFormulaRepresentable inferInstance Empty.elim

/-- Exact comprehension, including absence of malformed output rows.
The expression is independent of the supplied sets. -/
theorem exists_godelBoundedTupleExpr {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (hφ : IsMembershipBounded φ) :
    ∃ E : GodelExpr (Fin (n + 1)), ∀ A : Fin (n + 1) → V, ∀ z : V,
      z ∈ E.eval A ↔ ∃ e : Fin (n + 1) → V,
        (∀ i, e i ∈ A i) ∧ z = godelTupleCode e ∧ V ⊧/e φ := by
  obtain ⟨E,hE⟩ := hφ.godelTupleRepresentable (V := V)
  refine ⟨E,?_⟩
  intro A z
  constructor
  · intro hz
    obtain ⟨e,he,rfl⟩ := mem_godelTupleProduct_iff.mp ((hE A).1 z hz)
    exact ⟨e,he,rfl,((hE A).2 e he).mp hz⟩
  · rintro ⟨e,he,rfl,hφ⟩
    exact ((hE A).2 e he).mpr hφ

end LO.FirstOrder.SetTheory
