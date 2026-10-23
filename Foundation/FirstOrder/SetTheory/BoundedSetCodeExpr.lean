module

public import Foundation.FirstOrder.SetTheory.InternalSetFormulaConstructorsBounded
public import Foundation.FirstOrder.SetTheory.InternalSetFiniteWitnessBounds
public import Foundation.FirstOrder.SetTheory.SetCodeNames

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A literal, intrinsically membership-bounded checker for a fixed finite
set construction. Only the external expression is unfolded: the tested
native set is arbitrary, including in nonstandard models. -/
def boundedSetCodeExprGraph {ξ : Type*} {n : ℕ} :
    SetCodeExpr → Semiterm ℒₛₑₜ ξ n → Semiformula ℒₛₑₜ ξ n
  | .empty, t => boundedNumeralGraph 0 t
  | .succ a, t =>
    membershipBex t
      (boundedSetCodeExprGraph a #0 ⋏ boundedInsertGraph (Rew.bShift t) #0 #0)
  | .pair a b, t =>
    membershipBex t (membershipBex #0
      (boundedSetCodeExprGraph a #0 ⋏
        boundedKPairPayloadGraph (Rew.bShift (Rew.bShift t)) #0
          (boundedSetCodeExprGraph b #0)))

theorem boundedSetCodeExprGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (a : SetCodeExpr) (t : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedSetCodeExprGraph a t) := by
  induction a generalizing n with
  | empty => exact boundedNumeralGraph_membershipBounded _ _
  | succ a ih =>
    exact .bex t (.and (ih _) (boundedInsertGraph_membershipBounded _ _ _))
  | pair a b ihA ihB =>
    exact .bex t (.bex #0 (.and (ihA _)
      (boundedKPairPayloadGraph_membershipBounded _ _ (ihB _))))

def boundedSetCodeExpr (a : SetCodeExpr) : Semisentence ℒₛₑₜ 1 :=
  boundedSetCodeExprGraph a #0

theorem boundedSetCodeExpr_membershipBounded (a : SetCodeExpr) :
    IsMembershipBounded (boundedSetCodeExpr a) :=
  boundedSetCodeExprGraph_membershipBounded a #0

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedSetCodeExprGraph_iff {ξ : Type*} {n : ℕ}
    (a : SetCodeExpr) (t : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedSetCodeExprGraph a t) ↔
      t.valm V e ε = a.value := by
  induction a generalizing n with
  | empty =>
    simpa only [boundedSetCodeExprGraph,SetCodeExpr.value,zero_def] using
      eval_boundedNumeralGraph_iff 0 t e ε
  | succ a ih =>
    have hRaw : Semiformula.Evalm V e ε (boundedSetCodeExprGraph (.succ a) t) ↔
        ∃ x ∈ t.valm V e ε, x = a.value ∧ t.valm V e ε = insert x x := by
      simp [boundedSetCodeExprGraph,ih,eval_boundedInsertGraph_iff]
    rw [hRaw]
    constructor
    · rintro ⟨x,_hx,rfl,h⟩
      exact h
    · intro h
      exact ⟨a.value,h ▸ mem_succ_self a.value,rfl,h⟩
  | pair a b ihA ihB =>
    have hRaw : Semiformula.Evalm V e ε (boundedSetCodeExprGraph (.pair a b) t) ↔
        ∃ v ∈ t.valm V e ε, ∃ x ∈ v, x = a.value ∧
          ∃ y, t.valm V e ε = ⟨x,y⟩ₖ ∧ y = b.value := by
      simp [boundedSetCodeExprGraph,ihA,ihB,eval_boundedKPairPayloadGraph_iff]
    rw [hRaw]
    constructor
    · rintro ⟨v,_hv,x,_hx,rfl,y,h,rfl⟩
      exact h
    · intro h
      exact ⟨doubleton a.value b.value,
        by simp [h,SetCodeExpr.value,kpair,← pair_eq_doubleton],
        a.value,by simp,rfl,b.value,h,rfl⟩

@[simp] theorem eval_boundedSetCodeExpr_iff (a : SetCodeExpr) (e : Fin 1 → V) :
    V ⊧/e (boundedSetCodeExpr a) ↔ e 0 = a.value :=
  eval_boundedSetCodeExprGraph_iff a #0 e Empty.elim

instance boundedSetCodeExpr.defined (a : SetCodeExpr) :
    ℒₛₑₜ-function₀[V] (a.value : V) via boundedSetCodeExpr a :=
  ⟨eval_boundedSetCodeExpr_iff a⟩

theorem eval_boundedSetCodeExpr_iff_original (a : SetCodeExpr) (e : Fin 1 → V) :
    V ⊧/e (boundedSetCodeExpr a) ↔ V ⊧/e a.name := by
  rw [eval_boundedSetCodeExpr_iff,SetCodeExpr.eval_name]

variable [V ⊧ₘ* 𝗭𝗙]

theorem SetCodeExpr.value_mem_cumulativeHierarchy_omega (a : SetCodeExpr) :
    (a.value : V) ∈ cumulativeHierarchy (ω : V) := by
  induction a with
  | empty => exact isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  | succ a ih => exact isLimitOrdinal_omega.insert_mem_cumulativeHierarchy ih ih
  | pair a b ihA ihB =>
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy ihA ihB

end LO.FirstOrder.SetTheory

