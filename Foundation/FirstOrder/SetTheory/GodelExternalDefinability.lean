module

public import Foundation.FirstOrder.SetTheory.GodelRelativizedComprehension
public import Foundation.FirstOrder.SetTheory.DefinablePowerSet

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Definability by a fixed external formula and an external finite
parameter tuple. This predicate deliberately does not replace the native
IsSetDefinableSubset: the latter also admits internally nonstandard codes
and arities. -/
def IsExternallySetDefinableSubset (A B : V) : Prop :=
  B ⊆ A ∧ ∃ (n : ℕ) (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V),
    (∀ i, e i ∈ A) ∧ ∀ x ∈ A,
      x ∈ B ↔ evalInSet A (x :> e) Empty.elim φ

/-- A genuinely externally finite expression, with the carrier as its
first input and all other inputs members of the carrier. No assumption
that the output is a subset of the carrier is built into this predicate. -/
def IsExternallyGodelGenerated (A B : V) : Prop :=
  ∃ (n : ℕ) (E : GodelExpr (Fin (n + 1))) (e : Fin n → V),
    (∀ i, e i ∈ A) ∧ B = E.eval (A :> e)

/-- Relativizing the defining formula produces the required expression.
The carrier need not be transitive, even when it is empty. -/
theorem IsExternallySetDefinableSubset.godelGenerated {A B : V}
    (h : IsExternallySetDefinableSubset A B) :
    IsExternallyGodelGenerated A B := by
  obtain ⟨hBA,n,φ,e,he,hDef⟩ := h
  obtain ⟨E,hE⟩ := exists_godelRelativizedSubsetExpr (V := V) φ
  refine ⟨n,E,e,he,?_⟩
  apply mem_ext
  intro z
  rw [hE A e z]
  constructor
  · intro hz
    exact ⟨hBA z hz,(hDef z (hBA z hz)).mp hz⟩
  · rintro ⟨hz,hφ⟩
    exact (hDef z hz).mpr hφ

/-- Every generated value belongs to any operation-closed class which
contains the carrier and its members. The class need not be definable
or transitive. -/
theorem IsExternallyGodelGenerated.mem_closedClass {A B : V}
    (h : IsExternallyGodelGenerated A B) {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) (hA : U A)
    (hMembers : ∀ x ∈ A, U x) : U B := by
  obtain ⟨n,E,e,he,rfl⟩ := h
  exact hU.expression_mem E (A :> e) (Fin.cases hA (fun i ↦ hMembers (e i) (he i)))

/-- The carrier itself is an allowed seed, rather than a forbidden
parameter of its own membership structure. -/
theorem externallyGodelGenerated_self (A : V) :
    IsExternallyGodelGenerated A A :=
  ⟨0,.var 0,Fin.elim0,(fun i ↦ Fin.elim0 i),rfl⟩

theorem externallyGodelGenerated_of_mem {A a : V} (ha : a ∈ A) :
    IsExternallyGodelGenerated A a :=
  ⟨1,.var 1,![a],(fun i ↦ Fin.cases ha (fun j ↦ Fin.elim0 j) i),rfl⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- External definability admits a native quotation witness. The reverse
inclusion is not silently assumed for nonstandard native syntax. -/
theorem IsExternallySetDefinableSubset.mem_definablePowerSet {A B : V}
    (h : IsExternallySetDefinableSubset A B) :
    B ∈ definablePowerSet A := by
  obtain ⟨hBA,n,φ,e,he,hDef⟩ := h
  exact mem_definablePowerSet_of_evalInSet φ e he hBA hDef

end LO.FirstOrder.SetTheory
