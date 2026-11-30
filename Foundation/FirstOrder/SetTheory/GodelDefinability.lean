module

public import Foundation.FirstOrder.SetTheory.GodelExternalDefinability
public import Foundation.FirstOrder.SetTheory.GodelExpressionBoundedness
public import Foundation.FirstOrder.SetTheory.MembershipBoundedCarrierElimination

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- An expression's trace on a transitive carrier has a defining formula
over that carrier. Every occurrence of the carrier input is eliminated:
the resulting syntax is a semisentence with only the ordinary tuple.
The carrier is not incorrectly used as an element-parameter of itself. -/
theorem GodelExpr.exists_setMembershipFormula {n : ℕ}
    (E : GodelExpr (Fin (n + 1))) :
    ∃ φ : Semisentence ℒₛₑₜ (n + 1),
      ∀ (A : V), IsTransitive A → ∀ (e : Fin n → V),
        (∀ i, e i ∈ A) → ∀ x ∈ A,
          (evalInSet A (x :> e) Empty.elim φ ↔ x ∈ E.eval (A :> e)) := by
  let C := E.certificate (V := V) (Option Empty)
  let t : Fin (n + 1) → Semiterm ℒₛₑₜ (Option Empty) (n + 1) :=
    Fin.cases (&none) (fun i ↦ #(i.succ))
  obtain ⟨φ,hφ⟩ := (C.memRight_membershipBounded #0 t).exists_carrierElimination (V := V)
  refine ⟨φ,?_⟩
  intro A hA e he x hx
  have hOrdinary : ∀ i, (x :> e) i ∈ A := Fin.cases hx he
  have hFree : ∀ i : Empty, Empty.elim i ∈ A := fun i ↦ Empty.elim i
  have hCarrier := hφ A hA (x :> e) Empty.elim hOrdinary hFree
  have hMember := C.eval_memRight #0 t (x :> e) (setRelativizedAssignment A Empty.elim)
  have hValues : (fun i ↦ (t i).valm V (x :> e)
      (setRelativizedAssignment A Empty.elim)) = (A :> e) := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [hValues] at hMember
  exact hCarrier.symm.trans hMember

/-- The converse for externally finite expressions. Transitivity is
essential: without it, operations can inspect members outside the carrier. -/
theorem IsExternallyGodelGenerated.externallyDefinable {A B : V}
    (h : IsExternallyGodelGenerated A B) (hA : IsTransitive A) (hBA : B ⊆ A) :
    IsExternallySetDefinableSubset A B := by
  obtain ⟨n,E,e,he,rfl⟩ := h
  obtain ⟨φ,hφ⟩ := E.exists_setMembershipFormula (V := V)
  exact ⟨hBA,n,φ,e,he,fun x hx ↦ (hφ A hA e he x hx).symm⟩

/-- Exact external finite-formula characterization. This is kept distinct
from the fully native Def predicate, which quantifies over internal codes. -/
theorem externallySetDefinableSubset_iff_godelGenerated {A B : V}
    (hA : IsTransitive A) :
    IsExternallySetDefinableSubset A B ↔ B ⊆ A ∧ IsExternallyGodelGenerated A B :=
  ⟨fun h ↦ ⟨h.1,h.godelGenerated⟩,fun h ↦ h.2.externallyDefinable hA h.1⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- A genuine expression whose output is a subset of the transitive
carrier gives a native Def witness by quoting its carrier-free formula. -/
theorem IsExternallyGodelGenerated.mem_definablePowerSet {A B : V}
    (h : IsExternallyGodelGenerated A B) (hA : IsTransitive A) (hBA : B ⊆ A) :
    B ∈ definablePowerSet A :=
  (h.externallyDefinable hA hBA).mem_definablePowerSet

theorem GodelExpr.eval_mem_definablePowerSet {n : ℕ}
    (E : GodelExpr (Fin (n + 1))) {A : V} (hA : IsTransitive A)
    (e : Fin n → V) (he : ∀ i, e i ∈ A) (hSub : E.eval (A :> e) ⊆ A) :
    E.eval (A :> e) ∈ definablePowerSet A :=
  (show IsExternallyGodelGenerated A (E.eval (A :> e)) from ⟨n,E,e,he,rfl⟩).mem_definablePowerSet hA hSub

end LO.FirstOrder.SetTheory
