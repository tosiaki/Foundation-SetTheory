module

public import Foundation.FirstOrder.SetTheory.InternalGodelInputTerms
public import Foundation.FirstOrder.SetTheory.InternalSetCarrierElimination
public import Foundation.FirstOrder.SetTheory.NativeFiniteTupleGraphs

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The precise membership-compilation interface for the final native
Def proof. The sole auxiliary free name denotes the carrier, not a syntax
code or an evaluation graph. It will be eliminated from the target formula. -/
def IsInternalGodelMembershipFormula (n c p : V) : Prop :=
  IsInternalBoundedFormula ({0} : V) (succ n) p ∧
    ∀ M η w : V, IsTransitive M →
      IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
      η ∈ M ^ ({0} : V) → IsInternalAssignment M (succ n) w →
      (InternalSetEval M ({0} : V) η w p ↔
        w ‘ (0 : V) ∈ internalGodelEval
          (internalSetSubstitutionValues M η w (internalGodelInputTerms n)) c)

/-- A native bounded membership compiler yields a single carrier-free
native formula that defines the expression's trace on every transitive A.
The carrier-elimination syntax is chosen before A or its parameters. -/
theorem IsInternalGodelMembershipFormula.exists_traceFormula {n c p : V}
    (hp : IsInternalGodelMembershipFormula n c p) :
    ∃ q : V, IsInternalSetFormula (∅ : V) (succ n) q ∧
      ∀ A : V, IsTransitive A → ∀ v : V, IsInternalAssignment A n v →
        ∀ x ∈ A, (InternalSetEval A ∅ ∅ (assignmentPrepend A n x v) q ↔
          x ∈ internalGodelEval (internalGodelInputAssignment A n v) c) := by
  have hNames : (insert (0 : V) (∅ : V)) = ({0} : V) := by
    ext i
    simp
  have hp' : IsInternalBoundedFormula (insert (0 : V) (∅ : V)) (succ n) p :=
    hNames.symm ▸ hp.1
  obtain ⟨q,hq⟩ := hp'.exists_carrierElimination
  refine ⟨q,hq.1,?_⟩
  intro A hA v hv x hx
  obtain ⟨M,hSeed,hM,hClosed⟩ := exists_transitive_godel_closed_hull ({A} : V)
  have hAMem : A ∈ M := hSeed A (mem_singleton_iff.mpr rfl)
  have hAM : A ⊆ M := hM.transitive A hAMem
  let η := quoteNativeTuple ![A]
  have hη : η ∈ M ^ ({0} : V) := by
    rw [← one_def]
    exact quoteNativeTuple_mem_function ![A] (Fin.cases hAMem (fun i ↦ Fin.elim0 i))
  have hCarrier : η ‘ (0 : V) = A := quoteNativeTuple_value ![A] 0
  have hw := hv.prepend hx
  have hFree : (∅ : V) ∈ A ^ (∅ : V) := (IsInternalAssignment.empty A).2
  have hElim := hq.2 A M ∅ η (assignmentPrepend A n x v) hA hAM hw hFree hCarrier
    (fun i hi ↦ False.elim (not_mem_empty hi))
  rw [hNames] at hElim
  have hSem := hp.2 M η _ hM hClosed hη (hw.mono_carrier hAM)
  rw [internalGodelInputTerms_values hv hx hAM hη hCarrier,
    assignmentPrepend_zero hv hx] at hSem
  exact hElim.symm.trans hSem

/-- Admission to the fully native Def power set once a genuine bounded
membership formula has been compiled. The original native parameter
assignment is retained; no extra object-parameters are introduced. -/
theorem IsInternalGodelMembershipFormula.mem_definablePowerSet
    {A B n c p v : V} (hp : IsInternalGodelMembershipFormula n c p)
    (hA : IsTransitive A) (hv : IsInternalAssignment A n v) (hBA : B ⊆ A)
    (hB : B = internalGodelEval (internalGodelInputAssignment A n v) c) :
    B ∈ definablePowerSet A := by
  obtain ⟨q,hq,hTrace⟩ := hp.exists_traceFormula
  apply mem_definablePowerSet_of_native hBA hq hv
  intro x hx
  rw [hB]
  exact (hTrace A hA v hv x hx).symm

end LO.FirstOrder.SetTheory
