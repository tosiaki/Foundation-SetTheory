module

public import Foundation.FirstOrder.SetTheory.InternalSetTermSubstitution

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Shift every bound index by one and leave free names unchanged. This
is the term operation required when lifting substitution under a binder. -/
noncomputable def internalSetTermShift (t : V) : V := by
  classical
  exact if kpair.π₁ t = (0 : V) then internalSetBvar (succ (kpair.π₂ t))
    else internalSetFvar (kpair.π₂ t)

instance internalSetTermShift.definable : ℒₛₑₜ-function₁[V] internalSetTermShift := by
  have hd : ℒₛₑₜ-relation[V] (fun u t ↦
      (kpair.π₁ t = (0 : V) ∧ u = internalSetBvar (succ (kpair.π₂ t))) ∨
      (kpair.π₁ t ≠ (0 : V) ∧ u = internalSetFvar (kpair.π₂ t))) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = internalSetTermShift (v 1) ↔ _
  unfold internalSetTermShift
  split <;> simp_all

@[simp] theorem internalSetTermShift_bvar (i : V) :
    internalSetTermShift (internalSetBvar i) = internalSetBvar (succ i) := by
  simp [internalSetTermShift, internalSetBvar]

@[simp] theorem internalSetTermShift_fvar (x : V) :
    internalSetTermShift (internalSetFvar x) = internalSetFvar x := by
  simp [internalSetTermShift, internalSetFvar]

theorem IsInternalSetTerm.shift {X n t : V} (ht : IsInternalSetTerm X n t) :
    IsInternalSetTerm X (succ n) (internalSetTermShift t) := by
  have hn := ht.1
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
  · rw [internalSetTermShift_bvar, isInternalSetTerm_bvar_iff]
    refine ⟨ω_succ_closed hn, ?_⟩
    letI := IsOrdinal.nat hn
    letI := IsOrdinal.of_mem hi
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem hi))
  · rw [internalSetTermShift_fvar, isInternalSetTerm_fvar_iff]
    exact ⟨ω_succ_closed hn, hx⟩

/-- Shifting a term commutes with extending its bound assignment.
No assumption on the free assignment is needed for this equality. -/
theorem internalSetTermValue_shift {A X n ε v a t : V}
    (ht : IsInternalSetTerm X n t) (hv : IsInternalAssignment A n v) (ha : a ∈ A) :
    internalSetTermValue ε (assignmentPrepend A n a v) (internalSetTermShift t) =
      internalSetTermValue ε v t := by
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨x, _hx, rfl⟩
  · rw [internalSetTermShift_bvar, internalSetTermValue_bvar, internalSetTermValue_bvar]
    exact assignmentPrepend_succ hv ha hi
  · simp only [internalSetTermShift_fvar, internalSetTermValue_fvar]

end LO.FirstOrder.SetTheory
