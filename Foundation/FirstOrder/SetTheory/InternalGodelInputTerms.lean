module

public import Foundation.FirstOrder.SetTheory.GodelClosedHulls
public import Foundation.FirstOrder.SetTheory.InternalSetNativeTermMaps

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The distinguished input is the carrier free name; all other inputs
are the original parameter variables after the distinguished value variable.
No expression code or evaluation graph is introduced as a parameter. -/
noncomputable def internalGodelInputTerm (i : V) : V := by
  classical
  exact if i = (0 : V) then internalSetFvar (0 : V) else internalSetBvar i

instance internalGodelInputTerm.definable : ℒₛₑₜ-function₁[V] internalGodelInputTerm := by
  have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i = (0 : V) ∧ z = internalSetFvar (0 : V)) ∨
      (i ≠ (0 : V) ∧ z = internalSetBvar i)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = internalGodelInputTerm (v 1) ↔ _
  unfold internalGodelInputTerm
  split_ifs <;> simp_all

noncomputable def internalGodelInputTerms (n : V) : V :=
  classFunctionRestriction internalGodelInputTerm (by definability) (succ n)

instance internalGodelInputTerms.definable : ℒₛₑₜ-function₁[V] internalGodelInputTerms := by
  have hd : ℒₛₑₜ-relation[V] (fun f n ↦
    ∀ p, p ∈ f ↔ ∃ i ∈ succ n, p = ⟨i,internalGodelInputTerm i⟩ₖ) := by definability
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff,internalGodelInputTerms,mem_classFunctionRestriction]
  rfl

theorem internalGodelInputTerms_value {n i : V} (hi : i ∈ succ n) :
    (internalGodelInputTerms n) ‘ i = internalGodelInputTerm i := by
  unfold internalGodelInputTerms
  exact value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hi,rfl⟩)

theorem internalGodelInputTerms_mem_function {n : V} (hn : n ∈ (ω : V)) :
    internalGodelInputTerms n ∈ internalSetTerms ({0} : V) (succ n) ^ succ n := by
  have hTerm (i : V) (hi : i ∈ succ n) :
      IsInternalSetTerm ({0} : V) (succ n) (internalGodelInputTerm i) := by
    unfold internalGodelInputTerm
    split_ifs
    · exact isInternalSetTerm_fvar_iff.mpr ⟨ω_succ_closed hn,mem_singleton_iff.mpr rfl⟩
    · exact isInternalSetTerm_bvar_iff.mpr ⟨ω_succ_closed hn,hi⟩
  apply mem_function.intro
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_classFunctionRestriction.mp hp
    exact kpair_mem_iff.mpr ⟨hi,mem_internalSetTerms.mpr (hTerm i hi)⟩
  · intro i hi
    refine ⟨internalGodelInputTerm i,kpair_mem_classFunctionRestriction.mpr ⟨hi,rfl⟩,?_⟩
    intro y hy
    exact (kpair_mem_classFunctionRestriction.mp hy).2

omit [V ⊧ₘ* 𝗭𝗙] in
/-- The input tuple lives in any larger carrier containing the original
carrier as an element and containing all its members. -/
theorem internalGodelInputAssignment_valid_in {A M n v : V}
    (hv : IsInternalAssignment A n v) (hA : A ∈ M) (hAM : A ⊆ M) :
    IsInternalAssignment M (succ n) (internalGodelInputAssignment A n v) := by
  apply (internalGodelInputAssignment_valid hv).mono_carrier
  intro x hx
  rcases mem_union_iff.mp hx with hx | hx
  · exact hAM x hx
  · exact (mem_singleton_iff.mp hx) ▸ hA

/-- Evaluating the carrier-hole input terms gives exactly the old native
input assignment, including internally nonstandard parameter arities. -/
theorem internalGodelInputTerms_values {A M n v x η : V}
    (hv : IsInternalAssignment A n v) (hx : x ∈ A) (hAM : A ⊆ M)
    (hη : η ∈ M ^ ({0} : V)) (hCarrier : η ‘ (0 : V) = A) :
    internalSetSubstitutionValues M η (assignmentPrepend A n x v) (internalGodelInputTerms n) =
      internalGodelInputAssignment A n v := by
  have hA : A ∈ M := hCarrier ▸
    range_subset_of_mem_function hη _ (value_mem_range hη (mem_singleton_iff.mpr rfl))
  have hw := (hv.prepend hx).mono_carrier hAM
  have ht := internalGodelInputTerms_mem_function hv.1
  apply nativeFunction_eq_of_values
    (internalSetSubstitutionValues_mem_function ht hη hw)
    (internalGodelInputAssignment_valid_in hv hA hAM).2
  intro i hi
  rw [internalSetSubstitutionValues_value ht hη hw hi,internalGodelInputTerms_value hi]
  rcases internalAssignmentIndex_cases hv.1 hi with rfl | ⟨j,hj,rfl⟩
  · simp only [internalGodelInputTerm,ite_true,internalSetTermValue_fvar,
      hCarrier,internalGodelInputAssignment_zero hv]
  · have hNonzero : succ j ≠ (0 : V) := by
      intro he
      have h := mem_succ_self j
      rw [he,zero_def] at h
      exact not_mem_empty h
    simp only [internalGodelInputTerm,if_neg hNonzero,internalSetTermValue_bvar,
      assignmentPrepend_succ hv hx hj,internalGodelInputAssignment_succ hv hj]

end LO.FirstOrder.SetTheory
