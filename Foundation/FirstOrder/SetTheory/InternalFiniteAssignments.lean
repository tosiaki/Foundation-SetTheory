module

public import Foundation.FirstOrder.SetTheory.InternalAssignment
public import Foundation.FirstOrder.SetTheory.InternalSetSyntax

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- All internal finite assignments over A, including the empty assignment.
They form a set already in Z: every such graph is a subset of omega times A. -/
noncomputable def internalFiniteAssignments (A : V) : V :=
  {v ∈ ℘ ((ω : V) ×ˢ A); IsFunction v ∧ domain v ∈ (ω : V)}

instance internalFiniteAssignments.definable : ℒₛₑₜ-function₁[V] internalFiniteAssignments := by
  have hd : ℒₛₑₜ-relation[V] (fun S A ↦ ∀ v,
    v ∈ S ↔ v ⊆ (ω : V) ×ˢ A ∧ IsFunction v ∧ domain v ∈ (ω : V)) := by definability
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, internalFiniteAssignments, mem_sep_iff, mem_power_iff]
  rfl

theorem mem_internalFiniteAssignments_iff {A v : V} :
    v ∈ internalFiniteAssignments A ↔ IsInternalAssignment A (domain v) v := by
  constructor
  · intro hv
    obtain ⟨hSub, hFun, hDom⟩ := mem_sep_iff.mp hv
    letI := hFun
    have hRange : range v ⊆ A := by
      intro y hy
      obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
      exact (kpair_mem_iff.mp ((mem_power_iff.mp hSub) _ hxy)).2
    exact ⟨hDom, mem_function_of_mem_function_of_subset (IsFunction.mem_function v) hRange⟩
  · intro hv
    refine mem_sep_iff.mpr ⟨mem_power_iff.mpr ?_, hv.isFunction, hv.1⟩
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hv.2 _ hp)
    exact kpair_mem_iff.mpr ⟨IsOrdinal.ω.transitive _ hv.1 _ hx, hy⟩

theorem IsInternalAssignment.mem_internalFiniteAssignments {A n v : V}
    (hv : IsInternalAssignment A n v) : v ∈ internalFiniteAssignments A := by
  apply mem_internalFiniteAssignments_iff.mpr
  simpa only [hv.domain_eq] using hv

theorem mem_internalFiniteAssignments_iff_exists {A v : V} :
    v ∈ internalFiniteAssignments A ↔ ∃ n, IsInternalAssignment A n v := by
  exact ⟨fun h ↦ ⟨domain v, mem_internalFiniteAssignments_iff.mp h⟩,
    fun ⟨_, h⟩ ↦ h.mem_internalFiniteAssignments⟩

/-- Evaluation of a set-language term from its native constructor.
Malformed terms are assigned a harmless default branch; all semantic
correctness statements assume the separate native grammar predicate. -/
noncomputable def internalSetTermValue (ε v t : V) : V := by
  classical
  exact if kpair.π₁ t = (0 : V) then v ‘ (kpair.π₂ t) else ε ‘ (kpair.π₂ t)

instance internalSetTermValue.definable : ℒₛₑₜ-function₃[V] internalSetTermValue := by
  have hd : ℒₛₑₜ-relation₄[V] (fun y ε v t ↦
    (kpair.π₁ t = (0 : V) ∧ y = v ‘ (kpair.π₂ t)) ∨
      (kpair.π₁ t ≠ (0 : V) ∧ y = ε ‘ (kpair.π₂ t))) := by definability
  apply hd.of_iff
  intro w
  change w 0 = internalSetTermValue (w 1) (w 2) (w 3) ↔ _
  unfold internalSetTermValue
  split <;> simp_all

@[simp] theorem internalSetTermValue_bvar (ε v i : V) :
    internalSetTermValue ε v (internalSetBvar i) = v ‘ i := by
  simp [internalSetTermValue, internalSetBvar]

@[simp] theorem internalSetTermValue_fvar (ε v x : V) :
    internalSetTermValue ε v (internalSetFvar x) = ε ‘ x := by
  simp [internalSetTermValue, internalSetFvar]

theorem IsInternalSetTerm.value_mem {X n t A ε v : V}
    (ht : IsInternalSetTerm X n t) (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    internalSetTermValue ε v t ∈ A := by
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
  · rw [internalSetTermValue_bvar]
    exact range_subset_of_mem_function hv.2 _ (value_mem_range hv.2 hi)
  · rw [internalSetTermValue_fvar]
    exact range_subset_of_mem_function hε _ (value_mem_range hε hx)

end LO.FirstOrder.SetTheory

