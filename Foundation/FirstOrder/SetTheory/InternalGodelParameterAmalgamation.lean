module

public import Foundation.FirstOrder.SetTheory.InternalGodelGeneration
public import Foundation.FirstOrder.SetTheory.FiniteAssignmentCapture
public import Foundation.FirstOrder.SetTheory.CardinalProduct

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Two native finite assignments have a common native finite assignment.
The reindexing maps may identify repeated parameters, which is harmless for
expression evaluation. Neither native length need be externally standard,
and no axiom of choice is needed. -/
theorem IsInternalAssignment.amalgamate {A n m v w : V}
    (hv : IsInternalAssignment A n v) (hw : IsInternalAssignment A m w) :
    ∃ k u σ τ : V, IsInternalAssignment A k u ∧
      σ ∈ k ^ n ∧ τ ∈ k ^ m ∧
      (∀ i ∈ n, u ‘ (σ ‘ i) = v ‘ i) ∧
      (∀ j ∈ m, u ‘ (τ ‘ j) = w ‘ j) := by
  let S := range v ∪ range w
  have hS : IsFinite S := hv.finite_range.union hw.finite_range
  have hSA : S ⊆ A := by
    intro x hx
    rcases mem_union_iff.mp hx with hx | hx
    · exact range_subset_of_mem_function hv.2 x hx
    · exact range_subset_of_mem_function hw.2 x hx
  obtain ⟨k,hk,hSk⟩ := hS
  obtain ⟨q,hq⟩ := hSk.exists_bijective
  have hvS : v ∈ S ^ n := mem_function_of_mem_function_of_subset
    (mem_function_range_of_mem_function hv.2)
    (fun x hx ↦ mem_union_iff.mpr (Or.inl hx))
  have hwS : w ∈ S ^ m := mem_function_of_mem_function_of_subset
    (mem_function_range_of_mem_function hw.2)
    (fun x hx ↦ mem_union_iff.mpr (Or.inr hx))
  refine ⟨k,inverse q,compose v q,compose w q,
    ⟨hk,mem_function_of_mem_function_of_subset hq.symm.mem_function hSA⟩,
    compose_function hvS hq.mem_function,compose_function hwS hq.mem_function,?_,?_⟩
  · intro i hi
    rw [value_compose_eq hvS hq.mem_function hi]
    exact hq.inverse_value_value
      (range_subset_of_mem_function hvS _ (value_mem_range hvS hi))
  · intro j hj
    rw [value_compose_eq hwS hq.mem_function hj]
    exact hq.inverse_value_value
      (range_subset_of_mem_function hwS _ (value_mem_range hwS hj))

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem amalgamation_zero_mem_succ {k : V} (hk : k ∈ (ω : V)) :
    (0 : V) ∈ succ k := by
  letI := IsOrdinal.nat hk
  have h : (∅ : V) ∈ succ k :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨k,mem_succ_self k⟩
  simpa only [zero_def] using h

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem amalgamation_succ_mem_succ {k i : V}
    (hk : k ∈ (ω : V)) (hi : i ∈ k) : succ i ∈ succ k := by
  letI := IsOrdinal.nat hk
  letI := IsOrdinal.nat (IsOrdinal.ω.transitive _ hk _ hi)
  exact mem_succ_iff.mpr
    (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem hi))

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Extend an index map by fixing coordinate zero and shifting its old
coordinates. The new graph is an internal function, including when the
native finite domains are nonstandard. -/
theorem exists_internalAssignmentIndexMap {n k σ : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ (ω : V)) (hσ : σ ∈ k ^ n) :
    ∃ ρ ∈ (succ k) ^ (succ n), ρ ‘ (0 : V) = 0 ∧
      ∀ i ∈ n, ρ ‘ (succ i) = succ (σ ‘ i) := by
  obtain ⟨s,hs,hValues⟩ := graph_exists_mem_function_of_definableFunction
    n (succ k) (fun i ↦ succ (σ ‘ i)) (by definability) (by
      intro i hi
      exact amalgamation_succ_mem_succ hk
        (range_subset_of_mem_function hσ _ (value_mem_range hσ hi)))
  have hAssign : IsInternalAssignment (succ k) n s := ⟨hn,hs⟩
  have hz := amalgamation_zero_mem_succ hk
  refine ⟨assignmentPrepend (succ k) n 0 s,(hAssign.prepend hz).2,
    assignmentPrepend_zero hAssign hz,?_⟩
  intro i hi
  rw [assignmentPrepend_succ hAssign hz hi]
  exact value_eq_of_kpair_mem hs ((hValues i hi _).mpr rfl)

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A parameter reindexing lifts to the actual Gödel input assignments,
without replacing or moving their shared carrier input at coordinate zero. -/
theorem exists_internalGodelInputReindex {A n k v u σ : V}
    (hv : IsInternalAssignment A n v) (hu : IsInternalAssignment A k u)
    (hσ : σ ∈ k ^ n) (hValues : ∀ i ∈ n, u ‘ (σ ‘ i) = v ‘ i) :
    ∃ ρ ∈ (succ k) ^ (succ n),
      ∀ i ∈ succ n,
        (internalGodelInputAssignment A k u) ‘ (ρ ‘ i) =
          (internalGodelInputAssignment A n v) ‘ i := by
  obtain ⟨ρ,hρ,hZero,hSucc⟩ := exists_internalAssignmentIndexMap hv.1 hu.1 hσ
  refine ⟨ρ,hρ,?_⟩
  intro i hi
  rcases internalAssignmentIndex_cases hv.1 hi with rfl | ⟨j,hj,rfl⟩
  · rw [hZero,internalGodelInputAssignment_zero hu,internalGodelInputAssignment_zero hv]
  · rw [hSucc j hj,
      internalGodelInputAssignment_succ hu
        (range_subset_of_mem_function hσ _ (value_mem_range hσ hj)),
      internalGodelInputAssignment_succ hv hj,hValues j hj]

/-- Two native finite Gödel input assignments can be evaluated in one
common native finite parameter context. Both maps preserve the carrier
input; repeated element parameters need not have distinct new indices. -/
theorem IsInternalAssignment.amalgamate_godelInputs {A n m v w : V}
    (hv : IsInternalAssignment A n v) (hw : IsInternalAssignment A m w) :
    ∃ k u ρ χ : V, IsInternalAssignment A k u ∧
      ρ ∈ (succ k) ^ (succ n) ∧ χ ∈ (succ k) ^ (succ m) ∧
      (∀ i ∈ succ n,
        (internalGodelInputAssignment A k u) ‘ (ρ ‘ i) =
          (internalGodelInputAssignment A n v) ‘ i) ∧
      (∀ j ∈ succ m,
        (internalGodelInputAssignment A k u) ‘ (χ ‘ j) =
          (internalGodelInputAssignment A m w) ‘ j) := by
  obtain ⟨k,u,σ,τ,hu,hσ,hτ,hvValues,hwValues⟩ := hv.amalgamate hw
  obtain ⟨ρ,hρ,hρValues⟩ := exists_internalGodelInputReindex hv hu hσ hvValues
  obtain ⟨χ,hχ,hχValues⟩ := exists_internalGodelInputReindex hw hu hτ hwValues
  exact ⟨k,u,ρ,χ,hu,hρ,hχ,hρValues,hχValues⟩

end LO.FirstOrder.SetTheory

