module

public import Foundation.FirstOrder.SetTheory.CardinalSum
public import Foundation.FirstOrder.SetTheory.Recursion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Iterate an extensive operation, first collecting the seed and every
preceding stage. This formulation handles successor and limit stages uniformly.
Choice is not needed once the operation has been supplied as an internal function. -/
theorem exists_extensive_ordinal_iteration {g Z θ S : V} (hθ : IsOrdinal θ)
    (hg : g ∈ Z ^ Z) (hExt : ∀ B ∈ Z, B ⊆ g ‘ B)
    (hUnion : ∀ α ∈ θ, ∀ r ∈ Z ^ α, S ∪ ⋃ˢ range r ∈ Z) :
    ∃ F ∈ Z ^ θ,
      (∀ j ∈ θ, S ⊆ F ‘ j) ∧
      (∀ i ∈ θ, ∀ j ∈ θ, i ⊆ j → F ‘ i ⊆ F ‘ j) ∧
      ∀ j ∈ θ, ∃ B ∈ Z, (∀ i ∈ j, F ‘ i ⊆ B) ∧ F ‘ j = g ‘ B := by
  let Step : V → V := fun r ↦ g ‘ (S ∪ ⋃ˢ range r)
  have hd : ℒₛₑₜ-function₁[V] Step := by unfold Step; definability
  let v := IsOrdinal.transfiniteRecursionValueFn Step
  letI hvd : ℒₛₑₜ-function₁[V] v := IsOrdinal.transfiniteRecursionValueFn_definable Step hd
  let R := IsOrdinal.transfiniteRecursionValueFnReplacementGraph Step hd
  have hR α := IsOrdinal.transfiniteRecursionValueFnReplacementGraph_spec Step hd α
  have hRmem (α : V) (hPrev : ∀ β ∈ α, v β ∈ Z) : R α ∈ Z ^ α := by
    apply mem_function_of_mem_function_of_subset (family_mem_function (hR α).1 (hR α).2.1)
    intro y hy
    obtain ⟨β,hβy⟩ := mem_range_iff.mp hy
    have hβ : β ∈ α := (hR α).2.1 ▸ mem_domain_of_kpair_mem hβy
    exact ((hR α).2.2 β hβ y).mp hβy ▸ hPrev β hβ
  have hVal (α : V) (hα : IsOrdinal α) : v α = g ‘ (S ∪ ⋃ˢ range (R α)) :=
    (IsOrdinal.transfiniteRecursionValueFn_eq_apply_replacementGraph_of_ordinal Step hd hα).symm
  have hAll : ∀ α : Ordinal V, α.val ∈ θ → v α.val ∈ Z := by
    apply transfinite_induction (P := fun α ↦ α ∈ θ → v α ∈ Z) (by definability)
    intro α ih hαθ
    have hm := hRmem α.val (fun β hβ ↦ ih ⟨β,α.ordinal.of_mem hβ⟩
      (Ordinal.lt_def.mpr hβ) (hθ.transitive _ hαθ _ hβ))
    rw [hVal α.val α.ordinal]
    exact range_subset_of_mem_function hg _ (value_mem_range hg (hUnion α.val hαθ _ hm))
  have hMem (α : V) (hα : α ∈ θ) : v α ∈ Z := hAll ⟨α,hθ.of_mem hα⟩ hα
  obtain ⟨F,hF,hGraph⟩ := graph_exists_mem_function_of_definableFunction θ Z v hvd hMem
  have hFV j (hj : j ∈ θ) : F ‘ j = v j := value_eq_of_kpair_mem hF ((hGraph j hj _).mpr rfl)
  have hBase j (hj : j ∈ θ) : S ∪ ⋃ˢ range (R j) ∈ Z :=
    hUnion j hj _ (hRmem j (fun i hi ↦ hMem i (hθ.transitive _ hj _ hi)))
  have hPrev j (hj : j ∈ θ) i (hi : i ∈ j) : F ‘ i ⊆ S ∪ ⋃ˢ range (R j) := by
    rw [hFV i (hθ.transitive _ hj _ hi)]
    exact subset_trans (subset_sUnion_of_mem
      (mem_range_of_kpair_mem (((hR j).2.2 i hi _).mpr rfl))) (subset_union_right _ _)
  have hEq j (hj : j ∈ θ) : F ‘ j = g ‘ (S ∪ ⋃ˢ range (R j)) :=
    (hFV j hj).trans (hVal j (hθ.of_mem hj))
  refine ⟨F,hF,?_,?_,?_⟩
  · intro j hj
    rw [hEq j hj]
    exact subset_trans (subset_union_left _ _) (hExt _ (hBase j hj))
  · intro i hi j hj hij
    letI := hθ.of_mem hi
    letI := hθ.of_mem hj
    rcases IsOrdinal.subset_iff.mp hij with he | hij
    · exact he ▸ subset_refl (F ‘ i)
    · exact subset_trans (hPrev j hj i hij) ((hEq j hj).symm ▸ hExt _ (hBase j hj))
  · intro j hj
    exact ⟨_,hBase j hj,fun i hi ↦ hPrev j hj i hi,hEq j hj⟩

end LO.FirstOrder.SetTheory
