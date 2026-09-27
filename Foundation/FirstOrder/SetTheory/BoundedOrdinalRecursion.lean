module

public import Foundation.FirstOrder.SetTheory.Recursion
public import Foundation.FirstOrder.SetTheory.CardinalSum

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Set-bounded ordinal recursion with access to the entire earlier graph.
No choice is required once the definable step operation is given. -/
theorem exists_bounded_ordinal_recursion (Step : V → V)
    (hDef : ℒₛₑₜ-function₁[V] Step) {θ M : V} (hθ : IsOrdinal θ)
    (hClosed : ∀ i ∈ θ, ∀ r ∈ M ^ i, Step r ∈ M) :
    ∃ F ∈ M ^ θ, ∀ i ∈ θ, ∃ r ∈ M ^ i,
      range r = (F “ i) ∧ F ‘ i = Step r := by
  let v := IsOrdinal.transfiniteRecursionValueFn Step
  letI hvd : ℒₛₑₜ-function₁[V] v := IsOrdinal.transfiniteRecursionValueFn_definable Step hDef
  let R := IsOrdinal.transfiniteRecursionValueFnReplacementGraph Step hDef
  have hR α := IsOrdinal.transfiniteRecursionValueFnReplacementGraph_spec Step hDef α
  have hRmem (α : V) (hPrev : ∀ β ∈ α, v β ∈ M) : R α ∈ M ^ α := by
    apply mem_function_of_mem_function_of_subset (family_mem_function (hR α).1 (hR α).2.1)
    intro y hy
    obtain ⟨β,hβy⟩ := mem_range_iff.mp hy
    have hβ : β ∈ α := (hR α).2.1 ▸ mem_domain_of_kpair_mem hβy
    exact ((hR α).2.2 β hβ y).mp hβy ▸ hPrev β hβ
  have hVal (α : V) (hα : IsOrdinal α) : v α = Step (R α) :=
    (IsOrdinal.transfiniteRecursionValueFn_eq_apply_replacementGraph_of_ordinal Step hDef hα).symm
  have hAll : ∀ α : Ordinal V, α.val ∈ θ → v α.val ∈ M := by
    apply transfinite_induction (P := fun α ↦ α ∈ θ → v α ∈ M) (by definability)
    intro α ih hαθ
    have hm := hRmem α.val (fun β hβ ↦ ih ⟨β,α.ordinal.of_mem hβ⟩
      (Ordinal.lt_def.mpr hβ) (hθ.transitive _ hαθ _ hβ))
    rw [hVal α.val α.ordinal]
    exact hClosed α.val hαθ _ hm
  have hMem (α : V) (hα : α ∈ θ) : v α ∈ M := hAll ⟨α,hθ.of_mem hα⟩ hα
  obtain ⟨F,hF,hGraph⟩ := graph_exists_mem_function_of_definableFunction θ M v hvd hMem
  have hFV i (hi : i ∈ θ) : F ‘ i = v i := value_eq_of_kpair_mem hF ((hGraph i hi _).mpr rfl)
  refine ⟨F,hF,fun i hi ↦ ⟨R i,hRmem i (fun j hj ↦ hMem j (hθ.transitive _ hi _ hj)),?_,?_⟩⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨j,hjx⟩ := mem_range_iff.mp hx
      have hj : j ∈ i := (hR i).2.1 ▸ mem_domain_of_kpair_mem hjx
      exact mem_image_iff.mpr ⟨j,hj,(hGraph j (hθ.transitive _ hi _ hj) x).mpr
        (((hR i).2.2 j hj x).mp hjx)⟩
    · intro hx
      obtain ⟨j,hj,hjx⟩ := mem_image_iff.mp hx
      exact mem_range_of_kpair_mem (((hR i).2.2 j hj x).mpr
        ((hGraph j (hθ.transitive _ hi _ hj) x).mp hjx))
  · exact (hFV i hi).trans (hVal i (hθ.of_mem hi))

end LO.FirstOrder.SetTheory
