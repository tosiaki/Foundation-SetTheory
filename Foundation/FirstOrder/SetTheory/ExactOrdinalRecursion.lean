module

public import Foundation.FirstOrder.SetTheory.BoundedOrdinalRecursion
public import Foundation.FirstOrder.SetTheory.PowerBelowCofinality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Bounded recursion exposing the actual earlier graph, rather than only
its range. This is needed by steps depending on indexed earlier levels. -/
theorem exists_exact_bounded_ordinal_recursion (Step : V → V)
    (hDef : ℒₛₑₜ-function₁[V] Step) {θ M : V} (hθ : IsOrdinal θ)
    (hClosed : ∀ i ∈ θ, ∀ r ∈ M ^ i, Step r ∈ M) :
    ∃ F ∈ M ^ θ, ∀ i ∈ θ, F ‘ i = Step (F ↾ i) := by
  let v := IsOrdinal.transfiniteRecursionValueFn Step
  letI hvd : ℒₛₑₜ-function₁[V] v := IsOrdinal.transfiniteRecursionValueFn_definable Step hDef
  let R := IsOrdinal.transfiniteRecursionValueFnReplacementGraph Step hDef
  have hR α := IsOrdinal.transfiniteRecursionValueFnReplacementGraph_spec Step hDef α
  have hRmem (α : V) (hPrev : ∀ β ∈ α, v β ∈ M) : R α ∈ M ^ α := by
    apply mem_function_of_mem_function_of_subset (family_mem_function (hR α).1 (hR α).2.1)
    intro y hy
    obtain ⟨β, hβy⟩ := mem_range_iff.mp hy
    have hβ : β ∈ α := (hR α).2.1 ▸ mem_domain_of_kpair_mem hβy
    exact ((hR α).2.2 β hβ y).mp hβy ▸ hPrev β hβ
  have hVal (α : V) (hα : IsOrdinal α) : v α = Step (R α) :=
    (IsOrdinal.transfiniteRecursionValueFn_eq_apply_replacementGraph_of_ordinal Step hDef hα).symm
  have hAll : ∀ α : Ordinal V, α.val ∈ θ → v α.val ∈ M := by
    apply transfinite_induction (P := fun α ↦ α ∈ θ → v α ∈ M) (by definability)
    intro α ih hαθ
    have hm := hRmem α.val (fun β hβ ↦ ih ⟨β, α.ordinal.of_mem hβ⟩
      (Ordinal.lt_def.mpr hβ) (hθ.transitive _ hαθ _ hβ))
    rw [hVal α.val α.ordinal]
    exact hClosed α.val hαθ _ hm
  have hMem (α : V) (hα : α ∈ θ) : v α ∈ M := hAll ⟨α, hθ.of_mem hα⟩ hα
  obtain ⟨F, hF, hGraph⟩ := graph_exists_mem_function_of_definableFunction θ M v hvd hMem
  refine ⟨F, hF, ?_⟩
  intro i hi
  have hr := hRmem i (fun j hj ↦ hMem j (hθ.transitive _ hi _ hj))
  have hres := restrict_mem_function_of_subset hF (hθ.transitive _ hi)
  have he : R i = F ↾ i := by
    apply function_ext hr hres
    intro j hj y _ hjy
    exact kpair_mem_restrict_iff.mpr ⟨(hGraph j (hθ.transitive _ hi _ hj) y).mpr
      (((hR i).2.2 j hj y).mp hjy), hj⟩
  rw [value_eq_of_kpair_mem hF ((hGraph i hi _).mpr rfl), hVal i (hθ.of_mem hi), he]

end LO.FirstOrder.SetTheory
