module

public import Foundation.FirstOrder.SetTheory.SmallSubsetUnions
public import Foundation.FirstOrder.SetTheory.StationaryCofinalMatrix
public import Foundation.FirstOrder.SetTheory.Recursion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A fresh choice on all subsets of size below θ gives an internal injection
of length θ. The choice operation may impose additional conditions. -/
theorem exists_fresh_cardinal_sequence (hAC : HasChoice V) {g M θ : V}
    (hθ : IsCardinal θ) (hg : g ∈ M ^ subsetsBelowCardinality M θ)
    (hFresh : ∀ A ∈ subsetsBelowCardinality M θ, g ‘ A ∉ A) :
    ∃ F ∈ M ^ θ, Injective F ∧
      ∀ i ∈ θ, (F “ i) ∈ subsetsBelowCardinality M θ ∧ F ‘ i = g ‘ (F “ i) := by
  let Step : V → V := fun r ↦ g ‘ (range r)
  have hd : ℒₛₑₜ-function₁[V] Step := by unfold Step; definability
  let v := IsOrdinal.transfiniteRecursionValueFn Step
  letI hvd : ℒₛₑₜ-function₁[V] v := IsOrdinal.transfiniteRecursionValueFn_definable Step hd
  let R := IsOrdinal.transfiniteRecursionValueFnReplacementGraph Step hd
  have hR α := IsOrdinal.transfiniteRecursionValueFnReplacementGraph_spec Step hd α
  have hRmem (α : V) (hPrev : ∀ β ∈ α, v β ∈ M) : R α ∈ M ^ α := by
    apply mem_function_of_mem_function_of_subset (family_mem_function (hR α).1 (hR α).2.1)
    intro y hy
    obtain ⟨β,hβy⟩ := mem_range_iff.mp hy
    have hβ : β ∈ α := (hR α).2.1 ▸ mem_domain_of_kpair_mem hβy
    exact ((hR α).2.2 β hβ y).mp hβy ▸ hPrev β hβ
  have hSmall {α q : V} (hα : α ∈ θ) (hq : q ∈ M ^ α) :
      range q ∈ subsetsBelowCardinality M θ := by
    have hle := hAC.range_cardLE hq
    have hαθ := cardLE_of_subset (hθ.1.transitive _ hα)
    exact (mem_subsetsBelowCardinality_iff_of_isCardinal hθ).mpr
      ⟨range_subset_of_mem_function hq,hle.trans hαθ,
        fun h ↦ hθ.2 α hα ⟨hαθ,h.trans hle⟩⟩
  have hVal (α : V) (hα : IsOrdinal α) : v α = g ‘ (range (R α)) :=
    (IsOrdinal.transfiniteRecursionValueFn_eq_apply_replacementGraph_of_ordinal Step hd hα).symm
  have hAll : ∀ α : Ordinal V, α.val ∈ θ → v α.val ∈ M := by
    apply transfinite_induction (P := fun α ↦ α ∈ θ → v α ∈ M) (by definability)
    intro α ih hαθ
    have hm := hRmem α.val (fun β hβ ↦ ih ⟨β,α.ordinal.of_mem hβ⟩
      (Ordinal.lt_def.mpr hβ) (hθ.1.transitive _ hαθ _ hβ))
    rw [hVal α.val α.ordinal]
    exact range_subset_of_mem_function hg _ (value_mem_range hg (hSmall hαθ hm))
  have hMem (α : V) (hα : α ∈ θ) : v α ∈ M := hAll ⟨α,hθ.1.of_mem hα⟩ hα
  obtain ⟨F,hF,hGraph⟩ := graph_exists_mem_function_of_definableFunction θ M v hvd hMem
  have hFV i (hi : i ∈ θ) : F ‘ i = v i := value_eq_of_kpair_mem hF ((hGraph i hi _).mpr rfl)
  have hImage i (hi : i ∈ θ) : range (R i) = (F “ i) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hjx⟩ := mem_range_iff.mp hx
      have hj : j ∈ i := (hR i).2.1 ▸ mem_domain_of_kpair_mem hjx
      exact mem_image_iff.mpr ⟨j,hj,(hGraph j (hθ.1.transitive _ hi _ hj) x).mpr
        (((hR i).2.2 j hj x).mp hjx)⟩
    · intro hx
      obtain ⟨j,hj,hjx⟩ := mem_image_iff.mp hx
      exact mem_range_of_kpair_mem (((hR i).2.2 j hj x).mpr
        ((hGraph j (hθ.1.transitive _ hi _ hj) x).mp hjx))
  have hSpec i (hi : i ∈ θ) : (F “ i) ∈ subsetsBelowCardinality M θ ∧ F ‘ i = g ‘ (F “ i) := by
    refine ⟨(hImage i hi) ▸ hSmall hi (hRmem i (fun j hj ↦ hMem j (hθ.1.transitive _ hi _ hj))),?_⟩
    rw [hFV i hi,hVal i (hθ.1.of_mem hi),hImage i hi]
  have hNew i (hi : i ∈ θ) : F ‘ i ∉ (F “ i) := (hSpec i hi).2.symm ▸ hFresh _ (hSpec i hi).1
  refine ⟨F,hF,?_,hSpec⟩
  intro i j x hix hjx
  have hi := (mem_of_mem_functions hF hix).1
  have hj := (mem_of_mem_functions hF hjx).1
  letI := hθ.1.of_mem hi
  letI := hθ.1.of_mem hj
  rcases IsOrdinal.mem_trichotomy (α := i) (β := j) with hij | he | hji
  · exact False.elim (hNew j hj ((value_eq_of_kpair_mem hF hjx).symm ▸ mem_image_iff.mpr ⟨i,hij,hix⟩))
  · exact he
  · exact False.elim (hNew i hi ((value_eq_of_kpair_mem hF hix).symm ▸ mem_image_iff.mpr ⟨j,hji,hjx⟩))

/-- The successor-cardinal specialization of fresh cardinal recursion. -/
theorem exists_fresh_ordinal_sequence (hAC : HasChoice V) {g M κ : V}
    (hκ : IsCardinal κ) (hg : g ∈ M ^ subsetsBelowCardinality M (hartogs κ))
    (hFresh : ∀ A ∈ subsetsBelowCardinality M (hartogs κ), g ‘ A ∉ A) :
    ∃ F ∈ M ^ hartogs κ, Injective F ∧
      ∀ i ∈ hartogs κ, (F “ i) ∈ subsetsBelowCardinality M (hartogs κ) ∧ F ‘ i = g ‘ (F “ i) :=
  exists_fresh_cardinal_sequence hAC (hartogs_least_cardinal_above_of_isCardinal hκ).1 hg hFresh

end LO.FirstOrder.SetTheory
