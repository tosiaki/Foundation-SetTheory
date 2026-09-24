module

public import Foundation.FirstOrder.SetTheory.ClubFilter

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Strict increase and continuity at nonzero limit indices, with internal ordinal domains. -/
def IsNormalOrdinalFunction (f α β : V) : Prop :=
  IsOrdinal α ∧ IsOrdinal β ∧ IsStrictIncreasingFunction f α β ∧
    ∀ δ ∈ α, IsLimitOrdinal δ → f ‘ δ = ⋃ˢ (f “ δ)

/-- A normal self-map of a cardinal; the range need only be a subset of the cardinal. -/
def IsNormalOnCardinal (f κ : V) : Prop := IsCardinal κ ∧ IsNormalOrdinalFunction f κ κ

instance IsNormalOrdinalFunction.definable : ℒₛₑₜ-relation₃[V] IsNormalOrdinalFunction := by
  unfold IsNormalOrdinalFunction
  definability
instance IsNormalOnCardinal.definable : ℒₛₑₜ-relation[V] IsNormalOnCardinal := by
  unfold IsNormalOnCardinal
  definability

theorem ordinal_function_value_mem_image {f α β S i : V} (hf : f ∈ β ^ α)
    (hi : i ∈ α) (hiS : i ∈ S) : f ‘ i ∈ f “ S := by
  obtain ⟨y, hy⟩ := (exists_unique_of_mem_function hf i hi).exists
  exact (value_eq_of_kpair_mem hf hy).symm ▸ mem_image_iff.mpr ⟨i, hiS, hy⟩

/-- An inherited order enumeration of a closed set is continuous at limit indices. -/
theorem IsOrderIso.normal_of_closed {f α C κ : V} (hα : IsOrdinal α)
    (hf : IsOrderIso (IsOrdinal.memRelOn α) α (IsOrdinal.memRelOn C) C f)
    (hC : IsClosedInOrdinal C κ) : IsNormalOrdinalFunction f α κ := by
  have hFun := mem_function_of_mem_function_of_subset hf.mem_function hC.2.1
  have hStrict : IsStrictIncreasingFunction f α κ := ⟨hFun, by
    intro i hi j hj hij
    exact (IsOrdinal.kpair_mem_memRelOn_iff.mp
      ((hf.rel_iff hi hj).mp (IsOrdinal.kpair_mem_memRelOn_iff.mpr ⟨hi, hj, hij⟩))).2.2⟩
  have hval (i : V) (hi : i ∈ α) : f ‘ i ∈ κ :=
    range_subset_of_mem_function hFun _ (value_mem_range hFun hi)
  refine ⟨hα, hC.1, hStrict, ?_⟩
  intro δ hδ hlim
  let s := ⋃ˢ (f “ δ)
  have hImage : (f “ δ) ⊆ C := image_subset_of_mem_function hf.mem_function
  have hsOrd : IsOrdinal s := IsOrdinal.sUnion (fun y hy ↦ hC.1.of_mem (hC.2.1 y (hImage y hy)))
  have hsSub : s ⊆ f ‘ δ := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i, hiδ, hiy⟩ := mem_image_iff.mp hy
    have hi := hα.transitive δ hδ i hiδ
    have he := value_eq_of_kpair_mem hf.mem_function hiy
    exact (hC.1.of_mem (hval δ hδ)).transitive _ (he ▸ hStrict.2 i hi δ hδ hiδ) x hxy
  have hsκ : s ∈ κ := by
    letI := hsOrd
    letI := hC.1.of_mem (hval δ hδ)
    rcases IsOrdinal.subset_iff.mp hsSub with he | hm
    · exact he.symm ▸ hval δ hδ
    · exact hC.1.transitive _ (hval δ hδ) s hm
  have hImageNe : IsNonempty (f “ δ) := by
    obtain ⟨i, hiδ⟩ := ne_empty_iff_isNonempty.mp (show δ ≠ ∅ by simpa [zero_def] using hlim.2.1)
    exact ⟨f ‘ i, ordinal_function_value_mem_image hf.mem_function (hα.transitive δ hδ i hiδ) hiδ⟩
  have hsC := hC.sup_mem hImage hImageNe hsκ
  have hsRange : s ∈ range f := hf.range_eq.symm ▸ hsC
  obtain ⟨i, his⟩ := mem_range_iff.mp hsRange
  have hi := (mem_of_mem_functions hf.mem_function his).1
  have he := value_eq_of_kpair_mem hf.mem_function his
  letI := hα.of_mem hi
  letI := hlim.1
  rcases IsOrdinal.mem_trichotomy (α := i) (β := δ) with hid | hid | hdi
  · have hsiδ := hlim.succ_mem hid
    have hsi := hα.transitive δ hδ _ hsiδ
    have hfiS : f ‘ i ∈ s := mem_sUnion_iff.mpr
      ⟨f ‘ (succ i), ordinal_function_value_mem_image hf.mem_function hsi hsiδ,
        hStrict.2 i hi (succ i) hsi (mem_succ_self i)⟩
    exact (mem_irrefl s (he ▸ hfiS)).elim
  · exact (congrArg (fun k ↦ f ‘ k) hid.symm).trans he
  · have hfs : f ‘ δ ∈ s := he ▸ hStrict.2 δ hδ i hi hdi
    exact (mem_irrefl (f ‘ δ) (hsSub _ hfs)).elim

variable [V ⊧ₘ* 𝗭𝗙]

/-- Regularity forces the inherited order type of a club to be the whole cardinal. -/
theorem IsClubInOrdinal.exists_normal_enumeration {C κ : V} (hC : IsClubInOrdinal C κ)
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ⊆ κ) :
    ∃ f : V, IsNormalOnCardinal f κ ∧
      IsOrderIso (IsOrdinal.memRelOn κ) κ (IsOrdinal.memRelOn C) C f := by
  letI := hκ.1
  let hwo := IsOrdinal.wellOrderOn_memRelOn_subset (α := κ) hC.1.2.1
  let α := Ordinal.wellOrderTypeVal (IsOrdinal.memRelOn C) C hwo
  have hαord := (Ordinal.wellOrderTypeVal_spec (IsOrdinal.memRelOn C) C hwo).1
  have hακ : α ⊆ κ := wellOrderTypeVal_memRelOn_subset_subset hC.1.2.1
  have hκα : κ ⊆ α := by
    have hh := cofinality_subset_wellOrderTypeVal_memRelOn_of_isCofinal
      (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω) hC.2.2
    exact hreg ▸ hh
  have he : α = κ := subset_antisymm hακ hκα
  obtain ⟨f, hf⟩ := Ordinal.wellOrderType_isOrderIso (S := IsOrdinal.memRelOn C) (Y := C) (hSwo := hwo)
  have hfκ : IsOrderIso (IsOrdinal.memRelOn κ) κ (IsOrdinal.memRelOn C) C f := he ▸ hf
  exact ⟨f, ⟨hκ, hfκ.normal_of_closed hκ.1 hC.1⟩, hfκ⟩

end LO.FirstOrder.SetTheory
