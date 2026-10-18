module

public import Foundation.FirstOrder.SetTheory.Topology
public import Foundation.FirstOrder.SetTheory.CountableUnion
public import Foundation.FirstOrder.SetTheory.GeneratedFilter

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Basis neighborhoods with countable image under the supplied map. -/
noncomputable def countableImageBasis (_T B f : V) : V :=
  {U ∈ B; image f U ≤# (ω : V)}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_countableImageBasis {T B f U : V} :
    U ∈ countableImageBasis T B f ↔ U ∈ B ∧ image f U ≤# (ω : V) := mem_sep_iff

instance countableImageBasis.definable : ℒₛₑₜ-function₃[V] countableImageBasis := by
  have hd : ℒₛₑₜ-relation₄[V] (fun H T B f ↦
    ∀ U, U ∈ H ↔ U ∈ B ∧ image f U ≤# (ω : V)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = countableImageBasis (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_countableImageBasis]

/-- Delete all basis neighborhoods with countable image in one step. -/
noncomputable def countableImageKernel (T B f : V) : V :=
  Topology.space T \ ⋃ˢ countableImageBasis T B f

instance countableImageKernel.definable : ℒₛₑₜ-function₃[V] countableImageKernel := by
  have hd : ℒₛₑₜ-relation₄[V] (fun K T B f ↦ ∀ x,
    x ∈ K ↔ x ∈ Topology.space T ∧ x ∉ ⋃ˢ countableImageBasis T B f) := by definability
  apply hd.of_iff
  intro v
  change v 0 = countableImageKernel (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, countableImageKernel, mem_sdiff_iff]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem countableImageKernel_subset_space (T B f : V) :
    countableImageKernel T B f ⊆ Topology.space T := fun _ hx ↦ (mem_sdiff_iff.mp hx).1

omit [V ⊧ₘ* 𝗭𝗙] in
theorem countableImageKernel_isClosed {T B f : V}
    (hT : IsTopologicalSpace T) (hBasis : IsBasisFor T B) :
    IsClosed T (countableImageKernel T B f) := by
  apply hT.sdiff_isClosed
  apply hT.sUnion_mem
  exact fun U hU ↦ hBasis.mem_topology (mem_countableImageBasis.mp hU).1

private theorem union_countable (hCC : HasCountableChoice V) {A C : V}
    (hA : A ≤# (ω : V)) (hC : C ≤# (ω : V)) : A ∪ C ≤# (ω : V) := by
  obtain ⟨n, hn, he⟩ := (IsFinite.singleton A).union (IsFinite.singleton C)
  have hPair : ({A} ∪ {C} : V) ≤# (ω : V) :=
    he.le.trans (cardLE_of_subset (IsOrdinal.ω.transitive _ hn))
  have hAll : ∀ D ∈ ({A} ∪ {C} : V), D ≤# (ω : V) := by
    intro D hD
    rcases mem_union_iff.mp hD with hD | hD
    · exact (mem_singleton_iff.mp hD).symm ▸ hA
    · exact (mem_singleton_iff.mp hD).symm ▸ hC
  have hUnion : ⋃ˢ ({A} ∪ {C} : V) = A ∪ C := by
    ext x
    simp only [mem_sUnion_iff, mem_union_iff, mem_singleton_iff]
    constructor
    · rintro ⟨D, rfl | rfl, hx⟩ <;> tauto
    · rintro (hx | hx)
      · exact ⟨A, Or.inl rfl, hx⟩
      · exact ⟨C, Or.inr rfl, hx⟩
  exact hUnion ▸ hCC.sUnion_countable hPair hAll

/-- The deleted open part has countable image. Countable choice is used
only to take the union of the countable images of the bad basis members. -/
theorem countableImageKernel_discarded_image_countable {T B f Y : V}
    (hCC : HasCountableChoice V) (hCount : B ≤# (ω : V))
    (hf : f ∈ Y ^ (Topology.space T)) :
    image f (⋃ˢ countableImageBasis T B f) ≤# (ω : V) := by
  let H := countableImageBasis T B f
  have hHCount : H ≤# (ω : V) :=
    (cardLE_of_subset (show H ⊆ B from sep_subset)).trans hCount
  obtain ⟨d, hd, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    H (℘ Y) (fun U ↦ image f U) (by definability)
    (fun _ _ ↦ mem_power_iff.mpr (image_subset_of_mem_function hf))
  have hVal U hU : d ‘ U = image f U := value_eq_of_kpair_mem hd ((hGraph U hU _).mpr rfl)
  have hUnionCount : ⋃ˢ range d ≤# (ω : V) := by
    apply hCC.sUnion_countable (range_cardLE_omega_of_mem_function_of_cardLE_omega hHCount hd)
    intro C hC
    obtain ⟨U, hUC⟩ := mem_range_iff.mp hC
    have hU := (mem_of_mem_functions hd hUC).1
    rw [← value_eq_of_kpair_mem hd hUC]
    rw [hVal U hU]
    exact (mem_countableImageBasis.mp hU).2
  apply (cardLE_of_subset (show image f (⋃ˢ H) ⊆ ⋃ˢ range d from ?_)).trans hUnionCount
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
  obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp hx
  exact mem_sUnion_iff.mpr ⟨d ‘ U, value_mem_range hd hU,
    (hVal U hU).symm ▸ mem_image_iff.mpr ⟨x, hxU, hxy⟩⟩

/-- Every nonempty relatively open portion of the one-step kernel has
uncountable image. The map need not be continuous. -/
theorem countableImageKernel_open_image_uncountable {T B f Y U : V}
    (_hT : IsTopologicalSpace T) (hCC : HasCountableChoice V)
    (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V))
    (hf : f ∈ Y ^ (Topology.space T)) (hU : U ∈ Topology.topology T)
    (hNe : IsNonempty (countableImageKernel T B f ∩ U)) :
    ¬ image f (countableImageKernel T B f ∩ U) ≤# (ω : V) := by
  classical
  intro hSmall
  obtain ⟨x, hx⟩ := hNe
  obtain ⟨hxK, hxU⟩ := mem_inter_iff.mp hx
  obtain ⟨W, hWB, hxW, hWU⟩ := hBasis.exists_subset_of_open hU hxU
  have hRemoved := countableImageKernel_discarded_image_countable hCC hCount hf
  have hCover : image f W ⊆ image f (countableImageKernel T B f ∩ U) ∪
      image f (⋃ˢ countableImageBasis T B f) := by
    intro y hy
    obtain ⟨z, hzW, hzy⟩ := mem_image_iff.mp hy
    by_cases hzK : z ∈ countableImageKernel T B f
    · exact mem_union_iff.mpr (Or.inl (mem_image_iff.mpr
        ⟨z, mem_inter_iff.mpr ⟨hzK, hWU z hzW⟩, hzy⟩))
    · have hzS := (mem_of_mem_functions hf hzy).1
      have hzN : z ∈ ⋃ˢ countableImageBasis T B f := by
        by_contra hzNot
        exact hzK (mem_sdiff_iff.mpr ⟨hzS, hzNot⟩)
      exact mem_union_iff.mpr (Or.inr (mem_image_iff.mpr ⟨z, hzN, hzy⟩))
  have hWSmall := (cardLE_of_subset hCover).trans (union_countable hCC hSmall hRemoved)
  exact (mem_sdiff_iff.mp hxK).2 (mem_sUnion_iff.mpr
    ⟨W, mem_countableImageBasis.mpr ⟨hWB, hWSmall⟩, hxW⟩)

/-- An uncountable total image stays uncountable on the closed kernel. -/
theorem countableImageKernel_image_uncountable {T B f Y : V}
    (hCC : HasCountableChoice V) (hCount : B ≤# (ω : V))
    (hf : f ∈ Y ^ (Topology.space T)) (hUncount : ¬ range f ≤# (ω : V)) :
    ¬ image f (countableImageKernel T B f) ≤# (ω : V) := by
  classical
  intro hSmall
  apply hUncount
  have hRemoved := countableImageKernel_discarded_image_countable hCC hCount hf
  apply (cardLE_of_subset (show range f ⊆ image f (countableImageKernel T B f) ∪
    image f (⋃ˢ countableImageBasis T B f) from ?_)).trans (union_countable hCC hSmall hRemoved)
  intro y hy
  obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
  by_cases hxK : x ∈ countableImageKernel T B f
  · exact mem_union_iff.mpr (Or.inl (mem_image_iff.mpr ⟨x, hxK, hxy⟩))
  · have hxS := (mem_of_mem_functions hf hxy).1
    have hxN : x ∈ ⋃ˢ countableImageBasis T B f := by
      by_contra hxNot
      exact hxK (mem_sdiff_iff.mpr ⟨hxS, hxNot⟩)
    exact mem_union_iff.mpr (Or.inr (mem_image_iff.mpr ⟨x, hxN, hxy⟩))

/-- A second-countable source has a closed image-condensation kernel:
the whole image and every nonempty relatively open part are uncountable.
Neither continuity nor a separation axiom on either space is required. -/
theorem exists_uncountable_image_kernel {T B f Y : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V)
    (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V))
    (hf : f ∈ Y ^ (Topology.space T)) (hUncount : ¬ range f ≤# (ω : V)) :
    ∃ K, IsClosed T K ∧ ¬ image f K ≤# (ω : V) ∧
      ∀ U ∈ Topology.topology T, IsNonempty (K ∩ U) → ¬ image f (K ∩ U) ≤# (ω : V) :=
  ⟨countableImageKernel T B f, countableImageKernel_isClosed hT hBasis,
    countableImageKernel_image_uncountable hCC hCount hf hUncount,
    fun _ hU hNe ↦ countableImageKernel_open_image_uncountable hT hCC hBasis hCount hf hU hNe⟩

end LO.FirstOrder.SetTheory
