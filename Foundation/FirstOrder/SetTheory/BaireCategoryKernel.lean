module

public import Foundation.FirstOrder.SetTheory.MeagerSets

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Basis neighborhoods on which the original set is meager. The original
set need not itself have the Baire property. -/
noncomputable def meagerBasisNeighborhoods (T B A : V) : V :=
  {U ∈ B; IsMeager T (A ∩ U)}

@[simp] theorem mem_meagerBasisNeighborhoods {T B A U : V} :
    U ∈ meagerBasisNeighborhoods T B A ↔ U ∈ B ∧ IsMeager T (A ∩ U) := mem_sep_iff

instance meagerBasisNeighborhoods.definable : ℒₛₑₜ-function₃[V] meagerBasisNeighborhoods := by
  have hd : ℒₛₑₜ-relation₄[V] (fun H T B A ↦
    ∀ U, U ∈ H ↔ U ∈ B ∧ IsMeager T (A ∩ U)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = meagerBasisNeighborhoods (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_meagerBasisNeighborhoods]

/-- The carrier-relative kernel obtained by deleting all basis
neighborhoods on which A is meager. -/
noncomputable def baireCategoryKernel (T B A : V) : V :=
  Topology.space T \ ⋃ˢ (meagerBasisNeighborhoods T B A)

instance baireCategoryKernel.definable : ℒₛₑₜ-function₃[V] baireCategoryKernel := by
  have hd : ℒₛₑₜ-relation₄[V] (fun K T B A ↦
    ∀ x, x ∈ K ↔ x ∈ Topology.space T ∧ x ∉ ⋃ˢ (meagerBasisNeighborhoods T B A)) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = baireCategoryKernel (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, baireCategoryKernel, mem_sdiff_iff]

theorem baireCategoryKernel_subset_space (T B A : V) :
    baireCategoryKernel T B A ⊆ Topology.space T :=
  fun _ hx ↦ (mem_sdiff_iff.mp hx).1

/-- A kernel point has a nonmeager intersection with A in every basis
neighborhood that contains it. No countability or Baire-space assumption
is needed for this exact local criterion. -/
@[simp] theorem mem_baireCategoryKernel {T B A x : V} :
    x ∈ baireCategoryKernel T B A ↔ x ∈ Topology.space T ∧
      ∀ U ∈ B, x ∈ U → ¬ IsMeager T (A ∩ U) := by
  constructor
  · intro hx
    obtain ⟨hxT, hxNot⟩ := mem_sdiff_iff.mp hx
    refine ⟨hxT, ?_⟩
    intro U hUB hxU hMeager
    exact hxNot (mem_sUnion_iff.mpr
      ⟨U, mem_meagerBasisNeighborhoods.mpr ⟨hUB, hMeager⟩, hxU⟩)
  · rintro ⟨hxT, hAll⟩
    apply mem_sdiff_iff.mpr
    refine ⟨hxT, ?_⟩
    intro hxUnion
    obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp hxUnion
    obtain ⟨hUB, hMeager⟩ := mem_meagerBasisNeighborhoods.mp hU
    exact hAll U hUB hxU hMeager

/-- Closedness needs only that the supplied neighborhood family consists
of open sets; the family need not be a basis or countable. -/
theorem baireCategoryKernel_isClosed_of_open_family {T B A : V}
    (hT : IsTopologicalSpace T) (hOpen : B ⊆ Topology.topology T) :
    IsClosed T (baireCategoryKernel T B A) := by
  apply hT.sdiff_isClosed
  apply hT.sUnion_mem
  intro U hU
  exact hOpen U (mem_meagerBasisNeighborhoods.mp hU).1

theorem baireCategoryKernel_isClosed {T B A : V}
    (hT : IsTopologicalSpace T) (hBasis : IsBasisFor T B) :
    IsClosed T (baireCategoryKernel T B A) :=
  baireCategoryKernel_isClosed_of_open_family hT (fun _U hU ↦ hBasis.mem_topology hU)

/-- When B is a basis, the kernel criterion is independent of restricting
the test neighborhoods to B: all open neighborhoods have nonmeager local
intersection with A. -/
theorem mem_baireCategoryKernel_iff_open {T B A x : V} (hBasis : IsBasisFor T B) :
    x ∈ baireCategoryKernel T B A ↔ x ∈ Topology.space T ∧
      ∀ U ∈ Topology.topology T, x ∈ U → ¬ IsMeager T (A ∩ U) := by
  constructor
  · intro hx
    obtain ⟨hxT, hAll⟩ := mem_baireCategoryKernel.mp hx
    refine ⟨hxT, ?_⟩
    intro U hU hxU hMeager
    obtain ⟨W, hWB, hxW, hWU⟩ := hBasis.exists_subset_of_open hU hxU
    apply hAll W hWB hxW
    apply hMeager.of_subset
    intro y hy
    obtain ⟨hyA, hyW⟩ := mem_inter_iff.mp hy
    exact mem_inter_iff.mpr ⟨hyA, hWU y hyW⟩
  · rintro ⟨hxT, hAll⟩
    exact mem_baireCategoryKernel.mpr
      ⟨hxT, fun U hUB hxU ↦ hAll U (hBasis.mem_topology hUB) hxU⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- For any countable neighborhood family, A outside its kernel is
meager. The intersection pieces are a definable image of the selected
family. Countable choice is used only by countable meager-union closure;
no witness family of local covers is selected here. -/
theorem baireCategoryKernel_residual_meager_of_countable {T B A : V}
    (hCC : HasCountableChoice V) (hCount : B ≤# (ω : V))
    (hAX : A ⊆ Topology.space T) :
    IsMeager T (A \ baireCategoryKernel T B A) := by
  classical
  let H : V := meagerBasisNeighborhoods T B A
  have hHCount : H ≤# (ω : V) :=
    (cardLE_of_subset (show H ⊆ B from sep_subset)).trans hCount
  obtain ⟨d, hd, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    H (meagerSets T) (fun U ↦ A ∩ U) (by definability)
    (fun U hU ↦ mem_meagerSets.mpr (mem_meagerBasisNeighborhoods.mp hU).2)
  have hVal U hU : d ‘ U = A ∩ U :=
    value_eq_of_kpair_mem hd ((hGraph U hU _).mpr rfl)
  have hUnionMeager := isMeager_sUnion hCC
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hHCount hd)
    (fun D hD ↦ mem_meagerSets.mp (range_subset_of_mem_function hd D hD))
  apply hUnionMeager.of_subset
  intro x hx
  obtain ⟨hxA, hxNotKernel⟩ := mem_sdiff_iff.mp hx
  have hxUnion : x ∈ ⋃ˢ H := by
    by_contra hxNotUnion
    exact hxNotKernel (mem_sdiff_iff.mpr ⟨hAX x hxA, hxNotUnion⟩)
  obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp hxUnion
  refine mem_sUnion_iff.mpr ⟨d ‘ U, value_mem_range hd hU, ?_⟩
  rw [hVal U hU]
  exact mem_inter_iff.mpr ⟨hxA, hxU⟩

/-- The countable-basis interface to the meager residual theorem. It
requires neither the Baire property of A nor a Baire-space assumption. -/
theorem baireCategoryKernel_residual_meager {T B A : V}
    (hCC : HasCountableChoice V) (_hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V))
    (hAX : A ⊆ Topology.space T) :
    IsMeager T (A \ baireCategoryKernel T B A) :=
  baireCategoryKernel_residual_meager_of_countable hCC hCount hAX

end LO.FirstOrder.SetTheory
