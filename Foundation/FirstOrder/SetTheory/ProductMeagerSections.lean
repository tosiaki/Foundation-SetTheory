module

public import Foundation.FirstOrder.SetTheory.ProductNowhereDenseSections

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The first coordinates whose vertical sections are not meager. All
sections and exceptional sets are bounded by their respective carriers. -/
noncomputable def nonmeagerProductSections (S T A : V) : V :=
  {x ∈ Topology.space S; ¬ IsMeager T (productVerticalSection T A x)}

@[simp] theorem mem_nonmeagerProductSections {S T A x : V} :
    x ∈ nonmeagerProductSections S T A ↔
      x ∈ Topology.space S ∧ ¬ IsMeager T (productVerticalSection T A x) := by
  simp only [nonmeagerProductSections, mem_sep_iff]

instance nonmeagerProductSections.definable :
    ℒₛₑₜ-function₃[V] nonmeagerProductSections := by
  have hd : ℒₛₑₜ-relation₄[V] (fun E S T A ↦ ∀ x,
      x ∈ E ↔ x ∈ Topology.space S ∧ ¬ IsMeager T (productVerticalSection T A x)) := by
    definability
  apply hd.of_iff
  intro v
  simp only [mem_ext_iff, mem_nonmeagerProductSections]
  rfl

variable [V ⊧ₘ* 𝗭𝗙]

/-- A meager subset of a product has meager sections outside one meager
exceptional set when the second factor has a countable basis. The set itself
need not have the Baire property, and neither factor is assumed Baire.
Countable choice is used for countable unions of meager sets. The exceptional
family is canonical: it consists of the nonmeager-section sets of the members
of a supplied nowhere-dense cover, not a choice of exceptional witnesses. -/
theorem IsMeager.exists_meager_exceptional_sections {S T A B : V}
    (hA : IsMeager (binaryProductSpace S T) A)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hCC : HasCountableChoice V) (hBasis : IsBasisFor T B)
    (hCount : B ≤# (ω : V)) :
    ∃ E, IsMeager S E ∧ ∀ x ∈ Topology.space S, x ∉ E →
      IsMeager T (productVerticalSection T A x) := by
  classical
  obtain ⟨_, H, hH, hHCount, hCover⟩ := hA
  have hBadCover (N : V) (hN : N ∈ H) : IsMeager S (nonmeagerProductSections S T N) := by
    obtain ⟨E, hE, hOff⟩ :=
      (mem_nowhereDenseSets.mp (hH N hN)).exists_meager_exceptional_sections
        hS hT hBasis hCount
    apply hE.of_subset
    intro x hx
    obtain ⟨hxS, hNot⟩ := mem_nonmeagerProductSections.mp hx
    by_contra hxE
    exact hNot ((hOff x hxS hxE).meager)
  obtain ⟨g, hg, hGraphG⟩ := graph_exists_mem_function_of_definableFunction
    H (meagerSets S) (nonmeagerProductSections S T) (by definability)
    (fun N hN ↦ mem_meagerSets.mpr (hBadCover N hN))
  have hGValue (N : V) (hN : N ∈ H) : g ‘ N = nonmeagerProductSections S T N :=
    value_eq_of_kpair_mem hg ((hGraphG N hN _).mpr rfl)
  have hE : IsMeager S (⋃ˢ range g) := isMeager_sUnion hCC
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hHCount hg)
    (fun E hE ↦ mem_meagerSets.mp (range_subset_of_mem_function hg E hE))
  refine ⟨⋃ˢ range g, hE, ?_⟩
  intro x hx hxE
  have hEach (N : V) (hN : N ∈ H) :
      IsMeager T (productVerticalSection T N x) := by
    by_contra hNot
    have hxG : x ∈ g ‘ N :=
      (hGValue N hN).symm ▸ mem_nonmeagerProductSections.mpr ⟨hx, hNot⟩
    exact hxE (mem_sUnion_iff.mpr ⟨g ‘ N, value_mem_range hg hN, hxG⟩)
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    H (meagerSets T) (fun N ↦ productVerticalSection T N x)
    (by definability) (fun N hN ↦ mem_meagerSets.mpr (hEach N hN))
  have hValue (N : V) (hN : N ∈ H) : f ‘ N = productVerticalSection T N x :=
    value_eq_of_kpair_mem hf ((hGraph N hN _).mpr rfl)
  have hSectionsMeager : IsMeager T (⋃ˢ range f) := isMeager_sUnion hCC
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hHCount hf)
    (fun N hN ↦ mem_meagerSets.mp (range_subset_of_mem_function hf N hN))
  apply hSectionsMeager.of_subset
  intro y hy
  obtain ⟨hyT, hxy⟩ := mem_productVerticalSection.mp hy
  obtain ⟨N, hN, hxyN⟩ := mem_sUnion_iff.mp (hCover _ hxy)
  exact mem_sUnion_iff.mpr ⟨f ‘ N, value_mem_range hf hN,
    (hValue N hN).symm ▸ mem_productVerticalSection.mpr ⟨hyT, hxyN⟩⟩

/-- The forward category section theorem, without any Baire-property
hypothesis on the subset of the product. -/
theorem IsMeager.nonmeagerProductSections {S T A B : V}
    (hA : IsMeager (binaryProductSpace S T) A)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hCC : HasCountableChoice V) (hBasis : IsBasisFor T B)
    (hCount : B ≤# (ω : V)) : IsMeager S (nonmeagerProductSections S T A) := by
  classical
  obtain ⟨E, hE, hOff⟩ := hA.exists_meager_exceptional_sections hS hT hCC hBasis hCount
  apply hE.of_subset
  intro x hx
  obtain ⟨hxS, hNot⟩ := mem_nonmeagerProductSections.mp hx
  by_contra hxE
  exact hNot (hOff x hxS hxE)

end LO.FirstOrder.SetTheory
