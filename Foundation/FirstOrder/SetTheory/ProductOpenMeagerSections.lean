module

public import Foundation.FirstOrder.SetTheory.ProductCategorySections

@[expose] public section
namespace LO.FirstOrder.SetTheory
open Classical
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The open horizontal core of O at a vertical set U. Taking the union of
open rectangle bases, rather than a universal section predicate, guarantees
openness without any compactness assumption on U. -/
noncomputable def productOpenHorizontalCore (S O U : V) : V :=
  ⋃ˢ {W ∈ Topology.topology S; W ×ˢ U ⊆ O}

@[simp] theorem mem_productOpenHorizontalCore {S O U x : V} :
    x ∈ productOpenHorizontalCore S O U ↔
      ∃ W ∈ Topology.topology S, W ×ˢ U ⊆ O ∧ x ∈ W := by
  simp only [productOpenHorizontalCore, mem_sUnion_iff, mem_sep_iff]
  exact ⟨fun ⟨W, hW, hx⟩ ↦ ⟨W, hW.1, hW.2, hx⟩,
    fun ⟨W, hW, hSub, hx⟩ ↦ ⟨W, ⟨hW, hSub⟩, hx⟩⟩

instance productOpenHorizontalCore.definable :
    ℒₛₑₜ-function₃[V] productOpenHorizontalCore := by
  have hd : ℒₛₑₜ-relation₄[V] (fun D S O U ↦
      ∀ x, x ∈ D ↔ ∃ W ∈ Topology.topology S, W ×ˢ U ⊆ O ∧ x ∈ W) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = productOpenHorizontalCore (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_productOpenHorizontalCore]

theorem productOpenHorizontalCore_open {S O U : V} (hS : IsTopologicalSpace S) :
    productOpenHorizontalCore S O U ∈ Topology.topology S :=
  hS.sUnion_mem (show {W ∈ Topology.topology S; W ×ˢ U ⊆ O} ⊆ Topology.topology S from sep_subset)

theorem productOpenHorizontalCore_subset_space {S O U : V} (hS : IsTopologicalSpace S) :
    productOpenHorizontalCore S O U ⊆ Topology.space S :=
  hS.member_subset_space (productOpenHorizontalCore_open hS)

/-- Every rectangle contributed by the open horizontal core stays in O. -/
theorem productOpenHorizontalCore_prod_subset (S O U : V) :
    productOpenHorizontalCore S O U ×ˢ U ⊆ O := by
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
  obtain ⟨W, _, hSub, hxW⟩ := mem_productOpenHorizontalCore.mp hx
  exact hSub _ (kpair_mem_iff.mpr ⟨hxW, hy⟩)

/-- A basis in the vertical factor gives a canonical rectangle-family
representation of every product-open set. No family of local rectangles is
selected: each horizontal base is the union of all admissible open bases. -/
theorem exists_productOpenHorizontalCore_rectangle_family {S T B O : V}
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hBasis : IsBasisFor T B) (hO : O ∈ Topology.topology (binaryProductSpace S T)) :
    ∃ f ∈ (℘ (Topology.space (binaryProductSpace S T))) ^ B,
      (∀ U ∈ B, f ‘ U = productOpenHorizontalCore S O U ×ˢ U) ∧
      ⋃ˢ range f = O := by
  have hDef : ℒₛₑₜ-function₁[V] (fun U ↦ productOpenHorizontalCore S O U ×ˢ U) :=
    Language.DefinableFunction₂.comp (F := prod)
      (Language.DefinableFunction₃.comp (F := productOpenHorizontalCore)
        (.const S) (.const O) (.projection 0)) (.projection 0)
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    B (℘ (Topology.space (binaryProductSpace S T)))
    (fun U ↦ productOpenHorizontalCore S O U ×ˢ U) hDef (by
      intro U hU
      apply mem_power_iff.mpr
      rw [space_binaryProductSpace]
      exact prod_subset_prod_of_subset (productOpenHorizontalCore_subset_space hS)
        (hT.member_subset_space (hBasis.mem_topology hU)))
  have hValue U hU : f ‘ U = productOpenHorizontalCore S O U ×ˢ U :=
    value_eq_of_kpair_mem hf ((hGraph U hU _).mpr rfl)
  refine ⟨f, hf, hValue, ?_⟩
  ext p
  constructor
  · intro hp
    obtain ⟨R, hR, hpR⟩ := mem_sUnion_iff.mp hp
    obtain ⟨U, hUR⟩ := mem_range_iff.mp hR
    have hU := (mem_of_mem_functions hf hUR).1
    have hpU : p ∈ f ‘ U := (value_eq_of_kpair_mem hf hUR).symm ▸ hpR
    rw [hValue U hU] at hpU
    exact productOpenHorizontalCore_prod_subset S O U p hpU
  · intro hp
    have hpSpace := (binaryProductSpace_isTopologicalSpace hS hT).member_subset_space hO p hp
    rw [space_binaryProductSpace] at hpSpace
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hpSpace
    obtain ⟨W, hW, V, hV, hxW, hyV, hWV⟩ :=
      exists_open_rectangle_of_mem_binaryProductSpace hO hp
    obtain ⟨U, hUB, hyU, hUV⟩ := hBasis.exists_subset_of_open hV hyV
    have hWU : W ×ˢ U ⊆ O :=
      subset_trans (prod_subset_prod_of_subset (subset_refl W) hUV) hWV
    have hxCore : x ∈ productOpenHorizontalCore S O U :=
      mem_productOpenHorizontalCore.mpr ⟨W, hW, hWU, hxW⟩
    exact mem_sUnion_iff.mpr ⟨f ‘ U, value_mem_range hf hUB,
      (hValue U hUB).symm ▸ kpair_mem_iff.mpr ⟨hxCore, hyU⟩⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- A product-open set whose vertical sections are meager away from a
meager exceptional set is itself meager when the vertical factor has a
countable basis. Neither factor is required to be a Baire space. Countable
choice is used only for countable unions of the resulting meager rectangles. -/
theorem open_meager_of_sections_meager_off {S T B O E : V}
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hCC : HasCountableChoice V) (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V))
    (hO : O ∈ Topology.topology (binaryProductSpace S T)) (hE : IsMeager S E)
    (hOff : ∀ x ∈ Topology.space S, x ∉ E →
      IsMeager T (productVerticalSection T O x)) :
    IsMeager (binaryProductSpace S T) O := by
  obtain ⟨f, hf, hValue, hUnion⟩ :=
    exists_productOpenHorizontalCore_rectangle_family hS hT hBasis hO
  have hEach : ∀ R ∈ range f, IsMeager (binaryProductSpace S T) R := by
    intro R hR
    obtain ⟨U, hUR⟩ := mem_range_iff.mp hR
    have hUB := (mem_of_mem_functions hf hUR).1
    rw [← value_eq_of_kpair_mem hf hUR, hValue U hUB]
    have hUSpace := hT.member_subset_space (hBasis.mem_topology hUB)
    have hCoreSpace : productOpenHorizontalCore S O U ⊆ Topology.space S :=
      productOpenHorizontalCore_subset_space hS
    by_cases hUMeager : IsMeager T U
    · exact (hUMeager.space_prod hS hT).of_subset
        (prod_subset_prod_of_subset hCoreSpace (subset_refl U))
    · have hCoreE : productOpenHorizontalCore S O U ⊆ E := by
        intro x hx
        by_contra hxNotE
        apply hUMeager
        apply (hOff x (hCoreSpace x hx) hxNotE).of_subset
        intro y hy
        exact mem_productVerticalSection.mpr ⟨hUSpace y hy,
          productOpenHorizontalCore_prod_subset S O U _
            (kpair_mem_iff.mpr ⟨hx, hy⟩)⟩
      exact ((hE.of_subset hCoreE).prod_space hS hT).of_subset
        (prod_subset_prod_of_subset (subset_refl _) hUSpace)
  have hUnionMeager := isMeager_sUnion hCC
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hCount hf) hEach
  simpa only [hUnion] using hUnionMeager

end LO.FirstOrder.SetTheory
