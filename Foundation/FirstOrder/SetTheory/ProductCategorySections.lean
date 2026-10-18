module

public import Foundation.FirstOrder.SetTheory.BinaryProductTopology
public import Foundation.FirstOrder.SetTheory.MeagerSets
public import Foundation.FirstOrder.SetTheory.SetSymmetricDifference

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The vertical section of an ordered-pair set, relative to the second
factor's carrier. No measurability, openness, or first-coordinate typing is
required to form the section. -/
noncomputable def productVerticalSection (T A x : V) : V :=
  {y ∈ Topology.space T; ⟨x, y⟩ₖ ∈ A}

@[simp] theorem mem_productVerticalSection {T A x y : V} :
    y ∈ productVerticalSection T A x ↔ y ∈ Topology.space T ∧ ⟨x, y⟩ₖ ∈ A := mem_sep_iff

instance productVerticalSection.definable : ℒₛₑₜ-function₃[V] productVerticalSection := by
  have hd : ℒₛₑₜ-relation₄[V] (fun D T A x ↦
    ∀ y, y ∈ D ↔ y ∈ Topology.space T ∧ ⟨x, y⟩ₖ ∈ A) := by definability
  apply hd.of_iff
  intro v
  change v 0 = productVerticalSection (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_productVerticalSection]

theorem productVerticalSection_subset_space (T A x : V) :
    productVerticalSection T A x ⊆ Topology.space T := sep_subset

theorem mem_productVerticalSection_of_subset {S T A x y : V}
    (hA : A ⊆ Topology.space S ×ˢ Topology.space T) :
    y ∈ productVerticalSection T A x ↔ ⟨x, y⟩ₖ ∈ A := by
  exact ⟨fun hy ↦ (mem_productVerticalSection.mp hy).2,
    fun hy ↦ mem_productVerticalSection.mpr ⟨(kpair_mem_iff.mp (hA _ hy)).2, hy⟩⟩

theorem productVerticalSection_mono {T A B x : V} (hAB : A ⊆ B) :
    productVerticalSection T A x ⊆ productVerticalSection T B x :=
  fun _y hy ↦ mem_productVerticalSection.mpr
    ⟨(mem_productVerticalSection.mp hy).1, hAB _ (mem_productVerticalSection.mp hy).2⟩

@[simp] theorem productVerticalSection_empty (T x : V) :
    productVerticalSection T (∅ : V) x = ∅ := by
  ext y
  simp only [mem_productVerticalSection, not_mem_empty, and_false]

theorem productVerticalSection_union (T A B x : V) :
    productVerticalSection T (A ∪ B) x = productVerticalSection T A x ∪ productVerticalSection T B x := by
  ext y
  simp only [mem_productVerticalSection, mem_union_iff]
  tauto

theorem productVerticalSection_inter (T A B x : V) :
    productVerticalSection T (A ∩ B) x = productVerticalSection T A x ∩ productVerticalSection T B x := by
  ext y
  simp only [mem_productVerticalSection, mem_inter_iff]
  tauto

theorem productVerticalSection_sdiff (T A B x : V) :
    productVerticalSection T (A \ B) x = productVerticalSection T A x \ productVerticalSection T B x := by
  ext y
  simp only [mem_productVerticalSection, mem_sdiff_iff]
  tauto

theorem productVerticalSection_symmDiff (T A B x : V) :
    productVerticalSection T (setSymmetricDifference A B) x =
      setSymmetricDifference (productVerticalSection T A x) (productVerticalSection T B x) := by
  ext y
  simp only [mem_productVerticalSection, mem_setSymmetricDifference]
  tauto

theorem productVerticalSection_complement {S T A x : V} (hx : x ∈ Topology.space S) :
    productVerticalSection T ((Topology.space S ×ˢ Topology.space T) \ A) x =
      Topology.space T \ productVerticalSection T A x := by
  ext y
  simp only [mem_productVerticalSection, mem_sdiff_iff, kpair_mem_iff, hx, true_and]
  tauto

theorem productVerticalSection_prod_of_mem {T U W x : V}
    (hx : x ∈ U) (hW : W ⊆ Topology.space T) :
    productVerticalSection T (U ×ˢ W) x = W := by
  ext y
  simp only [mem_productVerticalSection, kpair_mem_iff, hx, true_and]
  exact ⟨fun hy ↦ hy.2, fun hy ↦ ⟨hW y hy, hy⟩⟩

theorem productVerticalSection_prod_of_not_mem {T U W x : V} (hx : x ∉ U) :
    productVerticalSection T (U ×ˢ W) x = ∅ := by
  ext y
  simp only [mem_productVerticalSection, kpair_mem_iff, hx, false_and, and_false, not_mem_empty]

/-- All sections of an arbitrary family have a bounded definable graph.
Their range union equals the section of the family union. This is not a
choice of witnesses and needs no countability assumption. -/
theorem exists_productVerticalSection_family (T H x : V) :
    ∃ g ∈ (℘ (Topology.space T)) ^ H,
      (∀ A ∈ H, g ‘ A = productVerticalSection T A x) ∧
      productVerticalSection T (⋃ˢ H) x = ⋃ˢ range g := by
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    H (℘ (Topology.space T)) (fun A ↦ productVerticalSection T A x) (by definability)
    (fun A _ ↦ mem_power_iff.mpr (productVerticalSection_subset_space T A x))
  have hVal A hA : g ‘ A = productVerticalSection T A x :=
    value_eq_of_kpair_mem hg ((hGraph A hA _).mpr rfl)
  refine ⟨g, hg, hVal, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨hyT, hPair⟩ := mem_productVerticalSection.mp hy
    obtain ⟨A, hA, hPairA⟩ := mem_sUnion_iff.mp hPair
    exact mem_sUnion_iff.mpr ⟨g ‘ A, value_mem_range hg hA,
      (hVal A hA).symm ▸ mem_productVerticalSection.mpr ⟨hyT, hPairA⟩⟩
  · intro hy
    obtain ⟨D, hD, hyD⟩ := mem_sUnion_iff.mp hy
    obtain ⟨A, hAD⟩ := mem_range_iff.mp hD
    have hA := (mem_of_mem_functions hg hAD).1
    have hySection : y ∈ productVerticalSection T A x :=
      ((value_eq_of_kpair_mem hg hAD).symm.trans (hVal A hA)) ▸ hyD
    obtain ⟨hyT, hPairA⟩ := mem_productVerticalSection.mp hySection
    exact mem_productVerticalSection.mpr ⟨hyT, mem_sUnion_iff.mpr ⟨A, hA, hPairA⟩⟩

theorem rectangle_open_binaryProductSpace {S T U W : V}
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hU : U ∈ Topology.topology S) (hW : W ∈ Topology.topology T) :
    U ×ˢ W ∈ Topology.topology (binaryProductSpace S T) := by
  rw [topology_binaryProductSpace]
  exact (binaryProductBasis_isBasis hS hT).mem_basisTopology
    (rectangle_mem_binaryProductBasis hS hT hU hW)

/-- Every point of a product-open set lies in a contained open rectangle.
The witnesses are extracted at one supplied point, not selected in a family. -/
theorem exists_open_rectangle_of_mem_binaryProductSpace {S T O x y : V}
    (hO : O ∈ Topology.topology (binaryProductSpace S T)) (hxy : ⟨x, y⟩ₖ ∈ O) :
    ∃ U ∈ Topology.topology S, ∃ W ∈ Topology.topology T,
      x ∈ U ∧ y ∈ W ∧ U ×ˢ W ⊆ O := by
  rw [topology_binaryProductSpace] at hO
  obtain ⟨R, hR, hPairR, hRO⟩ := (mem_basisTopology_iff.mp hO).2 _ hxy
  obtain ⟨_, U, hU, W, hW, rfl⟩ := mem_sep_iff.mp hR
  obtain ⟨hxU, hyW⟩ := kpair_mem_iff.mp hPairR
  exact ⟨U, hU, W, hW, hxU, hyW, hRO⟩

theorem productVerticalSection_open {S T O x : V}
    (_hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hO : O ∈ Topology.topology (binaryProductSpace S T)) (_hx : x ∈ Topology.space S) :
    productVerticalSection T O x ∈ Topology.topology T := by
  let H : V := {W ∈ Topology.topology T; W ⊆ productVerticalSection T O x}
  have hEq : productVerticalSection T O x = ⋃ˢ H := by
    ext y
    constructor
    · intro hy
      obtain ⟨_, hPair⟩ := mem_productVerticalSection.mp hy
      obtain ⟨U, hU, W, hW, hxU, hyW, hRectangle⟩ :=
        exists_open_rectangle_of_mem_binaryProductSpace hO hPair
      have hWSub : W ⊆ productVerticalSection T O x := by
        intro z hz
        exact mem_productVerticalSection.mpr ⟨hT.member_subset_space hW z hz,
          hRectangle _ (kpair_mem_iff.mpr ⟨hxU, hz⟩)⟩
      exact mem_sUnion_iff.mpr ⟨W, mem_sep_iff.mpr ⟨hW, hWSub⟩, hyW⟩
    · intro hy
      obtain ⟨W, hW, hyW⟩ := mem_sUnion_iff.mp hy
      exact (mem_sep_iff.mp hW).2 y hyW
  rw [hEq]
  exact hT.sUnion_mem (show H ⊆ Topology.topology T from sep_subset)

theorem IsClosed.productVerticalSection {S T F x : V}
    (hF : IsClosed (binaryProductSpace S T) F)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) (hx : x ∈ Topology.space S) :
    IsClosed T (productVerticalSection T F x) := by
  refine ⟨productVerticalSection_subset_space T F x, ?_⟩
  simpa only [space_binaryProductSpace, productVerticalSection_complement hx] using
    productVerticalSection_open hS hT hF.2 hx

/-- A nowhere-dense left factor remains nowhere dense after taking its
product with the entire right carrier. Empty carriers need no exception. -/
theorem IsNowhereDense.prod_space {S T A : V} (hA : IsNowhereDense S A)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) :
    IsNowhereDense (binaryProductSpace S T) (A ×ˢ Topology.space T) := by
  have hP := binaryProductSpace_isTopologicalSpace hS hT
  refine ⟨by simpa only [space_binaryProductSpace] using
    prod_subset_prod_of_subset hA.1 (subset_refl (Topology.space T)), ?_⟩
  intro O hO hNonempty
  obtain ⟨p, hp⟩ := hNonempty
  have hpSpace : p ∈ Topology.space S ×ˢ Topology.space T := by
    simpa only [space_binaryProductSpace] using hP.member_subset_space hO p hp
  obtain ⟨x, _hx, y, _hy, rfl⟩ := mem_prod_iff.mp hpSpace
  obtain ⟨U, hU, W, hW, hxU, hyW, hRectangle⟩ :=
    exists_open_rectangle_of_mem_binaryProductSpace hO hp
  obtain ⟨Z, hZ, hZNonempty, hZU, hZA⟩ := hA.2 U hU ⟨x, hxU⟩
  obtain ⟨z, hzZ⟩ := hZNonempty
  refine ⟨Z ×ˢ W, rectangle_open_binaryProductSpace hS hT hZ hW,
    ⟨⟨z, y⟩ₖ, kpair_mem_iff.mpr ⟨hzZ, hyW⟩⟩,
    subset_trans (prod_subset_prod_of_subset hZU (subset_refl W)) hRectangle, ?_⟩
  ext q
  constructor
  · intro hq
    obtain ⟨hqZW, hqAT⟩ := mem_inter_iff.mp hq
    obtain ⟨a, haZ, b, _hbW, rfl⟩ := mem_prod_iff.mp hqZW
    have hBad := mem_inter_iff.mpr ⟨haZ, (kpair_mem_iff.mp hqAT).1⟩
    rw [hZA] at hBad
    exact False.elim (not_mem_empty hBad)
  · intro hq
    exact False.elim (not_mem_empty hq)

/-- The symmetric right-factor nowhere-dense product statement. -/
theorem IsNowhereDense.space_prod {S T A : V} (hA : IsNowhereDense T A)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) :
    IsNowhereDense (binaryProductSpace S T) (Topology.space S ×ˢ A) := by
  have hP := binaryProductSpace_isTopologicalSpace hS hT
  refine ⟨by simpa only [space_binaryProductSpace] using
    prod_subset_prod_of_subset (subset_refl (Topology.space S)) hA.1, ?_⟩
  intro O hO hNonempty
  obtain ⟨p, hp⟩ := hNonempty
  have hpSpace : p ∈ Topology.space S ×ˢ Topology.space T := by
    simpa only [space_binaryProductSpace] using hP.member_subset_space hO p hp
  obtain ⟨x, _hx, y, _hy, rfl⟩ := mem_prod_iff.mp hpSpace
  obtain ⟨U, hU, W, hW, hxU, hyW, hRectangle⟩ :=
    exists_open_rectangle_of_mem_binaryProductSpace hO hp
  obtain ⟨Z, hZ, hZNonempty, hZW, hZA⟩ := hA.2 W hW ⟨y, hyW⟩
  obtain ⟨z, hzZ⟩ := hZNonempty
  refine ⟨U ×ˢ Z, rectangle_open_binaryProductSpace hS hT hU hZ,
    ⟨⟨x, z⟩ₖ, kpair_mem_iff.mpr ⟨hxU, hzZ⟩⟩,
    subset_trans (prod_subset_prod_of_subset (subset_refl U) hZW) hRectangle, ?_⟩
  ext q
  constructor
  · intro hq
    obtain ⟨hqUZ, hqSA⟩ := mem_inter_iff.mp hq
    obtain ⟨a, _haU, b, hbZ, rfl⟩ := mem_prod_iff.mp hqUZ
    have hBad := mem_inter_iff.mpr ⟨hbZ, (kpair_mem_iff.mp hqSA).2⟩
    rw [hZA] at hBad
    exact False.elim (not_mem_empty hBad)
  · intro hq
    exact False.elim (not_mem_empty hq)

variable [V ⊧ₘ* 𝗭𝗙]

/-- A given countable nowhere-dense cover is transformed by literal
products; no countable selection of covers or witnesses is used. -/
theorem IsMeager.prod_space {S T A : V} (hA : IsMeager S A)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) :
    IsMeager (binaryProductSpace S T) (A ×ˢ Topology.space T) := by
  obtain ⟨hAX, H, hH, hCount, hCover⟩ := hA
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    H (nowhereDenseSets (binaryProductSpace S T)) (fun D ↦ D ×ˢ Topology.space T)
    (by definability) (by
      intro D hD
      exact mem_nowhereDenseSets.mpr ((mem_nowhereDenseSets.mp (hH D hD)).prod_space hS hT))
  have hVal D hD : g ‘ D = D ×ˢ Topology.space T :=
    value_eq_of_kpair_mem hg ((hGraph D hD _).mpr rfl)
  refine ⟨by simpa only [space_binaryProductSpace] using
    prod_subset_prod_of_subset hAX (subset_refl (Topology.space T)),
    range g, range_subset_of_mem_function hg,
    range_cardLE_omega_of_mem_function_of_cardLE_omega hCount hg, ?_⟩
  intro p hp
  obtain ⟨x, hxA, y, hyT, rfl⟩ := mem_prod_iff.mp hp
  obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp (hCover x hxA)
  refine mem_sUnion_iff.mpr ⟨g ‘ D, value_mem_range hg hD, ?_⟩
  rw [hVal D hD]
  exact kpair_mem_iff.mpr ⟨hxD, hyT⟩

theorem IsMeager.space_prod {S T A : V} (hA : IsMeager T A)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) :
    IsMeager (binaryProductSpace S T) (Topology.space S ×ˢ A) := by
  obtain ⟨hAT, H, hH, hCount, hCover⟩ := hA
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    H (nowhereDenseSets (binaryProductSpace S T)) (fun D ↦ Topology.space S ×ˢ D)
    (by definability) (by
      intro D hD
      exact mem_nowhereDenseSets.mpr ((mem_nowhereDenseSets.mp (hH D hD)).space_prod hS hT))
  have hVal D hD : g ‘ D = Topology.space S ×ˢ D :=
    value_eq_of_kpair_mem hg ((hGraph D hD _).mpr rfl)
  refine ⟨by simpa only [space_binaryProductSpace] using
    prod_subset_prod_of_subset (subset_refl (Topology.space S)) hAT,
    range g, range_subset_of_mem_function hg,
    range_cardLE_omega_of_mem_function_of_cardLE_omega hCount hg, ?_⟩
  intro p hp
  obtain ⟨x, hxS, y, hyA, rfl⟩ := mem_prod_iff.mp hp
  obtain ⟨D, hD, hyD⟩ := mem_sUnion_iff.mp (hCover y hyA)
  refine mem_sUnion_iff.mpr ⟨g ‘ D, value_mem_range hg hD, ?_⟩
  rw [hVal D hD]
  exact kpair_mem_iff.mpr ⟨hxS, hyD⟩

/-- An arbitrary rectangle with meager left factor is meager whenever
the right factor stays in its carrier. -/
theorem IsMeager.prod {S T A B : V} (hA : IsMeager S A)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) (hB : B ⊆ Topology.space T) :
    IsMeager (binaryProductSpace S T) (A ×ˢ B) :=
  (hA.prod_space hS hT).of_subset (prod_subset_prod_of_subset (subset_refl A) hB)

theorem IsMeager.prod_left {S T A B : V} (hB : IsMeager T B)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) (hA : A ⊆ Topology.space S) :
    IsMeager (binaryProductSpace S T) (A ×ˢ B) :=
  (hB.space_prod hS hT).of_subset (prod_subset_prod_of_subset hA (subset_refl B))

end LO.FirstOrder.SetTheory
