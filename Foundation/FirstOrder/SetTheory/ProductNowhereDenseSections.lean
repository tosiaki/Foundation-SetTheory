module

public import Foundation.FirstOrder.SetTheory.ProductCategorySections

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Coordinates whose vertical section misses some point of U. The
complement of F, rather than membership in F, is essential here. -/
noncomputable def productSectionAvoidanceSet (S F U : V) : V :=
  {x ∈ Topology.space S; ∃ y ∈ U, ⟨x, y⟩ₖ ∉ F}

@[simp] theorem mem_productSectionAvoidanceSet {S F U x : V} :
    x ∈ productSectionAvoidanceSet S F U ↔
      x ∈ Topology.space S ∧ ∃ y ∈ U, ⟨x, y⟩ₖ ∉ F := mem_sep_iff

instance productSectionAvoidanceSet.definable : ℒₛₑₜ-function₃[V] productSectionAvoidanceSet := by
  have hd : ℒₛₑₜ-relation₄[V] (fun D S F U ↦
      ∀ x, x ∈ D ↔ x ∈ Topology.space S ∧ ∃ y ∈ U, ⟨x, y⟩ₖ ∉ F) := by definability
  apply hd.of_iff
  intro v
  change v 0 = productSectionAvoidanceSet (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_productSectionAvoidanceSet]

/-- A closed product set gives an open avoidance set for any subset of the
second carrier; the subset need not itself be open. -/
theorem IsClosed.productSectionAvoidanceSet_open {S T F U : V}
    (hF : IsClosed (binaryProductSpace S T) F) (hS : IsTopologicalSpace S)
    (hU : U ⊆ Topology.space T) : productSectionAvoidanceSet S F U ∈ Topology.topology S := by
  let H : V := {O ∈ Topology.topology S; O ⊆ productSectionAvoidanceSet S F U}
  have hUnion : ⋃ˢ H = productSectionAvoidanceSet S F U := by
    ext x
    constructor
    · intro hx
      obtain ⟨O, hO, hxO⟩ := mem_sUnion_iff.mp hx
      exact (mem_sep_iff.mp hO).2 x hxO
    · intro hx
      obtain ⟨hxS, y, hyU, hxyNot⟩ := mem_productSectionAvoidanceSet.mp hx
      have hPairSpace : ⟨x, y⟩ₖ ∈ Topology.space (binaryProductSpace S T) := by
        rw [space_binaryProductSpace]
        exact kpair_mem_iff.mpr ⟨hxS, hU y hyU⟩
      have hxy : ⟨x, y⟩ₖ ∈ Topology.space (binaryProductSpace S T) \ F :=
        mem_sdiff_iff.mpr ⟨hPairSpace, hxyNot⟩
      obtain ⟨O, hO, W, _, hxO, hyW, hRect⟩ :=
        exists_open_rectangle_of_mem_binaryProductSpace hF.complement_mem hxy
      refine mem_sUnion_iff.mpr ⟨O, mem_sep_iff.mpr ⟨hO, ?_⟩, hxO⟩
      intro z hz
      exact mem_productSectionAvoidanceSet.mpr
        ⟨hS.member_subset_space hO z hz, y, hyU,
          (mem_sdiff_iff.mp (hRect _ (kpair_mem_iff.mpr ⟨hz, hyW⟩))).2⟩
  rw [← hUnion]
  exact hS.isTopologyOn.sUnion_mem sep_subset

/-- For a nowhere-dense product set, every nonempty open vertical test
set gives a dense set of horizontal coordinates whose section misses it. -/
theorem IsNowhereDense.productSectionAvoidanceSet_dense {S T F U : V}
    (hF : IsNowhereDense (binaryProductSpace S T) F)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hU : U ∈ Topology.topology T) (hNonempty : IsNonempty U) :
    IsDense S (productSectionAvoidanceSet S F U) := by
  refine ⟨sep_subset, ?_⟩
  intro x _ N hN
  obtain ⟨O, hO, hxO, hON⟩ := hN.2
  obtain ⟨y, hyU⟩ := hNonempty
  obtain ⟨W, _, hWNonempty, hWRect, hWF⟩ := hF.2 (O ×ˢ U)
    (rectangle_open_binaryProductSpace hS hT hO hU)
    ⟨⟨x, y⟩ₖ, kpair_mem_iff.mpr ⟨hxO, hyU⟩⟩
  obtain ⟨p, hpW⟩ := hWNonempty
  obtain ⟨a, haO, b, hbU, rfl⟩ := mem_prod_iff.mp (hWRect p hpW)
  refine ⟨a, mem_inter_iff.mpr ⟨hON a haO, mem_productSectionAvoidanceSet.mpr
    ⟨hS.member_subset_space hO a haO, b, hbU, ?_⟩⟩⟩
  intro habF
  have hBad := mem_inter_iff.mpr ⟨hpW, habF⟩
  rw [hWF] at hBad
  exact not_mem_empty hBad

/-- The carrier-relative complement of a dense open set is nowhere dense.
Refinement by the same open set needs no witness-selection principle. -/
theorem IsDense.complement_nowhereDense_of_open {S D : V}
    (hD : IsDense S D) (hS : IsTopologicalSpace S) (hOpen : D ∈ Topology.topology S) :
    IsNowhereDense S (Topology.space S \ D) := by
  refine ⟨fun x hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩
  intro U hU hNonempty
  obtain ⟨x, hxU⟩ := hNonempty
  have hMeet := hD.meets_neighborhood (hS.member_subset_space hU x hxU)
    (IsNeighborhood.of_open hS hU hxU)
  refine ⟨U ∩ D, hS.inter_mem hU hOpen, hMeet, fun x hx ↦ (mem_inter_iff.mp hx).1, ?_⟩
  ext x
  constructor
  · intro hx
    exact False.elim ((mem_sdiff_iff.mp (mem_inter_iff.mp hx).2).2
      (mem_inter_iff.mp (mem_inter_iff.mp hx).1).2)
  · intro hx
    exact False.elim (not_mem_empty hx)

/-- For a closed product set, a section is nowhere dense exactly when it
misses a point in every nonempty basis member. Empty basis members impose
no constraint, including when the second carrier is empty. -/
theorem IsClosed.productVerticalSection_nowhereDense_iff_avoidance {S T F B x : V}
    (hF : IsClosed (binaryProductSpace S T) F)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hBasis : IsBasisFor T B) (hx : x ∈ Topology.space S) :
    IsNowhereDense T (LO.FirstOrder.SetTheory.productVerticalSection T F x) ↔
      ∀ U ∈ nonemptyBasis B, x ∈ productSectionAvoidanceSet S F U := by
  constructor
  · intro hSection U hU
    obtain ⟨hUB, hUNonempty⟩ := mem_nonemptyBasis.mp hU
    obtain ⟨W, hW, hWNonempty, hWU, hDisjoint⟩ :=
      hSection.2 U (hBasis.mem_topology hUB) hUNonempty
    obtain ⟨y, hyW⟩ := hWNonempty
    refine mem_productSectionAvoidanceSet.mpr ⟨hx, y, hWU y hyW, ?_⟩
    intro hxyF
    have hySection := mem_productVerticalSection.mpr ⟨hT.member_subset_space hW y hyW, hxyF⟩
    have hBad := mem_inter_iff.mpr ⟨hyW, hySection⟩
    rw [hDisjoint] at hBad
    exact not_mem_empty hBad
  · intro hAll
    have hClosed := hF.productVerticalSection hS hT hx
    refine ⟨productVerticalSection_subset_space T F x, ?_⟩
    intro O hO hONonempty
    obtain ⟨z, hzO⟩ := hONonempty
    obtain ⟨U, hUB, hzU, hUO⟩ := hBasis.exists_subset_of_open hO hzO
    obtain ⟨_, y, hyU, hxyNot⟩ := mem_productSectionAvoidanceSet.mp
      (hAll U (mem_nonemptyBasis.mpr ⟨hUB, ⟨z, hzU⟩⟩))
    refine ⟨O ∩ (Topology.space T \ LO.FirstOrder.SetTheory.productVerticalSection T F x),
      hT.inter_mem hO hClosed.complement_mem,
      ⟨y, mem_inter_iff.mpr ⟨hUO y hyU, mem_sdiff_iff.mpr
        ⟨hT.member_subset_space hO y (hUO y hyU), fun hyF ↦ hxyNot (mem_productVerticalSection.mp hyF).2⟩⟩⟩,
      fun y hy ↦ (mem_inter_iff.mp hy).1, ?_⟩
    ext y
    constructor
    · intro hy
      exact False.elim ((mem_sdiff_iff.mp (mem_inter_iff.mp (mem_inter_iff.mp hy).1).2).2
        (mem_inter_iff.mp hy).2)
    · intro hy
      exact False.elim (not_mem_empty hy)

variable [V ⊧ₘ* 𝗭𝗙]

/-- The exact good-section set for one closed nowhere-dense product set is
a carrier-relative intersection of a countable family of dense open sets.
The family is the definable image of the nonempty members of the supplied
vertical basis; no countable choice or Baire-space hypothesis is needed. -/
theorem IsNowhereDense.exists_countable_dense_open_family_sections_of_closed {S T F B : V}
    (hF : IsNowhereDense (binaryProductSpace S T) F)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hClosed : IsClosed (binaryProductSpace S T) F)
    (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V)) :
    ∃ H, H ⊆ Topology.topology S ∧ H ≤# (ω : V) ∧
      (∀ D ∈ H, IsDense S D) ∧
      {x ∈ Topology.space S; IsNowhereDense T (productVerticalSection T F x)} =
        intersectionWithin (Topology.space S) H := by
  have hBCount : nonemptyBasis B ≤# (ω : V) :=
    (cardLE_of_subset (show nonemptyBasis B ⊆ B from sep_subset)).trans hCount
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (nonemptyBasis B) (Topology.topology S) (productSectionAvoidanceSet S F)
    (by definability) (by
      intro U hU
      exact hClosed.productSectionAvoidanceSet_open hS
        (hT.member_subset_space (hBasis.mem_topology (mem_nonemptyBasis.mp hU).1)))
  have hVal U hU : g ‘ U = productSectionAvoidanceSet S F U :=
    value_eq_of_kpair_mem hg ((hGraph U hU _).mpr rfl)
  refine ⟨range g, range_subset_of_mem_function hg,
    range_cardLE_omega_of_mem_function_of_cardLE_omega hBCount hg, ?_, ?_⟩
  · intro D hD
    obtain ⟨U, hUD⟩ := mem_range_iff.mp hD
    have hU := (mem_of_mem_functions hg hUD).1
    have hEq : D = productSectionAvoidanceSet S F U :=
      (value_eq_of_kpair_mem hg hUD).symm.trans (hVal U hU)
    exact hEq.symm ▸ hF.productSectionAvoidanceSet_dense hS hT
      (hBasis.mem_topology (mem_nonemptyBasis.mp hU).1) (mem_nonemptyBasis.mp hU).2
  · ext x
    constructor
    · intro hx
      obtain ⟨hxS, hSection⟩ := mem_sep_iff.mp hx
      refine mem_intersectionWithin.mpr ⟨hxS, ?_⟩
      intro D hD
      obtain ⟨U, hUD⟩ := mem_range_iff.mp hD
      have hU := (mem_of_mem_functions hg hUD).1
      have hxAvoid := (hClosed.productVerticalSection_nowhereDense_iff_avoidance
        hS hT hBasis hxS).mp hSection U hU
      have hEq : D = productSectionAvoidanceSet S F U :=
        (value_eq_of_kpair_mem hg hUD).symm.trans (hVal U hU)
      exact hEq.symm ▸ hxAvoid
    · intro hx
      obtain ⟨hxS, hxAll⟩ := mem_intersectionWithin.mp hx
      refine mem_sep_iff.mpr ⟨hxS,
        (hClosed.productVerticalSection_nowhereDense_iff_avoidance hS hT hBasis hxS).mpr ?_⟩
      intro U hU
      have hxG := hxAll _ (value_mem_range hg hU)
      rwa [hVal U hU] at hxG

/-- A closed nowhere-dense product set has nowhere-dense sections outside
one meager set in the first factor. Its countable exceptional cover is a
definable image of dense-open complements, so ZF alone suffices. -/
theorem IsNowhereDense.exists_meager_exceptional_sections_of_closed {S T F B : V}
    (hF : IsNowhereDense (binaryProductSpace S T) F)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hClosed : IsClosed (binaryProductSpace S T) F)
    (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V)) :
    ∃ E, IsMeager S E ∧ ∀ x ∈ Topology.space S, x ∉ E →
      IsNowhereDense T (productVerticalSection T F x) := by
  obtain ⟨H, hH, hHCount, hDense, hGood⟩ :=
    hF.exists_countable_dense_open_family_sections_of_closed hS hT hClosed hBasis hCount
  obtain ⟨c, hc, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    H (nowhereDenseSets S) (fun D ↦ Topology.space S \ D) (by definability) (by
      intro D hD
      exact mem_nowhereDenseSets.mpr ((hDense D hD).complement_nowhereDense_of_open hS (hH D hD)))
  have hVal D hD : c ‘ D = Topology.space S \ D :=
    value_eq_of_kpair_mem hc ((hGraph D hD _).mpr rfl)
  let E : V := ⋃ˢ range c
  have hE : IsMeager S E := by
    refine ⟨?_, range c, range_subset_of_mem_function hc,
      range_cardLE_omega_of_mem_function_of_cardLE_omega hHCount hc, subset_refl E⟩
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    exact (mem_nowhereDenseSets.mp (range_subset_of_mem_function hc D hD)).1 x hxD
  refine ⟨E, hE, ?_⟩
  intro x hx hxNot
  have hxGood : x ∈ intersectionWithin (Topology.space S) H := by
    refine mem_intersectionWithin.mpr ⟨hx, ?_⟩
    intro D hD
    by_contra hxD
    apply hxNot
    refine mem_sUnion_iff.mpr ⟨c ‘ D, value_mem_range hc hD, ?_⟩
    rw [hVal D hD]
    exact mem_sdiff_iff.mpr ⟨hx, hxD⟩
  have hxSection : x ∈ {z ∈ Topology.space S; IsNowhereDense T (productVerticalSection T F z)} :=
    hGood.symm ▸ hxGood
  exact (mem_sep_iff.mp hxSection).2

/-- Closing a nowhere-dense product set and then taking section subsets
removes the closedness restriction, still without countable choice. -/
theorem IsNowhereDense.exists_meager_exceptional_sections {S T F B : V}
    (hF : IsNowhereDense (binaryProductSpace S T) F)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V)) :
    ∃ E, IsMeager S E ∧ ∀ x ∈ Topology.space S, x ∉ E →
      IsNowhereDense T (productVerticalSection T F x) := by
  have hP := binaryProductSpace_isTopologicalSpace hS hT
  obtain ⟨E, hE, hGood⟩ := (hF.closure hP).exists_meager_exceptional_sections_of_closed
    hS hT hP.closure_isClosed hBasis hCount
  refine ⟨E, hE, ?_⟩
  intro x hx hxNot
  apply (hGood x hx hxNot).mono
  apply productVerticalSection_mono
  intro p hp
  exact hP.subset_closure p (mem_inter_iff.mpr ⟨hp, hF.1 p hp⟩)

end LO.FirstOrder.SetTheory
