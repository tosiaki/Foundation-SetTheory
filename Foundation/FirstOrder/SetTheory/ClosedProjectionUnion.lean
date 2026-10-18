module

public import Foundation.FirstOrder.SetTheory.ClosedProjectionIntersection

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- One coordinate chooses the index; a separate row carries its witness. -/
noncomputable def closedProjectionUnion (b C X : V) : V :=
  {p ∈ X ×ˢ ((ω : V) ^ (ω : V));
    ⟨kpair.π₁ p, baireRow b (succ ∅) (kpair.π₂ p)⟩ₖ ∈
      C ‘ ((kpair.π₂ p) ‘ (b ‘ ⟨∅, ∅⟩ₖ))}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem pair_mem_closedProjectionUnion {b C X x y : V} :
    ⟨x, y⟩ₖ ∈ closedProjectionUnion b C X ↔
      x ∈ X ∧ y ∈ (ω : V) ^ (ω : V) ∧
        ⟨x, baireRow b (succ ∅) y⟩ₖ ∈ C ‘ (y ‘ (b ‘ ⟨∅, ∅⟩ₖ)) := by
  simp only [closedProjectionUnion, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem baire_tag_row_surjective {b n z : V}
    (hb : Bijective b ((ω : V) ×ˢ (ω : V)) (ω : V))
    (hn : n ∈ (ω : V)) (hz : z ∈ (ω : V) ^ (ω : V)) :
    ∃ y ∈ (ω : V) ^ (ω : V), y ‘ (b ‘ ⟨∅, ∅⟩ₖ) = n ∧
      baireRow b (succ ∅) y = z := by
  classical
  obtain ⟨k, hk, hkg⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (ω : V) (fun _ ↦ n) (by definability) (fun _ _ ↦ hn)
  have hk0 : k ‘ (∅ : V) = n :=
    value_eq_of_kpair_mem hk ((hkg _ (by simp) _).mpr rfl)
  have hIf : ℒₛₑₜ-function₁[V] (fun i ↦ if i = ∅ then k else z) := by
    have hd : ℒₛₑₜ-relation[V] (fun r i ↦
        (i = ∅ ∧ r = k) ∨ (i ≠ ∅ ∧ r = z)) := by definability
    apply hd.of_iff
    intro v
    change v 0 = (if v 1 = ∅ then k else z) ↔ _
    by_cases hi : v 1 = ∅ <;> simp [hi]
  obtain ⟨p, hp, hpg⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) ((ω : V) ^ (ω : V)) (fun i ↦ if i = ∅ then k else z)
    hIf (by intro i hi; dsimp only; split <;> assumption)
  obtain ⟨y, hy, hRows⟩ := baireRow_simultaneously_surjective hb hp
  refine ⟨y, hy, ?_, ?_⟩
  · have hp0 : p ‘ (∅ : V) = k := by
      apply value_eq_of_kpair_mem hp
      exact (hpg ∅ (by simp) k).mpr (by simp)
    have hr := hRows (∅ : V) (by simp)
    rw [hp0] at hr
    rw [← baireRow_value hb.mem_function (by simp) hy (by simp), hr, hk0]
  · have hp1 : p ‘ (succ (∅ : V)) = z := by
      apply value_eq_of_kpair_mem hp
      have hne : succ (∅ : V) ≠ ∅ := fun he ↦ not_mem_empty (he ▸ mem_succ_self ∅)
      exact (hpg (succ ∅) (by simp) z).mpr (by simp only [if_neg hne])
    rw [hRows _ (by simp), hp1]

theorem closedProjectionUnion_isClosed {b C T : V}
    (hb : Bijective b ((ω : V) ×ˢ (ω : V)) (ω : V))
    (hT : IsTopologicalSpace T)
    (hC : ∀ n ∈ (ω : V), IsClosed (binaryProductSpace T (baireSpace : V)) (C ‘ n)) :
    IsClosed (binaryProductSpace T (baireSpace : V))
      (closedProjectionUnion b C (Topology.space T)) := by
  let t := b ‘ ⟨(∅ : V), (∅ : V)⟩ₖ
  have ht : t ∈ (ω : V) := range_subset_of_mem_function hb.mem_function _
    (value_mem_range hb.mem_function (kpair_mem_iff.mpr ⟨by simp, by simp⟩))
  let F := binarySecondMap (Topology.space T) (Topology.space (baireSpace : V))
    (Topology.space (baireSpace : V)) (baireRowMap b (succ ∅))
  have hF : IsContinuousMap F (binaryProductSpace T (baireSpace : V))
      (binaryProductSpace T (baireSpace : V)) :=
    (baireRowMap_continuous hb.mem_function (by simp)).binarySecondMap hT baireSpace_isTopologicalSpace
  refine ⟨?_, ?_⟩
  · simpa only [space_binaryProductSpace, baireSpace_carrier_eq] using
      (sep_subset : closedProjectionUnion b C (Topology.space T) ⊆ _)
  · apply mem_binaryProductSpace_of_local_rectangles hT baireSpace_isTopologicalSpace
    · intro p hp
      simpa only [space_binaryProductSpace] using (mem_sdiff_iff.mp hp).1
    · intro x hx y hy hxy
      have hyFun : y ∈ (ω : V) ^ (ω : V) := by rwa [← baireSpace_carrier_eq]
      have hn : y ‘ t ∈ (ω : V) := range_subset_of_mem_function hyFun _ (value_mem_range hyFun ht)
      have hbad : ⟨x, baireRow b (succ ∅) y⟩ₖ ∉ C ‘ (y ‘ t) := by
        intro h
        exact (mem_sdiff_iff.mp hxy).2 (pair_mem_closedProjectionUnion.mpr ⟨hx, hyFun, h⟩)
      have hOpen := hF.2 _ (hC _ hn).2
      have hmem : ⟨x, y⟩ₖ ∈ filterPreimage F
          (Topology.space (binaryProductSpace T (baireSpace : V)))
          (Topology.space (binaryProductSpace T (baireSpace : V)) \ C ‘ (y ‘ t)) := by
        refine mem_filterPreimage.mpr ⟨?_, ?_⟩
        · simpa only [space_binaryProductSpace] using kpair_mem_iff.mpr ⟨hx, hy⟩
        · rw [binarySecondMap_value (by simpa only [baireSpace_carrier_eq] using baireRowMap_mem hb.mem_function (by simp)) hx hy,
            baireRowMap_value hb.mem_function (by simp) hyFun]
          apply mem_sdiff_iff.mpr
          refine ⟨?_, hbad⟩
          rw [space_binaryProductSpace, baireSpace_carrier_eq]
          exact kpair_mem_iff.mpr ⟨hx, baireRow_mem hb.mem_function (by simp) hyFun⟩
      rw [topology_binaryProductSpace] at hOpen
      obtain ⟨_, hLocal⟩ := mem_basisTopology_iff.mp hOpen
      obtain ⟨Q, hQ, hxyQ, hQsub⟩ := hLocal _ hmem
      obtain ⟨_, U, hU, W, hW, rfl⟩ := mem_sep_iff.mp hQ
      obtain ⟨hxU, hyW⟩ := kpair_mem_iff.mp hxyQ
      let E := productCylinder (baireFamily : V) (ω : V) t {y ‘ t}
      have hE := baire_coordinate_cylinder_open ht hn
      refine ⟨U, hU, W ∩ E, baireSpace_isTopologicalSpace.inter_mem hW hE,
        hxU, mem_inter_iff.mpr ⟨hyW, ?_⟩, ?_⟩
      · apply mem_productCylinder_iff.mpr
        exact ⟨by simpa only [space_baireSpace] using hy, by simp⟩
      · intro p hp
        obtain ⟨a, ha, z, hz, rfl⟩ := mem_prod_iff.mp hp
        obtain ⟨hzW, hzE⟩ := mem_inter_iff.mp hz
        have hzS := baireSpace_isTopologicalSpace.member_subset_space hW z hzW
        have hzFun : z ∈ (ω : V) ^ (ω : V) := by rwa [← baireSpace_carrier_eq]
        have haS := hT.member_subset_space hU a ha
        have hzeq : z ‘ t = y ‘ t := by
          simpa only [mem_singleton_iff] using (mem_productCylinder_iff.mp hzE).2
        have hpre := (mem_filterPreimage.mp (hQsub _ (kpair_mem_iff.mpr ⟨ha, hzW⟩))).2
        rw [binarySecondMap_value (by simpa only [baireSpace_carrier_eq] using baireRowMap_mem hb.mem_function (by simp)) haS hzS,
          baireRowMap_value hb.mem_function (by simp) hzFun] at hpre
        refine mem_sdiff_iff.mpr ⟨?_, ?_⟩
        · simpa only [space_binaryProductSpace] using kpair_mem_iff.mpr ⟨haS, hzS⟩
        · intro hD
          have hDz := (pair_mem_closedProjectionUnion.mp hD).2.2
          change ⟨a, baireRow b (succ ∅) z⟩ₖ ∈ C ‘ (z ‘ t) at hDz
          rw [hzeq] at hDz
          exact (mem_sdiff_iff.mp hpre).2 hDz

theorem firstProjection_closedProjectionUnion {b C X x : V}
    (hb : Bijective b ((ω : V) ×ˢ (ω : V)) (ω : V)) :
    x ∈ firstProjection (closedProjectionUnion b C X) X ((ω : V) ^ (ω : V)) ↔
      ∃ n ∈ (ω : V), x ∈ firstProjection (C ‘ n) X ((ω : V) ^ (ω : V)) := by
  constructor
  · intro hx
    obtain ⟨hxX, y, hy, hD⟩ := mem_firstProjection.mp hx
    have ht : b ‘ ⟨(∅ : V), (∅ : V)⟩ₖ ∈ (ω : V) :=
      range_subset_of_mem_function hb.mem_function _
        (value_mem_range hb.mem_function (kpair_mem_iff.mpr ⟨by simp, by simp⟩))
    exact ⟨_, range_subset_of_mem_function hy _ (value_mem_range hy ht),
      mem_firstProjection.mpr ⟨hxX, _, baireRow_mem hb.mem_function (by simp) hy,
        (pair_mem_closedProjectionUnion.mp hD).2.2⟩⟩
  · rintro ⟨n, hn, hx⟩
    obtain ⟨hxX, z, hz, hxz⟩ := mem_firstProjection.mp hx
    obtain ⟨y, hy, hTag, hRow⟩ := baire_tag_row_surjective hb hn hz
    refine mem_firstProjection.mpr ⟨hxX, y, hy,
      pair_mem_closedProjectionUnion.mpr ⟨hxX, hy, ?_⟩⟩
    rwa [hTag, hRow]

theorem isClosedBaireProjection_countable_union (hCC : HasCountableChoice V)
    {T A : V} (hT : IsTopologicalSpace T)
    (hA : ∀ n ∈ (ω : V), IsClosedBaireProjection T (A ‘ n)) :
    IsClosedBaireProjection T {x ∈ Topology.space T; ∃ n ∈ (ω : V), x ∈ A ‘ n} := by
  let P := binaryProductSpace T (baireSpace : V)
  let X := Topology.space T
  let Y := Topology.space (baireSpace : V)
  obtain ⟨C, _, hSelected⟩ := hCC.select_definable_relation
    (Y := ℘ (Topology.space P)) (CardLE.refl (ω : V))
    (fun n R ↦ IsClosed P R ∧ firstProjection R X Y = A ‘ n)
    (by definability) (by
      intro n hn
      obtain ⟨R, hR, hRA⟩ := hA n hn
      exact ⟨R, mem_power_iff.mpr hR.1, hR, hRA⟩)
  obtain ⟨b, hb, _, _⟩ := exists_baire_sequence_coding (V := V)
  refine ⟨closedProjectionUnion b C X,
    closedProjectionUnion_isClosed hb hT (fun n hn ↦ (hSelected n hn).1), ?_⟩
  ext x
  rw [baireSpace_carrier_eq, firstProjection_closedProjectionUnion hb]
  simp only [mem_sep_iff]
  constructor
  · rintro ⟨n, hn, hx⟩
    have hxX := (mem_firstProjection.mp hx).1
    have heq := (hSelected n hn).2
    simp only [Y, baireSpace_carrier_eq] at heq
    rw [heq] at hx
    exact ⟨hxX, n, hn, hx⟩
  · rintro ⟨hxX, n, hn, hx⟩
    refine ⟨n, hn, ?_⟩
    have heq := (hSelected n hn).2
    simp only [Y, baireSpace_carrier_eq] at heq
    rwa [heq]

end LO.FirstOrder.SetTheory
