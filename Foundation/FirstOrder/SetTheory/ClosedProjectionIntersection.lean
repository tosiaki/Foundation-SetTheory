module

public import Foundation.FirstOrder.SetTheory.ClosedBaireProjection
public import Foundation.FirstOrder.SetTheory.BaireSequenceCoding

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Simultaneously impose all closed witness conditions using the rows of
a single Baire parameter. -/
noncomputable def closedProjectionIntersection (b C X : V) : V :=
  {p ∈ X ×ˢ ((ω : V) ^ (ω : V));
    ∀ n ∈ (ω : V), ⟨kpair.π₁ p, baireRow b n (kpair.π₂ p)⟩ₖ ∈ C ‘ n}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem pair_mem_closedProjectionIntersection {b C X x y : V} :
    ⟨x, y⟩ₖ ∈ closedProjectionIntersection b C X ↔
      x ∈ X ∧ y ∈ (ω : V) ^ (ω : V) ∧
        ∀ n ∈ (ω : V), ⟨x, baireRow b n y⟩ₖ ∈ C ‘ n := by
  simp only [closedProjectionIntersection, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem closedProjectionIntersection_isClosed {b C T : V}
    (hb : Bijective b ((ω : V) ×ˢ (ω : V)) (ω : V))
    (hT : IsTopologicalSpace T)
    (hC : ∀ n ∈ (ω : V), IsClosed (binaryProductSpace T (baireSpace : V)) (C ‘ n)) :
    IsClosed (binaryProductSpace T (baireSpace : V))
      (closedProjectionIntersection b C (Topology.space T)) := by
  let P := binaryProductSpace T (baireSpace : V)
  have hP : IsTopologicalSpace P := binaryProductSpace_isTopologicalSpace hT baireSpace_isTopologicalSpace
  let F := fun n ↦ binarySecondMap (Topology.space T)
    (Topology.space (baireSpace : V)) (Topology.space (baireSpace : V)) (baireRowMap b n)
  have hF (n : V) (hn : n ∈ (ω : V)) : IsContinuousMap (F n) P P :=
    (baireRowMap_continuous hb.mem_function hn).binarySecondMap hT baireSpace_isTopologicalSpace
  have hPre (n : V) (hn : n ∈ (ω : V)) :
      IsClosed P (filterPreimage (F n) (Topology.space P) (C ‘ n)) :=
    (hF n hn).closed_preimage (hC n hn)
  refine ⟨?_, ?_⟩
  · simpa only [space_binaryProductSpace, baireSpace_carrier_eq] using
      (sep_subset : closedProjectionIntersection b C (Topology.space T) ⊆ _)
  · apply hP.basisTopology_subset (B := Topology.topology P) (subset_refl _)
    apply mem_basisTopology_iff.mpr
    refine ⟨fun p hp ↦ (mem_sdiff_iff.mp hp).1, ?_⟩
    intro p hp
    obtain ⟨hpP, hpD⟩ := mem_sdiff_iff.mp hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp
      (show p ∈ Topology.space T ×ˢ Topology.space (baireSpace : V) from
        by simpa only [P, space_binaryProductSpace] using hpP)
    have hyFun : y ∈ (ω : V) ^ (ω : V) := by rwa [← baireSpace_carrier_eq]
    have hnot : ¬ ∀ n ∈ (ω : V), ⟨x, baireRow b n y⟩ₖ ∈ C ‘ n :=
      fun h ↦ hpD (pair_mem_closedProjectionIntersection.mpr ⟨hx, hyFun, h⟩)
    obtain ⟨n, hn⟩ := not_forall.mp hnot
    obtain ⟨hn, hbad⟩ := Classical.not_imp.mp hn
    refine ⟨Topology.space P \ filterPreimage (F n) (Topology.space P) (C ‘ n),
      (hPre n hn).2, ?_, ?_⟩
    · apply mem_sdiff_iff.mpr
      refine ⟨by simpa only [P, space_binaryProductSpace] using
        (kpair_mem_iff.mpr ⟨hx, hy⟩), ?_⟩
      intro hmem
      have hm := (mem_filterPreimage.mp hmem).2
      rw [binarySecondMap_value (by simpa only [baireSpace_carrier_eq] using baireRowMap_mem hb.mem_function hn) hx hy,
        baireRowMap_value hb.mem_function hn hyFun] at hm
      exact hbad hm
    · intro q hq
      obtain ⟨hqP, hqPre⟩ := mem_sdiff_iff.mp hq
      refine mem_sdiff_iff.mpr ⟨hqP, ?_⟩
      intro hqD
      obtain ⟨a, ha, z, hz, rfl⟩ := mem_prod_iff.mp
        (show q ∈ Topology.space T ×ˢ Topology.space (baireSpace : V) from
          by simpa only [P, space_binaryProductSpace] using hqP)
      have hzFun : z ∈ (ω : V) ^ (ω : V) := by rwa [← baireSpace_carrier_eq]
      apply hqPre
      refine mem_filterPreimage.mpr ⟨hqP, ?_⟩
      rw [binarySecondMap_value (by simpa only [baireSpace_carrier_eq] using baireRowMap_mem hb.mem_function hn) ha hz,
        baireRowMap_value hb.mem_function hn hzFun]
      exact (pair_mem_closedProjectionIntersection.mp hqD).2.2 n hn

/-- Countable choice is used only to select the witnesses; packing and the
closedness argument are choice-free. -/
theorem firstProjection_closedProjectionIntersection (hCC : HasCountableChoice V)
    {b C X x : V} (hb : Bijective b ((ω : V) ×ˢ (ω : V)) (ω : V)) :
    x ∈ firstProjection (closedProjectionIntersection b C X) X ((ω : V) ^ (ω : V)) ↔
      x ∈ X ∧ ∀ n ∈ (ω : V), x ∈ firstProjection (C ‘ n) X ((ω : V) ^ (ω : V)) := by
  constructor
  · intro hx
    obtain ⟨hxX, y, hy, hxy⟩ := mem_firstProjection.mp hx
    refine ⟨hxX, fun n hn ↦ mem_firstProjection.mpr ⟨hxX,
      baireRow b n y, baireRow_mem hb.mem_function hn hy, ?_⟩⟩
    exact (pair_mem_closedProjectionIntersection.mp hxy).2.2 n hn
  · rintro ⟨hxX, hAll⟩
    obtain ⟨p, hp, hSelected⟩ := hCC.select_definable_relation
      (Y := (ω : V) ^ (ω : V)) (CardLE.refl (ω : V))
      (fun n y ↦ ⟨x, y⟩ₖ ∈ C ‘ n) (by definability)
      (fun n hn ↦ (mem_firstProjection.mp (hAll n hn)).2)
    obtain ⟨y, hy, hRows⟩ := baireRow_simultaneously_surjective hb hp
    refine mem_firstProjection.mpr ⟨hxX, y, hy,
      pair_mem_closedProjectionIntersection.mpr ⟨hxX, hy, ?_⟩⟩
    intro n hn
    rw [hRows n hn]
    exact hSelected n hn

/-- Closed Baire projections are closed under countable intersections.
The relative formulation includes the empty intersection, equal to the
whole carrier. -/
theorem isClosedBaireProjection_countable_intersection (hCC : HasCountableChoice V)
    {T A : V} (hT : IsTopologicalSpace T)
    (hA : ∀ n ∈ (ω : V), IsClosedBaireProjection T (A ‘ n)) :
    IsClosedBaireProjection T {x ∈ Topology.space T; ∀ n ∈ (ω : V), x ∈ A ‘ n} := by
  let P := binaryProductSpace T (baireSpace : V)
  let X := Topology.space T
  let Y := Topology.space (baireSpace : V)
  obtain ⟨C, hC, hSelected⟩ := hCC.select_definable_relation
    (Y := ℘ (Topology.space P)) (CardLE.refl (ω : V))
    (fun n R ↦ IsClosed P R ∧ firstProjection R X Y = A ‘ n)
    (by definability) (by
      intro n hn
      obtain ⟨R, hR, hRA⟩ := hA n hn
      exact ⟨R, mem_power_iff.mpr hR.1, hR, hRA⟩)
  obtain ⟨b, hb, _, _⟩ := exists_baire_sequence_coding (V := V)
  refine ⟨closedProjectionIntersection b C X,
    closedProjectionIntersection_isClosed hb hT (fun n hn ↦ (hSelected n hn).1), ?_⟩
  ext x
  rw [baireSpace_carrier_eq, firstProjection_closedProjectionIntersection hCC hb]
  simp only [mem_sep_iff]
  constructor
  · rintro ⟨hx, hall⟩
    refine ⟨hx, fun n hn ↦ ?_⟩
    have heq := (hSelected n hn).2
    simp only [Y, baireSpace_carrier_eq] at heq
    rw [← heq]
    exact hall n hn
  · rintro ⟨hx, hall⟩
    refine ⟨hx, fun n hn ↦ ?_⟩
    have heq := (hSelected n hn).2
    simp only [Y, baireSpace_carrier_eq] at heq
    rw [heq]
    exact hall n hn

end LO.FirstOrder.SetTheory
