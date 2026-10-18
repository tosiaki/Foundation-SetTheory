module

public import Foundation.FirstOrder.SetTheory.ContinuousMapOperations

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The two canonical coordinate maps of a binary product. -/
noncomputable def binaryCoordinateMap (first : Bool) (X Y : V) : V :=
  sep ((X ×ˢ Y) ×ˢ (if first then X else Y))
    (fun q ↦ kpair.π₂ q =
      (if first then kpair.π₁ (kpair.π₁ q) else kpair.π₂ (kpair.π₁ q)))
    (by cases first <;> simp only [Bool.false_eq_true, if_false, if_true] <;> definability)

theorem binaryCoordinateMap_mem (first : Bool) (X Y : V) :
    binaryCoordinateMap first X Y ∈ (if first then X else Y) ^ (X ×ˢ Y) := by
  apply mem_function.intro sep_subset
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
  cases first <;>
    simp only [binaryCoordinateMap, Bool.false_eq_true, if_false, if_true,
      mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  · exact ⟨y, ⟨⟨⟨hx, hy⟩, hy⟩, rfl⟩, fun z hz ↦ hz.2⟩
  · exact ⟨x, ⟨⟨⟨hx, hy⟩, hx⟩, rfl⟩, fun z hz ↦ hz.2⟩

theorem binaryCoordinateMap_value (first : Bool) {X Y x y : V}
    (hx : x ∈ X) (hy : y ∈ Y) :
    (binaryCoordinateMap first X Y) ‘ ⟨x, y⟩ₖ = (if first then x else y) := by
  apply value_eq_of_kpair_mem (binaryCoordinateMap_mem first X Y)
  cases first <;>
    simp only [binaryCoordinateMap, Bool.false_eq_true, if_false, if_true,
      mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  · exact ⟨⟨⟨hx, hy⟩, hy⟩, trivial⟩
  · exact ⟨⟨⟨hx, hy⟩, hx⟩, trivial⟩

theorem binaryCoordinateMap_continuous (first : Bool) {S T : V}
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) :
    IsContinuousMap (binaryCoordinateMap first (Topology.space S) (Topology.space T))
      (binaryProductSpace S T) (if first then S else T) := by
  constructor
  · simpa only [space_binaryProductSpace, apply_ite] using
      binaryCoordinateMap_mem first (Topology.space S) (Topology.space T)
  · intro U hU
    apply mem_binaryProductSpace_of_local_rectangles hS hT
    · intro p hp
      simpa only [space_binaryProductSpace] using (mem_filterPreimage.mp hp).1
    · intro x hx y hy hxy
      have hv := (mem_filterPreimage.mp hxy).2
      rw [binaryCoordinateMap_value first hx hy] at hv
      cases first
      · simp only [Bool.false_eq_true, if_false] at hU hv
        refine ⟨Topology.space S, hS.space_mem_topology, U, hU, hx, hv, ?_⟩
        intro p hp
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
        have hbT := hT.member_subset_space hU b hb
        refine mem_filterPreimage.mpr ⟨?_, ?_⟩
        · rw [space_binaryProductSpace]; exact kpair_mem_iff.mpr ⟨ha, hbT⟩
        · simpa only [binaryCoordinateMap_value false ha hbT, Bool.false_eq_true, if_false] using hb
      · simp only [if_true] at hU hv
        refine ⟨U, hU, Topology.space T, hT.space_mem_topology, hv, hy, ?_⟩
        intro p hp
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
        have haS := hS.member_subset_space hU a ha
        refine mem_filterPreimage.mpr ⟨?_, ?_⟩
        · rw [space_binaryProductSpace]; exact kpair_mem_iff.mpr ⟨haS, hb⟩
        · simpa only [binaryCoordinateMap_value true haS hb, if_true] using ha

end LO.FirstOrder.SetTheory
