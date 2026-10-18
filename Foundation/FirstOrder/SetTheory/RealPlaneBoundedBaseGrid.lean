module

public import Foundation.FirstOrder.SetTheory.RealPlaneFiniteCoverSections

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A prescribed scalar interval containing every rectangle base admits a
finite separating grid. The construction needs no choice. -/
theorem exists_realPlaneFiniteRectangle_base_partition_in {a b N C : V}
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hC : C ∈ (realHalfOpenIntervals : V))
    (hBases : ∀ i ∈ N,
      realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ⊆ C) :
    ∃ G, IsFinitePartitionIn realHalfOpenIntervals C G ∧
      (∀ i ∈ N, ∀ D ∈ G,
        D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ∨
        ∀ x ∈ D, x ∉ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V))) ∧
      (∀ D ∈ G, ∀ x ∈ D,
        realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b N) x =
          realPlaneFiniteRectangleColumn a b N D) ∧
      (∀ x, x ∉ C → realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b N) x = ∅) := by
  let Base : V → V := fun i ↦
    realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V))
  have hBase : ∀ i ∈ N, Base i ∈ (realHalfOpenIntervals : V) := by
    intro i hi
    have hai := range_subset_of_mem_function ha _ (value_mem_range ha hi)
    have hbi := range_subset_of_mem_function hb _ (value_mem_range hb hi)
    exact mem_realHalfOpenIntervals.mpr ⟨_, range_subset_of_mem_function hai _
      (value_mem_range hai (by simp)), _, range_subset_of_mem_function hbi _
      (value_mem_range hbi (by simp)), rfl⟩
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    N realHalfOpenIntervals Base (by dsimp [Base]; definability) hBase
  have hVal : ∀ i ∈ N, g ‘ i = Base i :=
    fun i hi ↦ value_eq_of_kpair_mem hg ((hGraph i hi _).mpr rfl)
  have hImage : image g N = range g := by
    ext y
    simp only [mem_image_iff, mem_range_iff]
    exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, (mem_of_mem_functions hg hi).1, hi⟩⟩
  have hFinite : IsFinite (range g) := hImage ▸
    (IsFinite.of_mem_ω hN).image_of_mem_function hg (subset_refl N)
  obtain ⟨G, hG, hSep⟩ := realHalfOpenIntervals_isSemiring.exists_finite_separating_partition
    hC hFinite (range_subset_of_mem_function hg)
  have hSeparated : ∀ i ∈ N, ∀ D ∈ G, D ⊆ Base i ∨ ∀ x ∈ D, x ∉ Base i := by
    intro i hi D hD
    simpa only [hVal i hi] using hSep _ (value_mem_range hg hi) D hD
  refine ⟨G, hG, hSeparated, ?_, ?_⟩
  · intro D hD x hx
    ext y
    rw [mem_realPlaneVerticalSection_finiteRectangleUnion, mem_realPlaneFiniteRectangleColumn]
    constructor
    · rintro ⟨i, hi, hxBase, hy⟩
      refine ⟨i, hi, ?_, hy⟩
      rcases hSeparated i hi D hD with hIn | hOut
      · exact hIn
      · exact False.elim (hOut x hx hxBase)
    · rintro ⟨i, hi, hIn, hy⟩
      exact ⟨i, hi, hIn x hx, hy⟩
  · intro x hxNot
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, hxBase, _⟩ := mem_realPlaneVerticalSection_finiteRectangleUnion.mp hy
      exact False.elim (hxNot (hBases i hi x hxBase))
    · intro hy
      exact False.elim (not_mem_empty hy)

/-- Indexed base-grid data inside a prescribed containing interval. Empty
and degenerate bases are handled by the same separating-partition argument.
No interval enlargement or endpoint choice is required. -/
theorem exists_realPlaneFiniteRectangle_indexed_base_grid_in {a b N C : V}
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hC : C ∈ (realHalfOpenIntervals : V))
    (hBases : ∀ i ∈ N,
      realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ⊆ C) :
    ∃ K ∈ (ω : V), ∃ f ∈ (℘ (reals : V)) ^ (ω : V),
      (∀ i ∈ K, f ‘ i ∈ (realHalfOpenIntervals : V)) ∧
      (∀ i ∈ K, f ‘ i ⊆ C) ∧
      (∀ i ∈ K, ∀ j ∈ K, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) ∧
      (∀ j ∈ N, realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)) =
        ⋃ˢ (image f {i ∈ K; f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))})) ∧
      (∀ i ∈ K, ∀ x ∈ f ‘ i,
        realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b N) x =
          realPlaneFiniteRectangleColumn a b N (f ‘ i)) ∧
      (∀ x, x ∉ C → realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b N) x = ∅) := by
  obtain ⟨G, hG, hSep, hConstant, hOutside⟩ :=
    exists_realPlaneFiniteRectangle_base_partition_in hN ha hb hC hBases
  obtain ⟨K, hK, f, hf, hCells, hCover, hInjective⟩ := exists_finite_subset_padded_sequence hG.2.1
    (fun D hD ↦ mem_power_iff.mpr (realHalfOpenIntervals_isSemiring.1 D (hG.1 D hD)))
  have hCellSub : ∀ i ∈ K, f ‘ i ⊆ C := by
    intro i hi x hx
    exact hG.2.2.1 ▸ mem_sUnion_iff.mpr ⟨f ‘ i, hCells i hi, hx⟩
  refine ⟨K, hK, f, hf, fun i hi ↦ hG.1 _ (hCells i hi), hCellSub, ?_, ?_, ?_, hOutside⟩
  · intro i hi j hj hij
    exact hG.2.2.2 _ (hCells i hi) _ (hCells j hj)
      (fun hh ↦ hij (hInjective i hi j hj hh))
  · intro j hj
    ext x
    constructor
    · intro hx
      have hxC := hBases j hj x hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp (hG.2.2.1.symm ▸ hxC)
      obtain ⟨i, hi, hVal⟩ := hCover D hD
      have hIn : D ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)) := by
        rcases hSep j hj D hD with hIn | hOut
        · exact hIn
        · exact False.elim (hOut x hxD hx)
      obtain ⟨E, _, hiE⟩ := exists_of_mem_function hf i (IsOrdinal.ω.transitive _ hK _ hi)
      have hED : E = D := (value_eq_of_kpair_mem hf hiE).symm.trans hVal
      refine mem_sUnion_iff.mpr ⟨E, mem_image_iff.mpr ⟨i, ?_, hiE⟩, hED.symm ▸ hxD⟩
      exact mem_sep_iff.mpr ⟨hi, hVal.symm ▸ hIn⟩
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
      have hIn := (mem_sep_iff.mp hi).2
      exact hIn x ((value_eq_of_kpair_mem hf hiD).symm ▸ hxD)
  · intro i hi
    exact hConstant _ (hCells i hi)

end LO.FirstOrder.SetTheory
