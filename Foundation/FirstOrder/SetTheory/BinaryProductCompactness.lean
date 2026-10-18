module

public import Foundation.FirstOrder.SetTheory.CompactTopology
public import Foundation.FirstOrder.SetTheory.BinaryProductTopology

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A cover of a compact vertical fiber covers a whole horizontal tube with
finitely many of its members. All adequate rectangles are collected before
compactness is applied; their finitely many witnesses are combined by finite
set induction, with no internal choice principle. -/
theorem IsCompactSubset.binaryProduct_tube {S T L C x : V}
    (hS : IsTopologicalSpace S) (hL : IsCompactSubset T L)
    (hx : x ∈ Topology.space S)
    (hC : C ⊆ Topology.topology (binaryProductSpace S T))
    (hCover : ∀ y ∈ L, ⟨x, y⟩ₖ ∈ ⋃ˢ C) :
    ∃ U ∈ Topology.topology S, x ∈ U ∧
      ∃ D, D ⊆ C ∧ IsFinite D ∧ U ×ˢ L ⊆ ⋃ˢ D := by
  let F : V := {W ∈ Topology.topology T;
    ∃ U ∈ Topology.topology S, x ∈ U ∧ ∃ O ∈ C, U ×ˢ W ⊆ O}
  have hF : F ⊆ Topology.topology T := sep_subset
  have hLF : L ⊆ ⋃ˢ F := by
    intro y hy
    obtain ⟨O, hO, hxyO⟩ := mem_sUnion_iff.mp (hCover y hy)
    have hOpen := hC O hO
    rw [topology_binaryProductSpace] at hOpen
    obtain ⟨R, hR, hxyR, hRO⟩ := (mem_basisTopology_iff.mp hOpen).2 _ hxyO
    obtain ⟨_, U, hU, W, hW, rfl⟩ := mem_sep_iff.mp hR
    obtain ⟨hxU, hyW⟩ := kpair_mem_iff.mp hxyR
    exact mem_sUnion_iff.mpr ⟨W, mem_sep_iff.mpr
      ⟨hW, U, hU, hxU, O, hO, hRO⟩, hyW⟩
  obtain ⟨J, hJF, hJ, hLJ⟩ := hL.finite_subcover hF hLF
  have hBuild := finiteSet_induction
    (P := fun J : V ↦ J ⊆ F →
      ∃ U ∈ Topology.topology S, x ∈ U ∧
        ∃ D, D ⊆ C ∧ IsFinite D ∧ U ×ˢ (⋃ˢ J) ⊆ ⋃ˢ D)
    (by definability) ?_ ?_ hJ
  · obtain ⟨U, hU, hxU, D, hDC, hD, hTube⟩ := hBuild hJF
    exact ⟨U, hU, hxU, D, hDC, hD,
      subset_trans (prod_subset_prod_of_subset (subset_refl U) hLJ) hTube⟩
  · intro _
    refine ⟨Topology.space S, hS.space_mem_topology, hx, ∅,
      empty_subset C, IsFinite.of_mem_ω zero_mem_ω, ?_⟩
    simp only [sUnion_empty_eq_empty, prod_empty]
    exact empty_subset _
  · intro W J ih hSub
    obtain ⟨_, U, hU, hxU, O, hO, hRect⟩ :=
      mem_sep_iff.mp (hSub W (mem_insert.mpr (Or.inl rfl)))
    obtain ⟨A, hA, hxA, D, hDC, hD, hTube⟩ :=
      ih (fun Z hZ ↦ hSub Z (mem_insert.mpr (Or.inr hZ)))
    have hInsert : IsFinite (insert O D) := by
      have he : insert O D = ({O} : V) ∪ D := by
        ext Q
        simp only [mem_insert, mem_union_iff, mem_singleton_iff]
      rw [he]
      exact (IsFinite.singleton O).union hD
    refine ⟨U ∩ A, hS.inter_mem hU hA, mem_inter_iff.mpr ⟨hxU, hxA⟩,
      insert O D, ?_, hInsert, ?_⟩
    · intro Q hQ
      exact (mem_insert.mp hQ).elim (fun he ↦ he ▸ hO) (hDC Q)
    · intro p hp
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
      obtain ⟨haU, haA⟩ := mem_inter_iff.mp ha
      obtain ⟨Z, hZ, hbZ⟩ := mem_sUnion_iff.mp hb
      rcases mem_insert.mp hZ with rfl | hZJ
      · exact mem_sUnion_iff.mpr ⟨O, mem_insert.mpr (Or.inl rfl),
          hRect _ (kpair_mem_iff.mpr ⟨haU, hbZ⟩)⟩
      · obtain ⟨Q, hQ, habQ⟩ := mem_sUnion_iff.mp
          (hTube _ (kpair_mem_iff.mpr
            ⟨haA, mem_sUnion_iff.mpr ⟨Z, hZJ, hbZ⟩⟩))
        exact mem_sUnion_iff.mpr ⟨Q, mem_insert.mpr (Or.inr hQ), habQ⟩

/-- The binary product of two internally compact subsets is compact in ZF.
The proof only selects witnesses over finite subcovers. -/
theorem IsCompactSubset.binaryProduct {S T K L : V}
    (hS : IsTopologicalSpace S) (_hT : IsTopologicalSpace T)
    (hK : IsCompactSubset S K) (hL : IsCompactSubset T L) :
    IsCompactSubset (binaryProductSpace S T) (K ×ˢ L) := by
  refine ⟨?_, ?_⟩
  · rw [space_binaryProductSpace]
    exact prod_subset_prod_of_subset hK.subset_space hL.subset_space
  intro C hC hCover
  let F : V := {U ∈ Topology.topology S;
    ∃ D, D ⊆ C ∧ IsFinite D ∧ U ×ˢ L ⊆ ⋃ˢ D}
  have hF : F ⊆ Topology.topology S := sep_subset
  have hKF : K ⊆ ⋃ˢ F := by
    intro x hx
    obtain ⟨U, hU, hxU, D, hDC, hD, hTube⟩ :=
      hL.binaryProduct_tube hS (hK.subset_space x hx) hC
        (fun y hy ↦ hCover _ (kpair_mem_iff.mpr ⟨hx, hy⟩))
    exact mem_sUnion_iff.mpr ⟨U, mem_sep_iff.mpr ⟨hU, D, hDC, hD, hTube⟩, hxU⟩
  obtain ⟨J, hJF, hJ, hKJ⟩ := hK.finite_subcover hF hKF
  have hBuild := finiteSet_induction
    (P := fun J : V ↦ J ⊆ F →
      ∃ D, D ⊆ C ∧ IsFinite D ∧ (⋃ˢ J) ×ˢ L ⊆ ⋃ˢ D)
    (by definability) ?_ ?_ hJ
  · obtain ⟨D, hDC, hD, hTube⟩ := hBuild hJF
    exact ⟨D, hDC, hD,
      subset_trans (prod_subset_prod_of_subset hKJ (subset_refl L)) hTube⟩
  · intro _
    refine ⟨∅, empty_subset C, IsFinite.of_mem_ω zero_mem_ω, ?_⟩
    simp only [sUnion_empty_eq_empty, empty_prod]
    exact empty_subset _
  · intro U J ih hSub
    obtain ⟨_, D, hDC, hD, hTube⟩ :=
      mem_sep_iff.mp (hSub U (mem_insert.mpr (Or.inl rfl)))
    obtain ⟨E, hEC, hE, hOld⟩ :=
      ih (fun A hA ↦ hSub A (mem_insert.mpr (Or.inr hA)))
    refine ⟨D ∪ E, ?_, hD.union hE, ?_⟩
    · intro O hO
      exact (mem_union_iff.mp hO).elim (hDC O) (hEC O)
    · intro p hp
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      rcases mem_insert.mp hA with rfl | hAJ
      · obtain ⟨O, hO, hxyO⟩ := mem_sUnion_iff.mp
          (hTube _ (kpair_mem_iff.mpr ⟨hxA, hy⟩))
        exact mem_sUnion_iff.mpr ⟨O, mem_union_iff.mpr (Or.inl hO), hxyO⟩
      · obtain ⟨O, hO, hxyO⟩ := mem_sUnion_iff.mp
          (hOld _ (kpair_mem_iff.mpr ⟨mem_sUnion_iff.mpr ⟨A, hAJ, hxA⟩, hy⟩))
        exact mem_sUnion_iff.mpr ⟨O, mem_union_iff.mpr (Or.inr hO), hxyO⟩

end LO.FirstOrder.SetTheory
