module

public import Foundation.FirstOrder.SetTheory.CompactContinuousMaps

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A topological embedding is continuous and injective, and every source
open set is the preimage of an ambient target open set. This is precisely
the inverse-continuity condition for the map onto its image. -/
def IsTopologicalEmbedding (f S T : V) : Prop :=
  IsContinuousMap f S T ∧ Injective f ∧
    ∀ U ∈ Topology.topology S, ∃ W ∈ Topology.topology T,
      filterPreimage f (Topology.space S) W = U

instance IsTopologicalEmbedding.definable : ℒₛₑₜ-relation₃[V] IsTopologicalEmbedding := by
  unfold IsTopologicalEmbedding
  definability

/-- A point outside a compact subset of a Hausdorff space has an open
neighborhood disjoint from it. Finite induction combines separation
witnesses; no family of witnesses is selected by a choice principle. -/
theorem IsCompactSubset.exists_disjoint_open_of_not_mem {T K x : V}
    (hK : IsCompactSubset T K) (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hx : x ∈ Topology.space T) (hxK : x ∉ K) :
    ∃ U ∈ Topology.topology T, x ∈ U ∧ U ∩ K = ∅ := by
  classical
  let C : V := {W ∈ Topology.topology T;
    ∃ U ∈ Topology.topology T, x ∈ U ∧ U ∩ W = ∅}
  have hCOpen : C ⊆ Topology.topology T := sep_subset
  have hCover : K ⊆ ⋃ˢ C := by
    intro y hy
    obtain ⟨U, hU, hxU, W, hW, hyW, hUW⟩ := hHaus.exists_disjoint_open hx
      (hK.subset_space y hy) (fun hxy ↦ hxK (hxy.symm ▸ hy))
    exact mem_sUnion_iff.mpr ⟨W, mem_sep_iff.mpr ⟨hW, U, hU, hxU, hUW⟩, hyW⟩
  obtain ⟨D, hDC, hFinite, hKD⟩ := hK.finite_subcover hCOpen hCover
  have hCombine : ∀ H : V, IsFinite H → H ⊆ C →
      ∃ U ∈ Topology.topology T, x ∈ U ∧ U ∩ ⋃ˢ H = ∅ := by
    intro H hFin
    apply finiteSet_induction
      (P := fun H : V ↦ H ⊆ C →
        ∃ U ∈ Topology.topology T, x ∈ U ∧ U ∩ ⋃ˢ H = ∅)
      (by definability) ?_ ?_ hFin
    · intro _
      exact ⟨Topology.space T, hT.space_mem_topology, hx, by ext z; simp⟩
    · intro W H ih hHC
      obtain ⟨U, hU, hxU, hUW⟩ := (mem_sep_iff.mp (hHC W (mem_insert.mpr (Or.inl rfl)))).2
      obtain ⟨O, hO, hxO, hOH⟩ := ih
        (fun Z hZ ↦ hHC Z (mem_insert.mpr (Or.inr hZ)))
      refine ⟨U ∩ O, hT.isTopologyOn.inter_mem hU hO,
        mem_inter_iff.mpr ⟨hxU, hxO⟩, ?_⟩
      apply subset_empty_iff_eq_empty.mp
      intro z hz
      obtain ⟨hzN, hzUnion⟩ := mem_inter_iff.mp hz
      obtain ⟨Z, hZ, hzZ⟩ := mem_sUnion_iff.mp hzUnion
      rcases mem_insert.mp hZ with hZW | hZH
      · have he : z ∈ U ∩ W := mem_inter_iff.mpr ⟨(mem_inter_iff.mp hzN).1, hZW ▸ hzZ⟩
        rwa [hUW] at he
      · have he : z ∈ O ∩ ⋃ˢ H := mem_inter_iff.mpr
          ⟨(mem_inter_iff.mp hzN).2, mem_sUnion_iff.mpr ⟨Z, hZH, hzZ⟩⟩
        rwa [hOH] at he
  obtain ⟨U, hU, hxU, hUD⟩ := hCombine D hFinite hDC
  refine ⟨U, hU, hxU, subset_empty_iff_eq_empty.mp ?_⟩
  intro z hz
  have he : z ∈ U ∩ ⋃ˢ D :=
    mem_inter_iff.mpr ⟨(mem_inter_iff.mp hz).1, hKD z (mem_inter_iff.mp hz).2⟩
  rwa [hUD] at he

/-- Compact subsets of Hausdorff spaces are closed internally in ZF. -/
theorem IsCompactSubset.isClosed {T K : V} (hK : IsCompactSubset T K)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T) : IsClosed T K := by
  classical
  have hEq : closure T K = K := by
    apply subset_antisymm
    · intro x hx
      by_contra hxK
      obtain ⟨U, hU, hxU, hUK⟩ := hK.exists_disjoint_open_of_not_mem hT hHaus
        (hT.closure_isClosed.subset_space x hx) hxK
      obtain ⟨y, hy⟩ := (hT.mem_closure_iff.mp hx).2 U (IsNeighborhood.of_open hT hU hxU)
      rw [hUK] at hy
      exact not_mem_empty hy
    · intro x hx
      exact hT.subset_closure x (mem_inter_iff.mpr ⟨hx, hK.subset_space x hx⟩)
  exact hEq ▸ hT.closure_isClosed

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Taking the image of the whole internal source gives the literal range. -/
theorem image_source_eq_range {f X Y : V} (hf : f ∈ Y ^ X) :
    (f “ X) = range f := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, _, hxy⟩ := mem_image_iff.mp hy
    exact mem_range_iff.mpr ⟨x, hxy⟩
  · intro hy
    obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
    exact mem_image_iff.mpr ⟨x, (mem_of_mem_functions hf hxy).1, hxy⟩

/-- A continuous map from a compact carrier has compact range. -/
theorem IsContinuousMap.range_compact {f S T : V} (hf : IsContinuousMap f S T)
    (hCompact : IsCompactSubset S (Topology.space S)) : IsCompactSubset T (range f) := by
  simpa only [image_source_eq_range hf.1] using hf.image_compact hCompact

/-- A compact-source continuous map into a Hausdorff target has closed range. -/
theorem IsContinuousMap.range_isClosed_of_compact {f S T : V}
    (hf : IsContinuousMap f S T) (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hCompact : IsCompactSubset S (Topology.space S)) : IsClosed T (range f) :=
  (hf.range_compact hCompact).isClosed hT hHaus

/-- Every continuous injection from a compact space into a Hausdorff space
is a topological embedding. Complementary closed images witness inverse
continuity on the range, without constructing a chosen inverse function. -/
theorem IsContinuousMap.isTopologicalEmbedding_of_compact {f S T : V}
    (hf : IsContinuousMap f S T) (hS : IsTopologicalSpace S)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hCompact : IsCompactSubset S (Topology.space S)) (hInj : Injective f) :
    IsTopologicalEmbedding f S T := by
  refine ⟨hf, hInj, ?_⟩
  have hPair (x : V) (hx : x ∈ Topology.space S) : ⟨x, f ‘ x⟩ₖ ∈ f := by
    obtain ⟨y, _, hxy⟩ := exists_of_mem_function hf.1 x hx
    exact (value_eq_of_kpair_mem hf.1 hxy).symm ▸ hxy
  intro U hU
  let A := Topology.space S \ U
  have hAClosed : IsClosed S A := hS.sdiff_isClosed hU
  have hACompact := hCompact.closed_subset hAClosed hAClosed.subset_space
  have hImageClosed := (hf.image_compact hACompact).isClosed hT hHaus
  refine ⟨Topology.space T \ (f “ A), hImageClosed.complement_mem, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hxS, hfx⟩ := mem_filterPreimage.mp hx
    by_contra hxU
    exact (mem_sdiff_iff.mp hfx).2 (mem_image_iff.mpr
      ⟨x, mem_sdiff_iff.mpr ⟨hxS, hxU⟩, hPair x hxS⟩)
  · intro hx
    have hxS := hS.isTopologyOn.member_subset_space hU x hx
    refine mem_filterPreimage.mpr ⟨hxS, mem_sdiff_iff.mpr
      ⟨range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hxS), ?_⟩⟩
    intro hfxA
    obtain ⟨z, hzA, hzx⟩ := mem_image_iff.mp hfxA
    have hzxEq : z = x := hInj z x (f ‘ x) hzx (hPair x hxS)
    exact (mem_sdiff_iff.mp hzA).2 (hzxEq.symm ▸ hx)

/-- Continuous injections carry limit points to limit points of the image.
The proof pulls back one open neighborhood and retains a distinct point. -/
theorem IsContinuousMap.limitPoint_image_of_injective {f S T A x : V}
    (hf : IsContinuousMap f S T) (hS : IsTopologicalSpace S) (hInj : Injective f)
    (hx : IsLimitPoint S A x) : IsLimitPoint T (f “ A) (f ‘ x) := by
  have hPair (z : V) (hz : z ∈ Topology.space S) : ⟨z, f ‘ z⟩ₖ ∈ f := by
    obtain ⟨y, _, hzy⟩ := exists_of_mem_function hf.1 z hz
    exact (value_eq_of_kpair_mem hf.1 hzy).symm ▸ hzy
  refine ⟨range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hx.1), ?_⟩
  intro U hU
  obtain ⟨W, hW, hfxW, hWU⟩ := hU.2
  have hPre := hf.2 W hW
  obtain ⟨y, hy⟩ := hx.2 (filterPreimage f (Topology.space S) W)
    (IsNeighborhood.of_open hS hPre (mem_filterPreimage.mpr ⟨hx.1, hfxW⟩))
  obtain ⟨hyPre, hyDiff⟩ := mem_inter_iff.mp hy
  obtain ⟨hyS, hfyW⟩ := mem_filterPreimage.mp hyPre
  obtain ⟨hyA, hyNot⟩ := mem_sdiff_iff.mp hyDiff
  refine ⟨f ‘ y, mem_inter_iff.mpr ⟨hWU _ hfyW,
    mem_sdiff_iff.mpr ⟨mem_image_iff.mpr ⟨y, hyA, hPair y hyS⟩, ?_⟩⟩⟩
  intro hEqual
  have hVal : f ‘ y = f ‘ x := mem_singleton_iff.mp hEqual
  have hyx : y = x := hInj y x (f ‘ x) (hVal ▸ hPair y hyS) (hPair x hx.1)
  exact hyNot (mem_singleton_iff.mpr hyx)

/-- A compact-source continuous injection into a Hausdorff space has a
perfect range whenever every source point is a limit point of the carrier. -/
theorem IsContinuousMap.perfect_range_of_compact {f S T : V}
    (hf : IsContinuousMap f S T) (hS : IsTopologicalSpace S)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hCompact : IsCompactSubset S (Topology.space S)) (hInj : Injective f)
    (hNoIsolated : ∀ x ∈ Topology.space S, IsLimitPoint S (Topology.space S) x) :
    IsPerfect T (range f) := by
  refine ⟨hf.range_isClosed_of_compact hT hHaus hCompact, ?_⟩
  intro y hy
  obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
  have hxS := (mem_of_mem_functions hf.1 hxy).1
  have hLimit := hf.limitPoint_image_of_injective hS hInj (hNoIsolated x hxS)
  simpa only [image_source_eq_range hf.1, value_eq_of_kpair_mem hf.1 hxy] using hLimit

end LO.FirstOrder.SetTheory
